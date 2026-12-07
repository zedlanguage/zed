//! Comprehensive unit, soundness, memory-budget, early-cutoff, and profile-invariance
//! tests for `zed_rt::reactive_dag` (`R9-01c/reactive-engine`):
//! - Pre-evaluated `Static` & `StaticLutLookup` (`0` per-wave recompute).
//! - Direct indexed `InitOnce` slots (`0` hash overhead, reused across waves, immutable after wave 0).
//! - Glitch-free topological dirty-cone propagation & Adapton early cutoff on narrow-waist nodes.
//! - Hard `memo_budget_bytes` & `max_untrusted_entries` eviction (including untrusted isolation
//!   proving untrusted inserts NEVER evict trusted checkpoints!).
//! - Heap-allocated `HeapTupleMake`/`HeapTupleGetScalar`/`HeapArrayMake`/`HeapArraySum` with
//!   `heap.live_objects() == 0` after `release_all`.
//! - Bit-exact profile invariance across `tiny == balanced == throughput == playground`.
//! - Exhaustive `RtOp` & `ReactiveDagError` edge coverage.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_rt::reactive_dag::{
    ReactiveDag, ReactiveDagConfig, ReactiveDagError, RtAction, RtNodeId, RtNodeSpec, RtOp,
    RtStratum,
};
use zed_rt::{OwnedWord, RtHeap, builtin_atom};

type TestRes = Result<(), Box<dyn Error>>;

fn node(id: u32, stratum: RtStratum, action: RtAction, op: RtOp, inputs: Vec<u32>) -> RtNodeSpec {
    RtNodeSpec {
        id: RtNodeId(id),
        stratum,
        action,
        op,
        inputs: inputs.into_iter().map(RtNodeId).collect(),
        is_untrusted: false,
        is_secret: false,
    }
}

fn release_vec(heap: &mut RtHeap, vals: Vec<OwnedWord>) -> TestRes {
    for v in vals {
        heap.release(v).map_err(|e| format!("{e:?}"))?;
    }
    Ok(())
}

fn wn(id: u32, op: RtOp, inputs: &[u32]) -> RtNodeSpec {
    node(
        id,
        RtStratum::WaveReactive,
        RtAction::InlineRecompute,
        op,
        inputs.to_vec(),
    )
}

fn wm(id: u32, max_entries: usize, op: RtOp, inputs: &[u32]) -> RtNodeSpec {
    node(
        id,
        RtStratum::WaveReactive,
        RtAction::MemoCheckpoint { max_entries },
        op,
        inputs.to_vec(),
    )
}

fn in_node(id: u32, op: RtOp, inputs: &[u32]) -> RtNodeSpec {
    node(
        id,
        RtStratum::InitOnce,
        RtAction::HoistInitOnce,
        op,
        inputs.to_vec(),
    )
}

fn build_reference_specs(checkpoint_action: RtAction) -> Vec<RtNodeSpec> {
    vec![
        sn(0, RtOp::ConstInt(10), &[]),
        sn(1, RtOp::ConstInt(5), &[]),
        sn(2, RtOp::Mul, &[0, 1]),
        in_node(3, RtOp::InputSlot(0), &[]),
        in_node(4, RtOp::Add, &[3, 2]),
        wn(5, RtOp::InputSlot(1), &[]),
        wn(6, RtOp::InputSlot(2), &[]),
        node(
            7,
            RtStratum::WaveReactive,
            RtAction::StaticLut,
            RtOp::StaticLutLookup {
                table: vec![100, 200, 300, 400],
            },
            vec![5],
        ),
        wn(8, RtOp::HeapArrayMake, &[4, 6, 7]),
        wn(9, RtOp::HeapArraySum, &[8]),
        node(
            10,
            RtStratum::WaveReactive,
            checkpoint_action,
            RtOp::ThresholdGt(500),
            vec![9],
        ),
        wn(11, RtOp::Select, &[10, 2, 0]),
        node(
            12,
            RtStratum::WaveReactive,
            checkpoint_action,
            RtOp::ExpensiveHashMix { rounds: 16 },
            vec![11],
        ),
        wn(13, RtOp::HeapTupleMake, &[9, 12]),
        wn(14, RtOp::HeapTupleGetScalar(1), &[13]),
    ]
}

#[test]
fn multi_wave_early_cutoff_init_once_reuse_and_zero_leaks() -> TestRes {
    let mut heap = RtHeap::new();
    let specs = build_reference_specs(RtAction::MemoCheckpoint { max_entries: 16 });
    let mut dag = ReactiveDag::compile(
        &mut heap,
        specs,
        vec![RtNodeId(9), RtNodeId(10), RtNodeId(14)],
        ReactiveDagConfig::balanced(),
    )?;

    // Static slot n2 already pre-baked before wave 0!
    assert_eq!(
        dag.read_static_slot(RtNodeId(2)).and_then(|w| w.as_int()),
        Some(50)
    );
    assert_eq!(dag.read_init_once_slot(RtNodeId(4)), None);

    // Set InitOnce slot 0 twice before wave 0 (exercises pre-wave overwrite release!)
    dag.set_input(&mut heap, 0, OwnedWord::int(999))?;
    dag.set_input(&mut heap, 0, OwnedWord::int(7))?;
    // Wave 0: bucket=1 (LUT=200), sensor=10 -> sum = (7+50) + 10 + 200 = 267 <= 500 -> false
    let (outs0, tel0) = dag.eval_wave(
        &mut heap,
        vec![(1, OwnedWord::int(1)), (2, OwnedWord::int(10))],
    )?;
    assert_eq!(outs0[0].as_int(), Some(267));
    assert_eq!(outs0[1].as_bool(), Some(false));
    assert_eq!(tel0.wave_id, 0);
    assert_eq!(tel0.static_folded, 3);
    assert_eq!(tel0.init_once_computed, 2);
    assert_eq!(
        dag.read_init_once_slot(RtNodeId(4))
            .and_then(|w| w.as_int()),
        Some(57)
    );
    release_vec(&mut heap, outs0)?;

    // Wave 1: sensor changes 10 -> 20 -> sum = 277 <= 500 -> STILL false -> EARLY CUTOFF at n10!
    let (outs1, tel1) = dag.eval_wave(&mut heap, vec![(2, OwnedWord::int(20))])?;
    assert_eq!(outs1[0].as_int(), Some(277));
    assert_eq!(outs1[1].as_bool(), Some(false));
    assert_eq!(tel1.wave_id, 1);
    assert_eq!(tel1.init_once_computed, 0);
    assert_eq!(tel1.init_once_reused, 2);
    assert_eq!(tel1.early_cutoffs, 1, "expected early cutoff at n10");
    // Downstream n11 & n12 (ExpensiveHashMix) were NOT visited because n10 cut off;
    // only n6, n8, n9, n10, n13 (depends on n9), and n14 ran (6 of 15 nodes)!
    assert_eq!(
        tel1.hot_path_visited, 6,
        "n11 and n12 must be skipped by n10 early cutoff"
    );
    release_vec(&mut heap, outs1)?;

    // Wave 2: sensor changes 20 -> 400 -> sum = 657 > 500 -> true (propagates downstream!)
    let (outs2, tel2) = dag.eval_wave(&mut heap, vec![(2, OwnedWord::int(400))])?;
    assert_eq!(outs2[0].as_int(), Some(657));
    assert_eq!(outs2[1].as_bool(), Some(true));
    assert_eq!(tel2.early_cutoffs, 0);
    assert!(tel2.hot_path_visited >= 8);
    release_vec(&mut heap, outs2)?;

    // Wave 3: sensor reverts back to 10 -> n10 hits memo cache AND flips back to false,
    // n12 ALSO hits memo cache for seed=10!
    let (outs3, tel3) = dag.eval_wave(&mut heap, vec![(2, OwnedWord::int(10))])?;
    assert_eq!(outs3[0].as_int(), Some(267));
    assert_eq!(outs3[1].as_bool(), Some(false));
    assert!(tel3.memo_hits >= 2, "expected cache hits on n10 and n12");
    release_vec(&mut heap, outs3)?;

    // Wave 4: no-op identical input + brand-new unused slot 99 -> 0 dirty nodes visited!
    let (outs4, tel4) = dag.eval_wave(
        &mut heap,
        vec![(2, OwnedWord::int(10)), (99, OwnedWord::int(1))],
    )?;
    assert_eq!(tel4.hot_path_visited, 0);
    assert_eq!(tel4.recomputed, 0);
    release_vec(&mut heap, outs4)?;

    // Mutating InitOnce input slot 0 after wave 0 MUST fail closed!
    assert!(matches!(
        dag.set_input(&mut heap, 0, OwnedWord::int(99)),
        Err(ReactiveDagError::InitOnceAlreadyBound { slot: 0 })
    ));
    assert!(matches!(
        dag.eval_wave(&mut heap, vec![(0, OwnedWord::int(99))]),
        Err(ReactiveDagError::InitOnceAlreadyBound { slot: 0 })
    ));

    dag.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0, "all RC heap objects must be freed");
    Ok(())
}

#[test]
fn bit_exact_profile_invariance_across_all_four_profiles() -> TestRes {
    let configs = [
        (ReactiveDagConfig::tiny(), RtAction::InlineRecompute),
        (
            ReactiveDagConfig::balanced(),
            RtAction::MemoCheckpoint { max_entries: 64 },
        ),
        (
            ReactiveDagConfig::throughput(),
            RtAction::MemoCheckpoint { max_entries: 256 },
        ),
        (
            ReactiveDagConfig::playground(),
            RtAction::MemoCheckpoint { max_entries: 128 },
        ),
    ];
    let waves: &[(i64, i64)] = &[
        (0, 10),
        (0, 25),
        (1, 250),
        (2, 400),
        (3, 50),
        (0, 10),
        (2, 400),
        (1, 100),
    ];

    let mut baselines: Vec<(i64, bool, i64)> = Vec::new();
    for (cfg_idx, &(cfg, act)) in configs.iter().enumerate() {
        let mut heap = RtHeap::new();
        let mut dag = ReactiveDag::compile(
            &mut heap,
            build_reference_specs(act),
            vec![RtNodeId(9), RtNodeId(10), RtNodeId(14)],
            cfg,
        )?;
        dag.set_input(&mut heap, 0, OwnedWord::int(13))?;

        let mut trace = Vec::new();
        for &(bkt, sensor) in waves {
            let (outs, tel) = dag.eval_wave(
                &mut heap,
                vec![(1, OwnedWord::int(bkt)), (2, OwnedWord::int(sensor))],
            )?;
            assert!(tel.memo_bytes_used <= cfg.memo_budget_bytes);
            assert!(dag.memo_bytes_used() <= cfg.memo_budget_bytes);
            let tup = (
                outs[0].as_int().ok_or("int")?,
                outs[1].as_bool().ok_or("bool")?,
                outs[2].as_int().ok_or("int")?,
            );
            trace.push(tup);
            release_vec(&mut heap, outs)?;
        }
        dag.release_all(&mut heap)?;
        assert_eq!(heap.live_objects(), 0);
        if cfg_idx == 0 {
            baselines = trace;
        } else {
            assert_eq!(trace, baselines, "profile #{cfg_idx} diverged from #tiny!");
        }
    }
    Ok(())
}

#[test]
fn memo_budget_and_untrusted_isolation_never_evict_trusted_entries() -> TestRes {
    let mut heap = RtHeap::new();
    let mut unt_spec = wm(3, 4, RtOp::ExpensiveHashMix { rounds: 2 }, &[1]);
    unt_spec.is_untrusted = true;
    let specs = vec![
        wn(0, RtOp::InputSlot(0), &[]),
        wn(1, RtOp::InputSlot(1), &[]),
        wm(2, 2, RtOp::ExpensiveHashMix { rounds: 2 }, &[0]),
        unt_spec,
    ];
    let cfg = ReactiveDagConfig {
        memo_budget_bytes: 320,
        max_untrusted_entries: 1,
        entry_overhead_bytes: 80,
    };
    let mut dag = ReactiveDag::compile(&mut heap, specs, vec![RtNodeId(2), RtNodeId(3)], cfg)?;
    let (o0, _) = dag.eval_wave(
        &mut heap,
        vec![(0, OwnedWord::int(10)), (1, OwnedWord::int(1))],
    )?;
    release_vec(&mut heap, o0)?;
    for k in 2..=6 {
        let (o, tel) = dag.eval_wave(&mut heap, vec![(1, OwnedWord::int(k))])?;
        assert!(tel.memo_evictions >= 1 && tel.memo_bytes_used <= 320);
        release_vec(&mut heap, o)?;
    }
    let (o_t2, _) = dag.eval_wave(&mut heap, vec![(0, OwnedWord::int(20))])?;
    release_vec(&mut heap, o_t2)?;
    let (o_hit, tel_hit) = dag.eval_wave(&mut heap, vec![(0, OwnedWord::int(10))])?;
    assert_eq!(
        tel_hit.memo_hits, 1,
        "trusted entry 10 must survive untrusted flood!"
    );
    release_vec(&mut heap, o_hit)?;
    let (o_t3, tel_t3) = dag.eval_wave(&mut heap, vec![(0, OwnedWord::int(30))])?;
    assert!(tel_t3.memo_evictions >= 1);
    release_vec(&mut heap, o_t3)?;
    dag.release_all(&mut heap)?;
    let specs_gb = vec![wn(0, RtOp::InputSlot(0), &[]), wm(1, 8, RtOp::Add, &[0, 0])];
    let cfg_gb = ReactiveDagConfig {
        memo_budget_bytes: 80,
        max_untrusted_entries: 0,
        entry_overhead_bytes: 80,
    };
    let mut dag_gb = ReactiveDag::compile(&mut heap, specs_gb, vec![RtNodeId(1)], cfg_gb)?;
    let (a, _) = dag_gb.eval_wave(&mut heap, vec![(0, OwnedWord::int(1))])?;
    release_vec(&mut heap, a)?;
    let (b, tel_b) = dag_gb.eval_wave(&mut heap, vec![(0, OwnedWord::int(2))])?;
    assert_eq!((tel_b.memo_evictions, tel_b.memo_bytes_used), (1, 80));
    release_vec(&mut heap, b)?;
    dag_gb.release_all(&mut heap)?;

    // P0-2 regression: global byte pressure with untrusted node MUST NEVER evict trusted entries!
    let mut unt_p = wm(3, 10, RtOp::ExpensiveHashMix { rounds: 2 }, &[1]);
    unt_p.is_untrusted = true;
    let specs_p = vec![
        wn(0, RtOp::InputSlot(0), &[]),
        wn(1, RtOp::InputSlot(1), &[]),
        wm(2, 10, RtOp::ExpensiveHashMix { rounds: 2 }, &[0]),
        unt_p,
    ];
    let cfg_p = ReactiveDagConfig {
        memo_budget_bytes: 240,
        max_untrusted_entries: 10,
        entry_overhead_bytes: 80,
    };
    let mut dag_p =
        ReactiveDag::compile(&mut heap, specs_p, vec![RtNodeId(2), RtNodeId(3)], cfg_p)?;
    let (w0, _) = dag_p.eval_wave(
        &mut heap,
        vec![(0, OwnedWord::int(10)), (1, OwnedWord::int(1))],
    )?;
    release_vec(&mut heap, w0)?;
    let (w1, _) = dag_p.eval_wave(&mut heap, vec![(0, OwnedWord::int(20))])?;
    release_vec(&mut heap, w1)?;
    assert_eq!(dag_p.memo_bytes_used(), 240);
    let (w2, t2) = dag_p.eval_wave(&mut heap, vec![(1, OwnedWord::int(2))])?;
    assert_eq!(t2.memo_evictions, 1);
    release_vec(&mut heap, w2)?;
    let (w3, t3) = dag_p.eval_wave(&mut heap, vec![(0, OwnedWord::int(30))])?;
    assert_eq!((t3.memo_evictions, dag_p.memo_bytes_used()), (1, 240));
    release_vec(&mut heap, w3)?;
    for k in 100..=115 {
        let (wf, tf) = dag_p.eval_wave(&mut heap, vec![(1, OwnedWord::int(k))])?;
        assert_eq!((tf.memo_evictions, dag_p.memo_bytes_used()), (0, 240));
        release_vec(&mut heap, wf)?;
    }
    for tk in [10, 20, 30] {
        let (wh, th) = dag_p.eval_wave(&mut heap, vec![(0, OwnedWord::int(tk))])?;
        // InputSlot(0) runs once (`recomputed == 1`), while trusted MemoCheckpoint node 2 hits cache (`memo_hits == 1`)!
        assert_eq!((th.memo_hits, th.recomputed), (1, 1));
        release_vec(&mut heap, wh)?;
    }
    dag_p.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

fn sn(id: u32, op: RtOp, inputs: &[u32]) -> RtNodeSpec {
    node(
        id,
        RtStratum::Static,
        RtAction::FoldStatic,
        op,
        inputs.to_vec(),
    )
}

#[test]
fn exhaustive_ops_failure_atoms_and_compile_validation_errors() -> TestRes {
    let mut heap = RtHeap::new();
    let specs = vec![
        sn(0, RtOp::ConstInt(10), &[]),
        sn(1, RtOp::ConstInt(3), &[]),
        sn(2, RtOp::ConstInt(0), &[]),
        sn(3, RtOp::ConstBool(true), &[]),
        sn(4, RtOp::ConstBool(false), &[]),
        sn(5, RtOp::ConstAtom(builtin_atom::DIV_BY_ZERO), &[]),
        sn(6, RtOp::Sub, &[0, 1]),
        sn(7, RtOp::Div, &[0, 1]),
        sn(8, RtOp::Div, &[0, 2]),
        sn(9, RtOp::Mod, &[0, 1]),
        sn(10, RtOp::Mod, &[0, 2]),
        sn(11, RtOp::Neg, &[0]),
        sn(12, RtOp::Abs, &[11]),
        sn(13, RtOp::Eq, &[0, 12]),
        sn(14, RtOp::Ne, &[0, 1]),
        sn(15, RtOp::Lt, &[1, 0]),
        sn(16, RtOp::Le, &[1, 0]),
        sn(17, RtOp::Gt, &[0, 1]),
        sn(18, RtOp::Ge, &[0, 1]),
        sn(19, RtOp::And, &[3, 4]),
        sn(20, RtOp::Or, &[3, 4]),
        sn(21, RtOp::Not, &[4]),
        sn(22, RtOp::BucketMod(4), &[0]),
        sn(23, RtOp::BucketMod(0), &[0]),
        sn(24, RtOp::Add, &[5, 0]),
        sn(25, RtOp::Neg, &[5]),
        sn(26, RtOp::Add, &[3, 0]),
        sn(27, RtOp::Neg, &[3]),
        sn(28, RtOp::Lt, &[3, 0]),
        sn(29, RtOp::And, &[0, 1]),
        sn(30, RtOp::Not, &[0]),
        sn(31, RtOp::Select, &[0, 1, 2]),
        sn(32, RtOp::ThresholdGt(1), &[3]),
        sn(33, RtOp::BucketMod(4), &[3]),
        sn(34, RtOp::ExpensiveHashMix { rounds: 1 }, &[3]),
        sn(35, RtOp::StaticLutLookup { table: vec![42] }, &[11]),
        sn(36, RtOp::StaticLutLookup { table: vec![42] }, &[0]),
        sn(37, RtOp::StaticLutLookup { table: vec![42] }, &[3]),
        sn(38, RtOp::HeapTupleMake, &[0]),
        sn(39, RtOp::HeapTupleGetScalar(5), &[38]),
        sn(40, RtOp::HeapArrayMake, &[3]),
        sn(41, RtOp::HeapArraySum, &[40]),
    ];
    let outs_ids: Vec<RtNodeId> = (6..=41).map(RtNodeId).collect();
    let mut dag = ReactiveDag::compile(&mut heap, specs, outs_ids, ReactiveDagConfig::default())?;
    let (outs, _) = dag.eval_wave(&mut heap, vec![])?;
    assert_eq!(outs[0].as_int(), Some(7)); // n6: 10 - 3
    assert_eq!(outs[1].as_int(), Some(3)); // n7: 10 / 3
    assert_eq!(outs[2].as_atom(), Some(builtin_atom::DIV_BY_ZERO)); // n8
    assert_eq!(outs[3].as_int(), Some(1)); // n9: 10 % 3
    assert_eq!(outs[4].as_atom(), Some(builtin_atom::DIV_BY_ZERO)); // n10
    assert_eq!(outs[5].as_int(), Some(-10)); // n11
    assert_eq!(outs[6].as_int(), Some(10)); // n12
    assert_eq!(outs[7].as_bool(), Some(true)); // n13
    assert_eq!(outs[8].as_bool(), Some(true)); // n14
    assert_eq!(outs[9].as_bool(), Some(true)); // n15
    assert_eq!(outs[10].as_bool(), Some(true)); // n16
    assert_eq!(outs[11].as_bool(), Some(true)); // n17
    assert_eq!(outs[12].as_bool(), Some(true)); // n18
    assert_eq!(outs[13].as_bool(), Some(false)); // n19
    assert_eq!(outs[14].as_bool(), Some(true)); // n20
    assert_eq!(outs[15].as_bool(), Some(true)); // n21
    assert_eq!(outs[16].as_int(), Some(2)); // n22
    assert_eq!(outs[17].as_atom(), Some(builtin_atom::DIV_BY_ZERO)); // n23
    assert_eq!(outs[18].as_atom(), Some(builtin_atom::DIV_BY_ZERO)); // n24
    assert_eq!(outs[19].as_atom(), Some(builtin_atom::DIV_BY_ZERO)); // n25
    assert_eq!(outs[20].as_atom(), Some(builtin_atom::TYPE_MISMATCH)); // n26
    assert_eq!(outs[29].as_atom(), Some(builtin_atom::OUT_OF_BOUNDS)); // n35
    assert_eq!(outs[30].as_atom(), Some(builtin_atom::OUT_OF_BOUNDS)); // n36
    assert_eq!(outs[33].as_atom(), Some(builtin_atom::OUT_OF_BOUNDS)); // n39
    assert_eq!(outs[35].as_atom(), Some(builtin_atom::TYPE_MISMATCH)); // n41
    release_vec(&mut heap, outs)?;
    dag.release_all(&mut heap)?;

    // Fail-closed compile & runtime error edges:
    assert!(matches!(
        ReactiveDag::compile(&mut heap, vec![], vec![], ReactiveDagConfig::default()),
        Err(ReactiveDagError::EmptyDag)
    ));
    assert!(matches!(
        ReactiveDag::compile(
            &mut heap,
            vec![node(
                2,
                RtStratum::Static,
                RtAction::FoldStatic,
                RtOp::ConstInt(1),
                vec![]
            )],
            vec![],
            ReactiveDagConfig::default()
        ),
        Err(ReactiveDagError::NonDenseNodeId { index: 0, found: 2 })
    ));
    assert!(matches!(
        ReactiveDag::compile(
            &mut heap,
            vec![node(
                0,
                RtStratum::Static,
                RtAction::FoldStatic,
                RtOp::Neg,
                vec![9]
            )],
            vec![RtNodeId(0)],
            ReactiveDagConfig::default()
        ),
        Err(ReactiveDagError::NodeOutOfBounds { node: 9, count: 1 })
    ));
    assert!(matches!(
        ReactiveDag::compile(
            &mut heap,
            vec![node(
                0,
                RtStratum::Static,
                RtAction::FoldStatic,
                RtOp::ConstInt(1),
                vec![]
            )],
            vec![RtNodeId(5)],
            ReactiveDagConfig::default()
        ),
        Err(ReactiveDagError::NodeOutOfBounds { node: 5, count: 1 })
    ));
    // Cycle detection
    assert!(matches!(
        ReactiveDag::compile(
            &mut heap,
            vec![
                node(
                    0,
                    RtStratum::WaveReactive,
                    RtAction::InlineRecompute,
                    RtOp::Neg,
                    vec![1]
                ),
                node(
                    1,
                    RtStratum::WaveReactive,
                    RtAction::InlineRecompute,
                    RtOp::Neg,
                    vec![0]
                ),
            ],
            vec![RtNodeId(0)],
            ReactiveDagConfig::default()
        ),
        Err(ReactiveDagError::CycleDetected)
    ));
    // Axis-4 secret ceiling violation on MemoCheckpoint & StaticLut
    let mut sec_node = node(
        0,
        RtStratum::HotTransient,
        RtAction::MemoCheckpoint { max_entries: 1 },
        RtOp::ConstInt(1),
        vec![],
    );
    sec_node.is_secret = true;
    assert!(matches!(
        ReactiveDag::compile(
            &mut heap,
            vec![sec_node],
            vec![RtNodeId(0)],
            ReactiveDagConfig::default()
        ),
        Err(ReactiveDagError::SecurityViolation { node: 0, .. })
    ));
    // Stratum violation: Static reading InputSlot OR InitOnce depending on WaveReactive
    assert!(matches!(
        ReactiveDag::compile(
            &mut heap,
            vec![node(
                0,
                RtStratum::Static,
                RtAction::FoldStatic,
                RtOp::InputSlot(0),
                vec![]
            )],
            vec![RtNodeId(0)],
            ReactiveDagConfig::default()
        ),
        Err(ReactiveDagError::StratumViolation { node: 0, .. })
    ));
    assert!(matches!(
        ReactiveDag::compile(
            &mut heap,
            vec![
                node(
                    0,
                    RtStratum::WaveReactive,
                    RtAction::InlineRecompute,
                    RtOp::InputSlot(0),
                    vec![]
                ),
                node(
                    1,
                    RtStratum::InitOnce,
                    RtAction::HoistInitOnce,
                    RtOp::Neg,
                    vec![0]
                ),
            ],
            vec![RtNodeId(1)],
            ReactiveDagConfig::default()
        ),
        Err(ReactiveDagError::StratumViolation { node: 1, .. })
    ));
    // Arity mismatch
    assert!(matches!(
        ReactiveDag::compile(
            &mut heap,
            vec![node(
                0,
                RtStratum::Static,
                RtAction::FoldStatic,
                RtOp::Add,
                vec![]
            )],
            vec![RtNodeId(0)],
            ReactiveDagConfig::default()
        ),
        Err(ReactiveDagError::ArityMismatch {
            node: 0,
            expected: 2,
            got: 0
        })
    ));
    // Zero-budget / max_entries=0 / max_untrusted_entries=0 memo bypass + integer overflow & arity edges
    let unt0 = node(
        0,
        RtStratum::WaveReactive,
        RtAction::MemoCheckpoint { max_entries: 0 },
        RtOp::ConstInt(1),
        vec![],
    );
    let mut unt1 = node(
        1,
        RtStratum::WaveReactive,
        RtAction::MemoCheckpoint { max_entries: 4 },
        RtOp::ConstInt(2),
        vec![],
    );
    unt1.is_untrusted = true;
    let mut d_zero = ReactiveDag::compile(
        &mut heap,
        vec![unt0, unt1],
        vec![RtNodeId(0), RtNodeId(1)],
        ReactiveDagConfig {
            memo_budget_bytes: 160,
            max_untrusted_entries: 0,
            entry_overhead_bytes: 80,
        },
    )?;
    let (oz, _) = d_zero.eval_wave(&mut heap, vec![])?;
    release_vec(&mut heap, oz)?;
    assert_eq!(d_zero.memo_bytes_used(), 0);
    d_zero.release_all(&mut heap)?;
    let ov_specs = vec![
        sn(0, RtOp::ConstInt(i64::MAX), &[]),
        sn(1, RtOp::ConstInt(i64::MIN), &[]),
        sn(2, RtOp::ConstInt(1), &[]),
        sn(3, RtOp::ConstInt(-1), &[]),
        sn(4, RtOp::Add, &[0, 2]),
        sn(5, RtOp::Sub, &[1, 2]),
        sn(6, RtOp::Mul, &[0, 0]),
        sn(7, RtOp::Div, &[1, 3]),
        sn(8, RtOp::Neg, &[1]),
        sn(9, RtOp::Abs, &[1]),
        sn(10, RtOp::HeapArrayMake, &[0, 2]),
        sn(11, RtOp::HeapArraySum, &[10]),
    ];
    let mut d_ov = ReactiveDag::compile(
        &mut heap,
        ov_specs,
        (4..=11).filter(|&i| i != 10).map(RtNodeId).collect(),
        ReactiveDagConfig::default(),
    )?;
    let (ov_o, _) = d_ov.eval_wave(&mut heap, vec![])?;
    for w in &ov_o {
        assert_eq!(w.as_atom(), Some(builtin_atom::INT_OVERFLOW));
    }
    release_vec(&mut heap, ov_o)?;
    d_ov.release_all(&mut heap)?;
    for bad_op in [
        RtOp::Add,
        RtOp::Neg,
        RtOp::Eq,
        RtOp::Lt,
        RtOp::And,
        RtOp::Not,
        RtOp::Select,
        RtOp::ThresholdGt(0),
        RtOp::BucketMod(2),
        RtOp::ExpensiveHashMix { rounds: 1 },
        RtOp::StaticLutLookup { table: vec![1] },
        RtOp::HeapTupleGetScalar(0),
        RtOp::HeapArraySum,
    ] {
        assert!(matches!(
            ReactiveDag::compile(
                &mut heap,
                vec![node(
                    0,
                    RtStratum::Static,
                    RtAction::FoldStatic,
                    bad_op,
                    vec![]
                )],
                vec![RtNodeId(0)],
                ReactiveDagConfig::default()
            ),
            Err(ReactiveDagError::ArityMismatch { node: 0, .. })
        ));
    }
    // MissingInputSlot on WaveReactive, InitOnce, and MemoCheckpoint
    let mut dag_miss = ReactiveDag::compile(
        &mut heap,
        vec![node(
            0,
            RtStratum::WaveReactive,
            RtAction::InlineRecompute,
            RtOp::InputSlot(7),
            vec![],
        )],
        vec![RtNodeId(0)],
        ReactiveDagConfig::default(),
    )?;
    assert!(matches!(
        dag_miss.eval_wave(&mut heap, vec![]),
        Err(ReactiveDagError::MissingInputSlot { slot: 7 })
    ));
    dag_miss.release_all(&mut heap)?;
    let mut dag_io_miss = ReactiveDag::compile(
        &mut heap,
        vec![node(
            0,
            RtStratum::InitOnce,
            RtAction::HoistInitOnce,
            RtOp::InputSlot(8),
            vec![],
        )],
        vec![RtNodeId(0)],
        ReactiveDagConfig::default(),
    )?;
    assert!(matches!(
        dag_io_miss.eval_wave(&mut heap, vec![]),
        Err(ReactiveDagError::MissingInputSlot { slot: 8 })
    ));
    dag_io_miss.release_all(&mut heap)?;
    // P0-3 regression: Euclidean negative-dividend Div & positive-modulus Mod (`q * y + r == x`)
    let mut d_euc = ReactiveDag::compile(
        &mut heap,
        vec![
            sn(0, RtOp::ConstInt(-7), &[]),
            sn(1, RtOp::ConstInt(2), &[]),
            sn(2, RtOp::ConstInt(-2), &[]),
            sn(3, RtOp::ConstInt(3), &[]),
            sn(4, RtOp::Div, &[0, 1]),
            sn(5, RtOp::Mod, &[0, 1]),
            sn(6, RtOp::Div, &[0, 2]),
            sn(7, RtOp::Mod, &[0, 2]),
            sn(8, RtOp::Div, &[0, 3]),
            sn(9, RtOp::Mod, &[0, 3]),
        ],
        vec![
            RtNodeId(4),
            RtNodeId(5),
            RtNodeId(6),
            RtNodeId(7),
            RtNodeId(8),
            RtNodeId(9),
        ],
        ReactiveDagConfig::default(),
    )?;
    let (eu_o, _) = d_euc.eval_wave(&mut heap, vec![])?;
    assert_eq!(eu_o[0].as_int(), Some(-4));
    assert_eq!(eu_o[1].as_int(), Some(1));
    assert_eq!(eu_o[2].as_int(), Some(4));
    assert_eq!(eu_o[3].as_atom(), Some(builtin_atom::DIV_BY_ZERO));
    assert_eq!(eu_o[4].as_int(), Some(-3));
    assert_eq!(eu_o[5].as_int(), Some(2));
    release_vec(&mut heap, eu_o)?;
    d_euc.release_all(&mut heap)?;

    // P0-4b regressions: fail-closed validate_specs for InputSlot+Memo, secret-dep, secret+LUT
    assert!(matches!(
        ReactiveDag::compile(
            &mut heap,
            vec![node(
                0,
                RtStratum::WaveReactive,
                RtAction::MemoCheckpoint { max_entries: 4 },
                RtOp::InputSlot(9),
                vec![],
            )],
            vec![RtNodeId(0)],
            ReactiveDagConfig::default(),
        ),
        Err(ReactiveDagError::StratumViolation { node: 0, .. })
    ));
    let mut s_src = node(
        0,
        RtStratum::HotTransient,
        RtAction::InlineRecompute,
        RtOp::ConstInt(1),
        vec![],
    );
    s_src.is_secret = true;
    assert!(matches!(
        ReactiveDag::compile(
            &mut heap,
            vec![
                s_src.clone(),
                node(
                    1,
                    RtStratum::HotTransient,
                    RtAction::InlineRecompute,
                    RtOp::Neg,
                    vec![0]
                ),
            ],
            vec![RtNodeId(1)],
            ReactiveDagConfig::default(),
        ),
        Err(ReactiveDagError::SecurityViolation { node: 1, .. })
    ));
    let mut s_lut = node(
        1,
        RtStratum::HotTransient,
        RtAction::InlineRecompute,
        RtOp::StaticLutLookup {
            table: vec![10, 20],
        },
        vec![0],
    );
    s_lut.is_secret = true;
    assert!(matches!(
        ReactiveDag::compile(
            &mut heap,
            vec![s_src, s_lut],
            vec![RtNodeId(1)],
            ReactiveDagConfig::default(),
        ),
        Err(ReactiveDagError::SecurityViolation { node: 1, .. })
    ));

    // P0-4a regression: atomic apply_wave_inputs rejects InitOnceAlreadyBound with ZERO desync & ZERO heap leaks!
    let mut dag_at = ReactiveDag::compile(
        &mut heap,
        vec![
            node(
                0,
                RtStratum::InitOnce,
                RtAction::HoistInitOnce,
                RtOp::InputSlot(0),
                vec![],
            ),
            node(
                1,
                RtStratum::WaveReactive,
                RtAction::InlineRecompute,
                RtOp::InputSlot(1),
                vec![],
            ),
            node(
                2,
                RtStratum::WaveReactive,
                RtAction::InlineRecompute,
                RtOp::HeapTupleGetScalar(0),
                vec![1],
            ),
        ],
        vec![RtNodeId(2)],
        ReactiveDagConfig::default(),
    )?;
    let t_init0 = heap.alloc_tuple_owned(&[&OwnedWord::int(10)])?;
    let t_wave0 = heap.alloc_tuple_owned(&[&OwnedWord::int(20)])?;
    let (at0, _) = dag_at.eval_wave(&mut heap, vec![(0, t_init0), (1, t_wave0)])?;
    assert_eq!(at0[0].as_int(), Some(20));
    release_vec(&mut heap, at0)?;
    // Order A: wave slot before colliding InitOnce slot -> must NOT mutate slot 1 or leak either tuple!
    let t_w_bad = heap.alloc_tuple_owned(&[&OwnedWord::int(99)])?;
    let t_i_bad = heap.alloc_tuple_owned(&[&OwnedWord::int(11)])?;
    assert!(matches!(
        dag_at.eval_wave(&mut heap, vec![(1, t_w_bad), (0, t_i_bad)]),
        Err(ReactiveDagError::InitOnceAlreadyBound { slot: 0 })
    ));
    // Order B: colliding InitOnce slot before remaining wave heap tuple -> must release BOTH!
    let t_i_bad2 = heap.alloc_tuple_owned(&[&OwnedWord::int(12)])?;
    let t_w_bad2 = heap.alloc_tuple_owned(&[&OwnedWord::int(88)])?;
    assert!(matches!(
        dag_at.eval_wave(&mut heap, vec![(0, t_i_bad2), (1, t_w_bad2)]),
        Err(ReactiveDagError::InitOnceAlreadyBound { slot: 0 })
    ));
    let (at1, tel_at1) = dag_at.eval_wave(&mut heap, vec![])?;
    assert_eq!(
        at1[0].as_int(),
        Some(20),
        "slot 1 must remain untouched after rejected wave"
    );
    assert_eq!(
        tel_at1.wave_id, 1,
        "rejected waves must not advance wave_counter"
    );
    release_vec(&mut heap, at1)?;
    dag_at.release_all(&mut heap)?;
    // OOM inside wave >= 1 on bounded heap + cross-heap rejection!
    let mut oom_heap = RtHeap::with_memory_limit(200);
    let mut dag_oom = ReactiveDag::compile(
        &mut oom_heap,
        vec![
            node(
                0,
                RtStratum::WaveReactive,
                RtAction::InlineRecompute,
                RtOp::InputSlot(0),
                vec![],
            ),
            node(
                1,
                RtStratum::WaveReactive,
                RtAction::InlineRecompute,
                RtOp::HeapArrayMake,
                vec![0, 0, 0, 0, 0, 0, 0, 0],
            ),
        ],
        vec![RtNodeId(1)],
        ReactiveDagConfig::default(),
    )?;
    let (o_init, _) = dag_oom.eval_wave(&mut oom_heap, vec![(0, OwnedWord::int(1))])?;
    assert!(matches!(
        dag_oom.eval_wave(&mut oom_heap, vec![(0, OwnedWord::int(2))]),
        Err(ReactiveDagError::HeapError(_))
    ));
    release_vec(&mut oom_heap, o_init)?;
    dag_oom.release_all(&mut oom_heap)?;
    // Also exercise MemoCheckpoint OOM path cleanly with 0 leaks!
    let mut dag_oom_cp = ReactiveDag::compile(
        &mut oom_heap,
        vec![
            wn(0, RtOp::InputSlot(0), &[]),
            wm(1, 4, RtOp::HeapArrayMake, &[0, 0, 0, 0, 0, 0, 0, 0]),
        ],
        vec![RtNodeId(1)],
        ReactiveDagConfig::default(),
    )?;
    let (ocp0, _) = dag_oom_cp.eval_wave(&mut oom_heap, vec![(0, OwnedWord::int(1))])?;
    assert!(matches!(
        dag_oom_cp.eval_wave(&mut oom_heap, vec![(0, OwnedWord::int(2))]),
        Err(ReactiveDagError::HeapError(_))
    ));
    release_vec(&mut oom_heap, ocp0)?;
    dag_oom_cp.release_all(&mut oom_heap)?;
    assert_eq!(oom_heap.live_objects(), 0);
    // Cross-heap handle rejected cleanly without leaking on either heap!
    let mut other_heap = RtHeap::new();
    let foreign = other_heap.alloc_tuple_owned(&[&OwnedWord::int(42)])?;
    let mut dag_xh = ReactiveDag::compile(
        &mut other_heap,
        vec![node(
            0,
            RtStratum::WaveReactive,
            RtAction::InlineRecompute,
            RtOp::InputSlot(0),
            vec![],
        )],
        vec![RtNodeId(0)],
        ReactiveDagConfig::default(),
    )?;
    let (xh0, _) = dag_xh.eval_wave(&mut other_heap, vec![(0, foreign)])?;
    release_vec(&mut other_heap, xh0)?;
    assert!(matches!(
        dag_xh.set_input(&mut heap, 0, OwnedWord::int(2)),
        Err(ReactiveDagError::HeapError(_))
    ));
    assert!(matches!(
        dag_xh.eval_wave(&mut heap, vec![(0, OwnedWord::int(2))]),
        Err(ReactiveDagError::HeapError(_))
    ));
    assert!(matches!(
        dag_xh.release_all(&mut heap),
        Err(ReactiveDagError::HeapError(_))
    ));
    dag_xh.release_all(&mut other_heap)?;
    assert_eq!(other_heap.live_objects(), 0);
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}
