//! Layer-4 parallel heartbeat cone execution (`1`-thread == `N`-thread
//! bit-exact parity), 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `live_objects() == 0`), and `DirtyConeEngine` incremental early-cutoff tests
//! for `R7-01/interleave-sched`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::sync::atomic::{AtomicUsize, Ordering};

use zed_check::effects::FactSummary;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_resolve::DefId;
use zed_rt::{HeartbeatConfig, HeartbeatMode, RtHeap};
use zed_span::{FileId, Span};
use zed_stage::fact_wave::{
    FactWaveCache, FactWaveInput, SpecFactSeed, hash_settled_facts, run_fact_waves,
};
use zed_stage::interleave::{
    DagSettleHooks, DynamicDemandReq, InterleaveConfig, InterleaveDagScheduler, InterleaveOutcome,
    ParallelDagExecutor, ReadyConeItem, SerialConeRunner, UnitSource,
};
use zed_stage::{
    CanonicalSpecHash, CanonicalSpecId, CompileDag, CompileNodeId, CompileNodeKind, EdgeKind,
    NodeStatus, StageLimits,
};
use zed_syntax::ast::{DeclId, ExprId};
use zed_zir::ConstVal;

use zed_driver::{
    CompileConfig, HeartbeatConeRunner, InterleavedDirtyBridge, MAX_STANDALONE_AOT_BYTES,
    OracleConfig, RunConfig, compile_units_interleaved_parallel, run_jit, run_zir_jit,
    verify_differential,
};

type TestRes = Result<(), Box<dyn Error>>;

struct ParallelDagTestExec {
    demand_node: CompileNodeId,
    demand_target: CompileNodeId,
    cyc_a: CompileNodeId,
    cyc_b: CompileNodeId,
    guard: CompileNodeId,
    dead: CompileNodeId,
    yielded: AtomicUsize,
}

impl DagSettleHooks for ParallelDagTestExec {}

impl ParallelDagExecutor for ParallelDagTestExec {
    fn eval_once(&self, _dag: &CompileDag, item: ReadyConeItem) -> InterleaveOutcome {
        let id = item.node_id();
        if id == self.guard {
            return InterleaveOutcome::PruneArms {
                guard_const: Some(ConstVal::Bool(true)),
                pruned: vec![self.dead],
            };
        }
        if id == self.demand_node && self.yielded.fetch_add(1, Ordering::Relaxed) == 0 {
            return InterleaveOutcome::YieldDynamicDemand {
                demands: vec![DynamicDemandReq::demand_pe(self.demand_target)],
            };
        }
        if id == self.cyc_a {
            return InterleaveOutcome::YieldDynamicDemand {
                demands: vec![DynamicDemandReq::demand(self.cyc_b)],
            };
        }
        if id == self.cyc_b {
            return InterleaveOutcome::YieldDynamicDemand {
                demands: vec![DynamicDemandReq::demand(self.cyc_a)],
            };
        }
        if item.is_pe {
            InterleaveOutcome::SettledStatic(ConstVal::Int(Int::from(i64::from(id.0) + 10)))
        } else {
            InterleaveOutcome::SettledDynamic
        }
    }
}

fn build_parallel_test_dag() -> (
    CompileDag,
    Vec<u32>,
    CompileNodeId,
    CompileNodeId,
    CompileNodeId,
    CompileNodeId,
    CompileNodeId,
    CompileNodeId,
) {
    let sp = Span::synthetic();
    let mut dag = CompileDag::new();
    let mut unit_ids = Vec::new();
    let mut roots = Vec::new();
    for k in 0u32..16 {
        let pe = dag.add_node(
            CompileNodeKind::EvalPe {
                expr: ExprId(k),
                def: Some(DefId(k)),
                key_hash: Digest::ZERO,
            },
            format!("pe_{k}"),
            sp,
        );
        unit_ids.push(k % 4);
        let chk = dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(k),
                def: Some(DefId(100 + k)),
            },
            format!("chk_{k}"),
            sp,
        );
        unit_ids.push(k % 4);
        dag.add_edge(pe, chk, EdgeKind::PeOutcome);
        roots.push(chk);
    }
    let demand_target = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(50),
            def: Some(DefId(50)),
        },
        "demand_target",
        sp,
    );
    unit_ids.push(1);
    let demand_node = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(51),
            def: Some(DefId(51)),
        },
        "demand_node",
        sp,
    );
    unit_ids.push(2);
    let guard = dag.add_node(
        CompileNodeKind::GuardSelect {
            decl: DeclId(52),
            if_expr: ExprId(52),
            then_node: None,
            else_node: None,
        },
        "guard",
        sp,
    );
    unit_ids.push(0);
    let dead = dag.add_node(
        CompileNodeKind::CheckExpr {
            decl: DeclId(52),
            expr: ExprId(53),
        },
        "dead",
        sp,
    );
    unit_ids.push(0);
    dag.add_edge(guard, dead, EdgeKind::PeOutcome);
    let cyc_a = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(60),
            def: Some(DefId(60)),
        },
        "cyc_a",
        sp,
    );
    unit_ids.push(3);
    let cyc_b = dag.add_node(
        CompileNodeKind::CheckDecl {
            decl: DeclId(61),
            def: Some(DefId(61)),
        },
        "cyc_b",
        sp,
    );
    unit_ids.push(3);
    // Purely Iterable SCC downstream of root[0].
    let it0 = dag.add_node(CompileNodeKind::Effects(0), "it0", sp);
    unit_ids.push(0);
    let it1 = dag.add_node(CompileNodeKind::Effects(1), "it1", sp);
    unit_ids.push(0);
    dag.add_edge(roots[0], it0, EdgeKind::HardDep);
    dag.add_edge(it0, it1, EdgeKind::HardDep);
    dag.add_edge(it1, it0, EdgeKind::HardDep);

    (
        dag,
        unit_ids,
        demand_node,
        demand_target,
        cyc_a,
        cyc_b,
        guard,
        dead,
    )
}

#[test]
fn heartbeat_cone_runner_one_vs_n_thread_bit_exact_dag_and_workspace_parity() -> TestRes {
    // 1. Direct CompileDag parity: SerialConeRunner == Heartbeat(1) == Heartbeat(2) == Heartbeat(4) == Heartbeat(8).
    let (mut dag_s, uids, dn, dt, ca, cb, g, dead) = build_parallel_test_dag();
    let mut sched_s = InterleaveDagScheduler::new(&dag_s, Some(&uids), StageLimits::default());
    let mut exec_s = ParallelDagTestExec {
        demand_node: dn,
        demand_target: dt,
        cyc_a: ca,
        cyc_b: cb,
        guard: g,
        dead,
        yielded: AtomicUsize::new(0),
    };
    let ref_metrics = sched_s.run(&mut dag_s, &mut exec_s, &SerialConeRunner)?;
    assert!(ref_metrics.base.max_check_executions <= 1);
    assert_eq!(ref_metrics.base.refused_cycles.len(), 1);
    assert_eq!(ref_metrics.iterable_sccs_solved, 1);
    assert_eq!(sched_s.status(dead), Some(&NodeStatus::Pruned));

    for workers in [1usize, 2, 4, 8] {
        let runner = HeartbeatConeRunner::new(workers)?;
        assert_eq!(runner.worker_count(), workers);
        let (mut dag_p, uids_p, dn, dt, ca, cb, g, dead) = build_parallel_test_dag();
        let mut sched_p =
            InterleaveDagScheduler::new(&dag_p, Some(&uids_p), StageLimits::default());
        let mut exec_p = ParallelDagTestExec {
            demand_node: dn,
            demand_target: dt,
            cyc_a: ca,
            cyc_b: cb,
            guard: g,
            dead,
            yielded: AtomicUsize::new(0),
        };
        let m = sched_p.run(&mut dag_p, &mut exec_p, &runner)?;
        assert_eq!(m.canonical_digest, ref_metrics.canonical_digest);
        assert_eq!(sched_p.statuses(), sched_s.statuses());
        assert_eq!(m.base.refused_cycles, ref_metrics.base.refused_cycles);
        assert_eq!(m.waiter_registrations, ref_metrics.waiter_registrations);
        assert_eq!(m.waiter_wakeups, ref_metrics.waiter_wakeups);
        assert!(m.base.max_check_executions <= 1);
        if workers >= 4 {
            assert!(
                runner.stats().promoted_tasks > 0,
                "expected real R3-04 heartbeat promotion on {workers} workers"
            );
        }
    }

    // 2. Full multi-unit Zed compilation via compile_units_interleaved_parallel across 1 vs 4 vs 8 workers!
    let mut units = Vec::new();
    for i in 0u32..10 {
        let src = format!(
            "K = {};\n\
             scale(m: int, x: int) -> int = if m > 0 {{ x * m + K }} else {{ x }};\n\
             main() -> int = scale(3, {}) + (if (K > 0) &&& (K < 100) {{ 1 }} else {{ 0 }});\n",
            i + 1,
            i + 5
        );
        units.push(UnitSource {
            unit_id: i,
            file_id: FileId(i),
            name: format!("par_u{i}.zed"),
            source: src,
        });
    }
    let deps = vec![(0, 8), (1, 8), (2, 9), (3, 9)];
    let icfg = InterleaveConfig::default();
    let ccfg = CompileConfig {
        use_prelude: false,
        ..CompileConfig::default()
    };

    let r1 = HeartbeatConeRunner::new(1)?;
    let rep1 = compile_units_interleaved_parallel(&units, &deps, icfg, ccfg, &r1)?;
    assert_eq!(rep1.worker_count, 1);
    assert_eq!(rep1.units.len(), 10);
    assert!(!rep1.diagnostics.has_errors());
    assert!(rep1.schedule.max_parallel_batch_width >= 8);

    let mut shuffled = units.clone();
    shuffled.reverse();
    let cfg4 = HeartbeatConfig {
        worker_count: 4,
        mode: HeartbeatMode::DeterministicTicks { ticks_per_pulse: 1 },
        ..HeartbeatConfig::default()
    };
    let r4 = HeartbeatConeRunner::with_config(cfg4)?;
    let rep4 = compile_units_interleaved_parallel(&shuffled, &deps, icfg, ccfg, &r4)?;
    assert_eq!(rep4.worker_count, 4);
    assert!(r4.stats().promoted_tasks > 0);
    assert_eq!(rep4.workspace_digest, rep1.workspace_digest);
    assert_eq!(
        rep4.schedule.canonical_digest,
        rep1.schedule.canonical_digest
    );
    assert_eq!(rep4.diagnostics.as_slice(), rep1.diagnostics.as_slice());
    for (u1, u4) in rep1.units.iter().zip(rep4.units.iter()) {
        assert_eq!(u1.unit_id, u4.unit_id);
        assert_eq!(u1.pre_spec_digest, u4.pre_spec_digest);
        assert_eq!(u1.residual_digest, u4.residual_digest);
        assert_eq!(u1.fact_wave.wave_digest, u4.fact_wave.wave_digest);
        assert_eq!(u1.canonical_digest, u4.canonical_digest);
    }

    // Cyclic unit dependency refused cleanly without deadlock.
    let cyc_err = compile_units_interleaved_parallel(&units, &[(0, 1), (1, 0)], icfg, ccfg, &r4);
    assert!(cyc_err.is_err());

    // Invalid HeartbeatConeRunner (0 workers), duplicate unit_id, and diagnostic-bearing unit
    // (covers sorted DiagBag digest hashing across 1 vs 4 workers).
    assert!(HeartbeatConeRunner::new(0).is_err());
    let dup_err = compile_units_interleaved_parallel(
        &[units[0].clone(), units[0].clone()],
        &[],
        icfg,
        ccfg,
        &r4,
    );
    assert!(dup_err.is_err());
    let diag_units = vec![
        UnitSource {
            unit_id: 10,
            file_id: FileId(10),
            name: "err_a.zed".to_owned(),
            source: "bad_a() -> int = true;\nmain() -> int = bad_a();\n".to_owned(),
        },
        UnitSource {
            unit_id: 11,
            file_id: FileId(11),
            name: "err_b.zed".to_owned(),
            source: "bad_b() -> bool = 42;\nmain() -> bool = bad_b();\n".to_owned(),
        },
    ];
    let drep1 = compile_units_interleaved_parallel(&diag_units, &[], icfg, ccfg, &r1)?;
    let drep4 = compile_units_interleaved_parallel(&diag_units, &[], icfg, ccfg, &r4)?;
    assert!(drep1.diagnostics.has_errors());
    assert_eq!(drep1.workspace_digest, drep4.workspace_digest);
    assert_eq!(drep1.diagnostics.as_slice(), drep4.diagnostics.as_slice());
    Ok(())
}

#[test]
fn interleaved_parallel_units_four_way_differential_parity() -> TestRes {
    let units = vec![
        UnitSource {
            unit_id: 0,
            file_id: FileId(0),
            name: "spec_fold.zed".to_owned(),
            source: r#"
DEBUG = false;
log_side(x: int) -> int { log <- Utf8String(x); x }
maybe_log(flag: bool, x: int) -> int = if flag { log_side(x) } else { x * 3 + 6 };
main() -> int = maybe_log(DEBUG, 12);
"#
            .to_owned(),
        },
        UnitSource {
            unit_id: 1,
            file_id: FileId(1),
            name: "par_bool_crypto.zed".to_owned(),
            source: r#"
@cryptosafe
secret_ok(k: int with taint("secret")) -> bool = (k > 0) &&& (k < 50);
check_pair(a: int, b: int, k: int with taint("secret")) -> int =
    (if (a > 0) &&& (b > 0) { 10 } else { 0 })
    + (if (a < 0) ||| (b == 5) { 20 } else { 0 })
    + (if secret_ok(k) { 12 } else { 0 });
main() -> int = check_pair(3, 5, 7);
"#
            .to_owned(),
        },
        UnitSource {
            unit_id: 2,
            file_id: FileId(2),
            name: "guard_select.zed".to_owned(),
            source: r#"
MODE = 2;
choose(m: int, x: int) -> int = if m == 2 { x * 4 + 2 } else { x - 100 };
main() -> int = choose(MODE, 10);
"#
            .to_owned(),
        },
    ];

    let r4 = HeartbeatConeRunner::new(4)?;
    let rep = compile_units_interleaved_parallel(
        &units,
        &[(0, 2)],
        InterleaveConfig::default(),
        CompileConfig {
            use_prelude: false,
            ..CompileConfig::default()
        },
        &r4,
    )?;
    assert!(!rep.diagnostics.has_errors());
    assert_eq!(rep.units.len(), 3);

    for (u, src_unit) in rep.units.iter().zip(units.iter()) {
        assert!(u.compiled.staged.metrics.max_check_executions <= 1);
        let run_cfg = RunConfig::default();
        let jit_out = run_jit(&u.compiled, &run_cfg, None)?;
        assert_eq!(jit_out.canonical, "int:42");
        if let Some(mix_out) = u.mix.as_ref() {
            let mix_jit = run_zir_jit(
                &mix_out.residual.residual_module,
                &mix_out.residual.residual_rc_plan,
                u.compiled.atoms,
                &u.compiled.interner,
                &run_cfg,
                None,
            )?;
            assert_eq!(mix_jit.canonical, "int:42");
        }
        let orep = verify_differential(&u.name, &src_unit.source, &OracleConfig::default())?;
        assert_eq!(orep.kernel_canonical, "int:42");
        assert_eq!(orep.jit_pre_pe_canonical, "int:42");
        assert_eq!(orep.jit_post_pe_canonical, "int:42");
        assert_eq!(orep.aot_canonical, "int:42");
        assert!(orep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
        assert!(orep.max_check_executions <= 1);
    }
    Ok(())
}

#[test]
fn interleaved_dirty_cone_bridge_early_cutoff_and_zero_leaks() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let make_seed = |id: CanonicalSpecId, def: DefId, tag: u8, write: bool, interner: &Interner| {
        let mut f = FactSummary::empty();
        f.effects.writes_external = write;
        let ch = CanonicalSpecHash(Digest::from_bytes([tag; 32]));
        let ld = hash_settled_facts(id, ch, &f, false, false, interner);
        SpecFactSeed {
            id,
            source_def: def,
            canonical_hash: ch,
            local_fact_digest: ld,
            local_facts: f,
            merged_keys: Vec::new(),
            is_cryptosafe: false,
            clears_taints: false,
            has_pe_barrier: true,
            span: sp,
        }
    };

    let leaf = CanonicalSpecId::Base(DefId(0));
    let mid = CanonicalSpecId::Shared(0);
    let top = CanonicalSpecId::Base(DefId(1));
    let input = FactWaveInput {
        seeds: vec![
            make_seed(leaf, DefId(0), 1, false, &interner),
            make_seed(mid, DefId(1), 2, false, &interner),
            make_seed(top, DefId(2), 3, false, &interner),
        ],
        live_edges: vec![(top, mid), (mid, leaf)],
        upstream_pruned_edges: 0,
        guards: Vec::new(),
    };
    let report = run_fact_waves(&input, &interner, StageLimits::default())?;
    let mut cache = FactWaveCache::from_wave(&input, &report);

    let mut bridge = InterleavedDirtyBridge::from_fact_cache(&cache)?;
    let mut heap = RtHeap::new();

    // Wave 1: initial population evaluates derived callers (`mid`, `top`).
    let topo1 = cache.export_dirty_cone_topology();
    let w1 = bridge.commit_topology_wave(&mut heap, 1, &topo1)?;
    assert_eq!(w1.evaluated_nodes.len(), 2);
    assert!(w1.cutoff_nodes.is_empty());

    // Wave 2: unchanged edit -> O(1) Adapton early cutoff! Zero derived nodes re-evaluated!
    let w2 = bridge.commit_topology_wave(&mut heap, 2, &topo1)?;
    assert!(w2.evaluated_nodes.is_empty());
    assert_eq!(w2.cutoff_nodes.len(), topo1.nodes.len());

    // Wave 3: leaf changes effect (`writes_external: true`) -> dirty cone propagates cleanly.
    let edited_leaf = make_seed(leaf, DefId(0), 9, true, &interner);
    let inc =
        cache.apply_incremental_wave(&[edited_leaf], None, &interner, StageLimits::default())?;
    assert!(!inc.changed_settled.is_empty());
    let topo3 = cache.export_dirty_cone_topology();
    let w3 = bridge.commit_topology_wave(&mut heap, 3, &topo3)?;
    assert_eq!(w3.evaluated_nodes.len(), 2);
    assert_eq!(bridge.stats().wave_count, 3);

    // Deterministic single-point teardown: live_objects() == 0!
    let released = bridge.release_all(&mut heap)?;
    assert!(released > 0);
    assert_eq!(heap.live_objects(), 0);

    // Fail-closed DirtyConeGraph validation on non-monotone rank edge + out-of-bounds edge dst.
    let bad_topo = zed_stage::fact_wave::FactConeTopology {
        nodes: vec![
            zed_stage::fact_wave::FactConeNode {
                scc_id: 0,
                rank: 2,
                members: vec![leaf],
                digest: Digest::ZERO,
            },
            zed_stage::fact_wave::FactConeNode {
                scc_id: 1,
                rank: 1,
                members: vec![mid],
                digest: Digest::ZERO,
            },
        ],
        edges: vec![
            zed_stage::fact_wave::FactConeEdge { src: 0, dst: 1 },
            zed_stage::fact_wave::FactConeEdge { src: 0, dst: 99 },
        ],
    };
    assert!(InterleavedDirtyBridge::from_topology(&bad_topo).is_err());

    // Fail-closed RtHeap budget exhaustion on both input allocation and derived-node allocation.
    let mut bridge_lim = InterleavedDirtyBridge::from_fact_cache(&cache)?;
    let mut tiny_heap = RtHeap::with_memory_limit(1);
    assert!(
        bridge_lim
            .commit_topology_wave(&mut tiny_heap, 1, &topo1)
            .is_err()
    );
    let _ = bridge_lim.release_all(&mut tiny_heap)?;
    assert_eq!(tiny_heap.live_objects(), 0);

    let mut bridge_mid = InterleavedDirtyBridge::from_fact_cache(&cache)?;
    let mut mid_heap = RtHeap::with_memory_limit(96);
    assert!(
        bridge_mid
            .commit_topology_wave(&mut mid_heap, 1, &topo1)
            .is_err()
    );
    let _ = bridge_mid.release_all(&mut mid_heap)?;
    assert_eq!(mid_heap.live_objects(), 0);

    // P0-3: Fail-closed mismatched topology node count AND 2-input-root mid-loop OOM rollback
    //       proving `live_objects() == 0` IMMEDIATELY on error (even before `release_all`)!
    let short_topo = zed_stage::fact_wave::FactConeTopology {
        nodes: vec![topo1.nodes[0].clone()],
        edges: Vec::new(),
    };
    let mut bridge_short = InterleavedDirtyBridge::from_fact_cache(&cache)?;
    let mut clean_heap = RtHeap::new();
    assert!(
        bridge_short
            .commit_topology_wave(&mut clean_heap, 1, &short_topo)
            .is_err()
    );
    assert_eq!(clean_heap.live_objects(), 0);

    let two_root_topo = zed_stage::fact_wave::FactConeTopology {
        nodes: vec![
            zed_stage::fact_wave::FactConeNode {
                scc_id: 0,
                rank: 0,
                members: vec![leaf],
                digest: Digest::from_bytes([1u8; 32]),
            },
            zed_stage::fact_wave::FactConeNode {
                scc_id: 1,
                rank: 0,
                members: vec![mid],
                digest: Digest::from_bytes([2u8; 32]),
            },
            zed_stage::fact_wave::FactConeNode {
                scc_id: 2,
                rank: 1,
                members: vec![top],
                digest: Digest::from_bytes([3u8; 32]),
            },
        ],
        edges: vec![
            zed_stage::fact_wave::FactConeEdge { src: 0, dst: 2 },
            zed_stage::fact_wave::FactConeEdge { src: 1, dst: 2 },
        ],
    };
    let mut bridge_two = InterleavedDirtyBridge::from_topology(&two_root_topo)?;
    // Measure exact live bytes of 1 input OwnedWord so input 0 succeeds and input 1 OOMs!
    let mut probe_heap = RtHeap::new();
    let probe_word = probe_heap.alloc_bytes_owned(Digest::ZERO.as_bytes())?;
    let one_word_bytes = probe_heap.stats().live_bytes;
    probe_heap.release(probe_word)?;
    assert_eq!(probe_heap.live_objects(), 0);

    let mut oom_heap = RtHeap::with_memory_limit(one_word_bytes);
    assert!(
        bridge_two
            .commit_topology_wave(&mut oom_heap, 1, &two_root_topo)
            .is_err()
    );
    assert_eq!(oom_heap.live_objects(), 0);

    let _ = &mut interner;
    Ok(())
}

#[test]
fn interleaved_unit_diagnostics_and_refused_once_cycle() -> TestRes {
    let runner = HeartbeatConeRunner::new(2)?;
    let bad_unit = UnitSource {
        unit_id: 0,
        file_id: zed_span::FileId(0),
        name: "bad_diag.zed".to_owned(),
        source: "main() -> int = \"not_an_int\";".to_owned(),
    };
    let report = compile_units_interleaved_parallel(
        &[bad_unit],
        &[],
        InterleaveConfig::default(),
        CompileConfig::default(),
        &runner,
    )?;
    assert!(report.diagnostics.has_errors());
    assert!(report.units[0].compiled.middle_end.is_none());

    let cyc_units = vec![
        UnitSource {
            unit_id: 0,
            file_id: zed_span::FileId(0),
            name: "cyc_a.zed".to_owned(),
            source: "main() -> int = 1;".to_owned(),
        },
        UnitSource {
            unit_id: 1,
            file_id: zed_span::FileId(1),
            name: "cyc_b.zed".to_owned(),
            source: "main() -> int = 2;".to_owned(),
        },
    ];
    let err = compile_units_interleaved_parallel(
        &cyc_units,
        &[(0, 1), (1, 0)],
        InterleaveConfig::default(),
        CompileConfig::default(),
        &runner,
    )
    .expect_err("cyclic unit dependencies must fail closed");
    assert!(err.to_string().contains("refused"), "unexpected err: {err}");

    // Exercise 1-worker inline path AND invalid dependency edge error path.
    let single_runner = HeartbeatConeRunner::new(1)?;
    let ok_single = compile_units_interleaved_parallel(
        &cyc_units,
        &[],
        InterleaveConfig::default(),
        CompileConfig::default(),
        &single_runner,
    )?;
    assert_eq!(ok_single.units.len(), 2);
    assert!(
        compile_units_interleaved_parallel(
            &cyc_units,
            &[(0, 99)],
            InterleaveConfig::default(),
            CompileConfig::default(),
            &runner,
        )
        .is_err()
    );
    let wave_unit = UnitSource {
        unit_id: 0,
        file_id: zed_span::FileId(0),
        name: "cyc_const.zed".to_owned(),
        source: "A = B + 1;\nB = A + 1;\nmain() -> int = A;\n".to_owned(),
    };
    assert!(
        compile_units_interleaved_parallel(
            &[wave_unit],
            &[],
            InterleaveConfig::default(),
            CompileConfig::default(),
            &runner,
        )
        .is_err()
    );
    Ok(())
}
