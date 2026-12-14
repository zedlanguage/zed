//! Audit-18 remediation regression suite for `zed_rt::reactive_dag`:
//! - `P0-1`: `set_input` rejected after initialization (`InitOnceAlreadyBound` / `InputMutationAfterInit`)
//! - `P0-2`: generation-tagged lazy deletion + amortized queue compaction (`<= 2*live + 16`) & LRU order
//! - `P1-6`: use-after-`release_all` fails closed with `DagReleased`
//! - `P1-7`: mid-wave error poisons DAG (`DagPoisoned`) without leaking; pre-commit errors do not poison
//! - `P1-8`: untrusted input taint propagation enforced at `compile()` (`SecurityViolation`)
//! - `P1-9`: memo budget accounts for heap payload bytes (`estimate_owned_word_bytes`)

#![forbid(unsafe_code)]

use std::error::Error;

use zed_rt::reactive_dag::{
    ReactiveDag, ReactiveDagConfig, ReactiveDagError, RtAction, RtNodeId, RtNodeSpec, RtOp,
    RtStratum,
};
use zed_rt::{OwnedWord, RtHeap};

type TestRes = Result<(), Box<dyn Error>>;

fn mk(
    id: u32,
    stratum: RtStratum,
    action: RtAction,
    op: RtOp,
    inputs: Vec<u32>,
    is_untrusted: bool,
) -> RtNodeSpec {
    RtNodeSpec {
        id: RtNodeId(id),
        stratum,
        action,
        op,
        inputs: inputs.into_iter().map(RtNodeId).collect(),
        is_untrusted,
        is_secret: false,
    }
}

fn three_node_specs() -> Vec<RtNodeSpec> {
    vec![
        mk(
            0,
            RtStratum::InitOnce,
            RtAction::HoistInitOnce,
            RtOp::InputSlot(0),
            vec![],
            false,
        ),
        mk(
            1,
            RtStratum::WaveReactive,
            RtAction::InlineRecompute,
            RtOp::InputSlot(1),
            vec![],
            false,
        ),
        mk(
            2,
            RtStratum::WaveReactive,
            RtAction::InlineRecompute,
            RtOp::Add,
            vec![0, 1],
            false,
        ),
    ]
}

fn select_memo_specs(max_entries: usize, untrusted: bool) -> Vec<RtNodeSpec> {
    vec![
        mk(
            0,
            RtStratum::Static,
            RtAction::FoldStatic,
            RtOp::ConstBool(true),
            vec![],
            false,
        ),
        mk(
            1,
            RtStratum::WaveReactive,
            RtAction::InlineRecompute,
            RtOp::InputSlot(0),
            vec![],
            untrusted,
        ),
        mk(
            2,
            RtStratum::WaveReactive,
            RtAction::MemoCheckpoint { max_entries },
            RtOp::Select,
            vec![0, 1, 1],
            untrusted,
        ),
    ]
}

#[test]
fn p0_1_set_input_after_init_rejected_and_releases_word() -> TestRes {
    let mut heap = RtHeap::new();
    let mut dag = ReactiveDag::compile(
        &mut heap,
        three_node_specs(),
        vec![RtNodeId(2)],
        ReactiveDagConfig::balanced(),
    )?;
    dag.set_input(&mut heap, 0, OwnedWord::int(10))?;
    let (outs, _) = dag.eval_wave(&mut heap, vec![(1, OwnedWord::int(5))])?;
    assert_eq!(outs[0].as_int(), Some(15));
    for w in outs {
        heap.release(w)?;
    }

    let w_io = heap.alloc_rope_str_owned("rejected_io")?;
    assert_eq!(
        dag.set_input(&mut heap, 0, w_io),
        Err(ReactiveDagError::InitOnceAlreadyBound { slot: 0 })
    );
    let w_wv = heap.alloc_rope_str_owned("rejected_wave")?;
    assert_eq!(
        dag.set_input(&mut heap, 1, w_wv),
        Err(ReactiveDagError::InputMutationAfterInit { slot: 1 })
    );
    let (outs2, _) = dag.eval_wave(&mut heap, vec![(1, OwnedWord::int(7))])?;
    assert_eq!(outs2[0].as_int(), Some(17));
    for w in outs2 {
        heap.release(w)?;
    }
    dag.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn p0_2_memo_queues_bounded_under_distinct_and_alternating_waves() -> TestRes {
    let mut heap = RtHeap::new();
    let specs = vec![
        mk(
            0,
            RtStratum::WaveReactive,
            RtAction::InlineRecompute,
            RtOp::InputSlot(0),
            vec![],
            false,
        ),
        mk(
            1,
            RtStratum::WaveReactive,
            RtAction::MemoCheckpoint { max_entries: 4 },
            RtOp::Add,
            vec![0, 0],
            false,
        ),
    ];
    let mut dag = ReactiveDag::compile(
        &mut heap,
        specs.clone(),
        vec![RtNodeId(1)],
        ReactiveDagConfig::balanced(),
    )?;
    for i in 0..10_000_i64 {
        let (outs, _) = dag.eval_wave(&mut heap, vec![(0, OwnedWord::int(i))])?;
        assert_eq!(outs[0].as_int(), Some(i * 2));
        for w in outs {
            heap.release(w)?;
        }
    }
    let st = dag.memo_queue_stats();
    let bound = 2 * st.live + 16;
    assert!(st.node_max <= bound && st.trusted <= bound && st.untrusted <= bound);
    dag.release_all(&mut heap)?;

    let mut dag2 = ReactiveDag::compile(
        &mut heap,
        specs,
        vec![RtNodeId(1)],
        ReactiveDagConfig::balanced(),
    )?;
    for i in 0..10_000_i64 {
        let k = i & 1;
        let (outs, _) = dag2.eval_wave(&mut heap, vec![(0, OwnedWord::int(k))])?;
        assert_eq!(outs[0].as_int(), Some(k * 2));
        for w in outs {
            heap.release(w)?;
        }
    }
    let st2 = dag2.memo_queue_stats();
    let bound2 = 2 * st2.live + 16;
    assert!(st2.node_max <= bound2 && st2.trusted <= bound2);
    dag2.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn p0_2_stale_entry_no_misorder_on_lru_eviction() -> TestRes {
    let mut heap = RtHeap::new();
    let specs = vec![
        mk(
            0,
            RtStratum::WaveReactive,
            RtAction::InlineRecompute,
            RtOp::InputSlot(0),
            vec![],
            false,
        ),
        mk(
            1,
            RtStratum::WaveReactive,
            RtAction::MemoCheckpoint { max_entries: 2 },
            RtOp::Add,
            vec![0, 0],
            false,
        ),
    ];
    let mut dag = ReactiveDag::compile(
        &mut heap,
        specs,
        vec![RtNodeId(1)],
        ReactiveDagConfig::balanced(),
    )?;
    for &(v, want_hit) in &[(10i64, 0usize), (20, 0), (10, 1)] {
        let (outs, tel) = dag.eval_wave(&mut heap, vec![(0, OwnedWord::int(v))])?;
        assert_eq!(tel.memo_hits, want_hit);
        for w in outs {
            heap.release(w)?;
        }
    }
    let (outs3, tel3) = dag.eval_wave(&mut heap, vec![(0, OwnedWord::int(30))])?;
    assert_eq!(tel3.memo_evictions, 1);
    for w in outs3 {
        heap.release(w)?;
    }
    let (outs4, tel4) = dag.eval_wave(&mut heap, vec![(0, OwnedWord::int(10))])?;
    assert_eq!(tel4.memo_hits, 1);
    for w in outs4 {
        heap.release(w)?;
    }
    dag.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn p0_2_untrusted_compaction_and_zero_budget_edges() -> TestRes {
    let mut heap = RtHeap::new();
    let mut u_dag = ReactiveDag::compile(
        &mut heap,
        select_memo_specs(2, true),
        vec![RtNodeId(2)],
        ReactiveDagConfig {
            memo_budget_bytes: 16_384,
            max_untrusted_entries: 2,
            entry_overhead_bytes: 64,
        },
    )?;
    for i in 0..48_i64 {
        let (outs, _) = u_dag.eval_wave(&mut heap, vec![(0, OwnedWord::int(i & 1))])?;
        for w in outs {
            heap.release(w)?;
        }
    }
    let ust = u_dag.memo_queue_stats();
    assert!(ust.untrusted <= 2 * ust.live + 16);
    u_dag.release_all(&mut heap)?;

    let mut zero_u = ReactiveDag::compile(
        &mut heap,
        select_memo_specs(2, true),
        vec![RtNodeId(2)],
        ReactiveDagConfig {
            memo_budget_bytes: 16_384,
            max_untrusted_entries: 0,
            entry_overhead_bytes: 64,
        },
    )?;
    let (o0, _) = zero_u.eval_wave(&mut heap, vec![(0, OwnedWord::int(7))])?;
    assert_eq!(zero_u.memo_bytes_used(), 0);
    for w in o0 {
        heap.release(w)?;
    }
    zero_u.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn p1_6_use_after_release_fails_closed() -> TestRes {
    let mut heap = RtHeap::new();
    let mut dag = ReactiveDag::compile(
        &mut heap,
        three_node_specs(),
        vec![RtNodeId(2)],
        ReactiveDagConfig::balanced(),
    )?;
    dag.release_all(&mut heap)?;
    let w1 = heap.alloc_rope_str_owned("after_rel_1")?;
    assert_eq!(
        dag.set_input(&mut heap, 0, w1),
        Err(ReactiveDagError::DagReleased)
    );
    let w2 = heap.alloc_rope_str_owned("after_rel_2")?;
    assert!(matches!(
        dag.eval_wave(&mut heap, vec![(1, w2)]),
        Err(ReactiveDagError::DagReleased)
    ));
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn p1_7_poisoned_after_midwave_error_and_precommit_safe() -> TestRes {
    let mut heap = RtHeap::new();
    let mut other_heap = RtHeap::new();
    let mut dag = ReactiveDag::compile(
        &mut heap,
        three_node_specs(),
        vec![RtNodeId(2)],
        ReactiveDagConfig::balanced(),
    )?;
    let (o0, _) = dag.eval_wave(
        &mut heap,
        vec![(0, OwnedWord::int(3)), (1, OwnedWord::int(4))],
    )?;
    for w in o0 {
        heap.release(w)?;
    }
    assert!(matches!(
        dag.eval_wave(&mut heap, vec![(0, OwnedWord::int(9))]),
        Err(ReactiveDagError::InitOnceAlreadyBound { slot: 0 })
    ));
    let (o1, _) = dag.eval_wave(&mut heap, vec![(1, OwnedWord::int(6))])?;
    assert_eq!(o1[0].as_int(), Some(9));
    for w in o1 {
        heap.release(w)?;
    }
    let foreign = other_heap.alloc_rope_str_owned("foreign_heap_err_payload")?;
    assert!(matches!(
        dag.eval_wave(&mut heap, vec![(1, foreign)]),
        Err(ReactiveDagError::HeapError(_))
    ));
    let after_poison = heap.alloc_rope_str_owned("post_poison")?;
    assert!(matches!(
        dag.eval_wave(&mut heap, vec![(1, after_poison)]),
        Err(ReactiveDagError::DagPoisoned)
    ));
    dag.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn p1_8_untrusted_taint_propagated() -> TestRes {
    let mut heap = RtHeap::new();
    let bad_specs = vec![
        mk(
            0,
            RtStratum::WaveReactive,
            RtAction::InlineRecompute,
            RtOp::InputSlot(0),
            vec![],
            true,
        ),
        mk(
            1,
            RtStratum::WaveReactive,
            RtAction::MemoCheckpoint { max_entries: 4 },
            RtOp::Add,
            vec![0, 0],
            false,
        ),
    ];
    assert!(matches!(
        ReactiveDag::compile(
            &mut heap,
            bad_specs,
            vec![RtNodeId(1)],
            ReactiveDagConfig::balanced()
        ),
        Err(ReactiveDagError::SecurityViolation { node: 1, .. })
    ));
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn p1_9_memo_charges_nested_shared_payload_bytes() -> TestRes {
    let mut heap = RtHeap::new();
    let cfg_small = ReactiveDagConfig {
        memo_budget_bytes: 1_024,
        max_untrusted_entries: 4,
        entry_overhead_bytes: 80,
    };
    let mut dag = ReactiveDag::compile(
        &mut heap,
        select_memo_specs(4, false),
        vec![RtNodeId(2)],
        cfg_small,
    )?;
    let elems: Vec<OwnedWord> = (0..1_024_i64).map(OwnedWord::int).collect();
    let elem_refs: Vec<&OwnedWord> = elems.iter().collect();
    let big_arr = heap.alloc_array_owned(&elem_refs)?;
    let (outs, _) = dag.eval_wave(&mut heap, vec![(0, big_arr)])?;
    assert_eq!(dag.memo_bytes_used(), 0);
    for w in outs {
        heap.release(w)?;
    }
    dag.release_all(&mut heap)?;

    let mut dag_big = ReactiveDag::compile(
        &mut heap,
        select_memo_specs(4, false),
        vec![RtNodeId(2)],
        ReactiveDagConfig::balanced(),
    )?;
    let s_inner = heap.alloc_rope_str_owned("shared_child")?;
    let nested_arr = heap.alloc_array_owned(&[&s_inner, &s_inner])?;
    let a2 = heap.alloc_array_owned(&elem_refs)?;
    let tup = heap.alloc_tuple_owned(&[&a2, &nested_arr, &nested_arr])?;
    heap.release(a2)?;
    heap.release(nested_arr)?;
    heap.release(s_inner)?;
    let (outs2, _) = dag_big.eval_wave(&mut heap, vec![(0, tup)])?;
    assert!(dag_big.memo_bytes_used() > 8_000);
    for w in outs2 {
        heap.release(w)?;
    }
    dag_big.release_all(&mut heap)?;
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}
