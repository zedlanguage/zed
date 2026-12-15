//! Adversarial work-stealing, nested `ParFork` / `CancelGroup`,
//! `ConcurrentMemoArena` atomic RC zero-leak, and DBSP / Reactive DAG
//! determinism and zero-leak stress tests.

#![forbid(unsafe_code)]

use std::error::Error;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Barrier, Mutex};
use std::time::Duration;

use zed_rt::dag_exec::{
    ParForkOutcome, SpecBranchResult, SpecPolicyRuntime, eval_par_fork_all, eval_par_fork_cancel,
    eval_speculative_select,
};
use zed_rt::dbsp::{DbspPlanBuilder, JoinColumn, JoinProjection, PlanOp, StepControl};
use zed_rt::reactive_dag::{
    ReactiveDag, ReactiveDagConfig, RtAction, RtNodeId, RtNodeSpec, RtOp, RtStratum,
};
use zed_rt::{
    ArenaPolicy, ConcurrentInsertOutcome, ConcurrentMemoArena, FactAddr, FactDomain, FactHasher,
    HeartbeatConfig, HeartbeatMode, HeartbeatScheduler, MemoLimits, OwnedWord, ParBoolLaneResult,
    ParBoolOutcome, PromotedWord, RtHeap, RtParBoolOp, ZBatch, ZEntry,
};

type TestRes = Result<(), Box<dyn Error>>;

const TIMED: HeartbeatMode = HeartbeatMode::Timed {
    interval: Duration::from_micros(50),
    check_stride: 1,
};

fn make_sched(workers: usize) -> Result<HeartbeatScheduler, Box<dyn Error>> {
    let mut cfg = HeartbeatConfig::with_workers(workers);
    cfg.mode = TIMED;
    Ok(HeartbeatScheduler::new(cfg)?)
}

fn hash_tag(domain: FactDomain, tag: u64) -> FactAddr {
    let mut h = FactHasher::new(domain);
    h.write_u64(tag);
    h.finish()
}

#[test]
fn work_stealing_nested_par_fork_and_cancel_stress() -> TestRes {
    for &workers in &[1usize, 2, 4, 8] {
        let sched = make_sched(workers)?;
        for round in 0..16usize {
            let out = eval_par_fork_all(12, &sched, None, |i, tok, _| {
                let inner = eval_par_fork_all(4, &sched, Some(tok), |j, _, _| {
                    if round % 3 == 1 && i == 5 && j == 2 {
                        SpecBranchResult::Err(502u32)
                    } else if round % 3 == 1 && i == 9 && j == 0 {
                        SpecBranchResult::Err(900u32)
                    } else {
                        SpecBranchResult::Ok((i * 10 + j) as i64)
                    }
                });
                match inner {
                    ParForkOutcome::Values(vs) => SpecBranchResult::Ok(vs.into_iter().sum::<i64>()),
                    ParForkOutcome::Failure(err) => SpecBranchResult::Err(err),
                    ParForkOutcome::Cancelled | ParForkOutcome::Selected { .. } => {
                        SpecBranchResult::Cancelled
                    }
                }
            });
            if round % 3 == 1 {
                assert_eq!(out, ParForkOutcome::Failure(502));
            } else {
                let exp: Vec<i64> = (0..12usize).map(|i| (40 * i + 6) as i64).collect();
                assert_eq!(out, ParForkOutcome::Values(exp));
            }

            let cancel_out = eval_par_fork_cancel(RtParBoolOp::And, 8, Some(&sched), |i, tok| {
                if i == 3 {
                    ParBoolLaneResult::Bool(false)
                } else if i == 6 {
                    ParBoolLaneResult::Failure(666u32)
                } else {
                    let mut acc = 0usize;
                    while acc < 64 && !tok.is_cancelled() {
                        acc += 1;
                    }
                    ParBoolLaneResult::Bool(true)
                }
            });
            assert!(matches!(
                cancel_out,
                ParBoolOutcome::Bool(false) | ParBoolOutcome::Failure(666)
            ));
            let det_cancel = eval_par_fork_cancel(RtParBoolOp::And, 8, Some(&sched), |i, tok| {
                if i == 3 {
                    ParBoolLaneResult::<u32>::Bool(false)
                } else {
                    let mut acc = 0usize;
                    while acc < 64 && !tok.is_cancelled() {
                        acc += 1;
                    }
                    ParBoolLaneResult::Bool(true)
                }
            });
            assert_eq!(det_cancel, ParBoolOutcome::Bool(false));

            // Deterministic late-lane-fails-first barrier: lane 3 fails immediately,
            // lane 1 waits until lane 3 has failed, yet lane 1's nested ParFork
            // MUST NOT be cancelled and must still win with Failure(101), while
            // lane 5 (> 3) observes cancellation.
            if workers >= 2 && round == 0 {
                let late_done = AtomicUsize::new(0);
                let out_det = eval_par_fork_all(6, &sched, None, |i, tok, _| match i {
                    3 => {
                        late_done.store(1, Ordering::Release);
                        SpecBranchResult::Err(303u32)
                    }
                    1 => {
                        let mut spins = 0usize;
                        while late_done.load(Ordering::Acquire) == 0 && spins < 50_000 {
                            std::hint::spin_loop();
                            spins += 1;
                        }
                        match eval_par_fork_all(2, &sched, Some(tok), |j, _, _| {
                            if j == 1 {
                                SpecBranchResult::Err(101u32)
                            } else {
                                SpecBranchResult::Ok(1i64)
                            }
                        }) {
                            ParForkOutcome::Failure(e) => SpecBranchResult::Err(e),
                            ParForkOutcome::Values(_) => SpecBranchResult::Ok(0),
                            ParForkOutcome::Cancelled | ParForkOutcome::Selected { .. } => {
                                SpecBranchResult::Cancelled
                            }
                        }
                    }
                    _ => SpecBranchResult::Ok(i as i64),
                });
                assert_eq!(out_det, ParForkOutcome::Failure(101));
            }

            let mut sink = Vec::new();
            let (sel, _) = eval_speculative_select(
                3,
                SpecPolicyRuntime::default(),
                &sched,
                None,
                |_| SpecBranchResult::<usize, u32>::Ok(1),
                |arm, _, tx| {
                    tx.record((arm as i64) * 100);
                    SpecBranchResult::Ok((arm as i64) * 42)
                },
                &mut sink,
            );
            assert_eq!(
                sel,
                ParForkOutcome::Selected {
                    arm_idx: 1,
                    value: 42
                }
            );
            assert_eq!(sink, vec![100]);
        }
    }
    Ok(())
}

#[test]
fn concurrent_memo_and_atomic_rc_contention_zero_leak() -> TestRes {
    let mut heap = RtHeap::new();
    let total_keys = 128usize;
    let mut base = Vec::with_capacity(total_keys);
    for i in 0..total_keys {
        let owned = heap.alloc_rope_str_owned(&format!("memo_val_{i}"))?;
        base.push(PromotedWord::promote(&mut heap, owned).map_err(|(_, e)| e)?);
    }
    let mut per_thread: Vec<Vec<PromotedWord>> = Vec::with_capacity(8);
    for _ in 0..8 {
        let mut copy = Vec::with_capacity(total_keys);
        for pw in &base {
            copy.push(pw.retain_on_heap(&heap)?);
        }
        per_thread.push(copy);
    }

    let limits = MemoLimits::unbounded().with_max_entries(1024);
    let arena = Arc::new(ConcurrentMemoArena::with_initial_capacity(
        16,
        limits,
        ArenaPolicy::Standard,
    ));
    let barrier = Arc::new(Barrier::new(8));
    let inserted = Arc::new(AtomicUsize::new(0));
    let errors = Arc::new(AtomicUsize::new(0));
    let dups = Mutex::new(Vec::<PromotedWord>::new());

    std::thread::scope(|s| {
        for (tid, my_vals) in per_thread.into_iter().enumerate() {
            let arena = Arc::clone(&arena);
            let barrier = Arc::clone(&barrier);
            let inserted = Arc::clone(&inserted);
            let errors = Arc::clone(&errors);
            let dups = &dups;
            s.spawn(move || {
                barrier.wait();
                for (k, val) in my_vals.into_iter().enumerate() {
                    let idx = (k + tid * 17) % total_keys;
                    let key = hash_tag(FactDomain::FactAddr, idx as u64);
                    let dig = hash_tag(FactDomain::Value, idx as u64);
                    match arena.insert(key, val, dig, 1) {
                        Ok(ConcurrentInsertOutcome::Inserted) => {
                            inserted.fetch_add(1, Ordering::Relaxed);
                        }
                        Ok(ConcurrentInsertOutcome::AlreadyPresent { rejected, .. }) => {
                            if let Ok(mut g) = dups.lock() {
                                g.push(rejected);
                            }
                        }
                        Err((ret, e)) => {
                            if let Ok(mut g) = dups.lock() {
                                g.push(ret);
                            }
                            let _ = e;
                            errors.fetch_add(1, Ordering::Relaxed);
                        }
                    }
                    assert!(arena.get_and_touch(key, tid as u64 + 1).is_some());
                }
            });
        }
    });

    assert_eq!(
        errors.load(Ordering::Relaxed),
        0,
        "unexpected insert errors"
    );
    assert_eq!(inserted.load(Ordering::Relaxed), total_keys);
    assert_eq!(arena.len(), total_keys);
    for dup in dups.into_inner()? {
        dup.release(&mut heap).map_err(|(_, e)| e)?;
    }
    for pw in base {
        pw.release(&mut heap).map_err(|(_, e)| e)?;
    }
    let mut arena = Arc::try_unwrap(arena).map_err(|_| "arena arc still shared")?;
    assert_eq!(arena.release_all(&mut heap)?, total_keys);
    assert_eq!(heap.live_objects(), 0, "ConcurrentMemoArena leaked objects");
    Ok(())
}

#[test]
fn dbsp_two_phase_and_reactive_dag_determinism_zero_leak() -> TestRes {
    let mut b = DbspPlanBuilder::new();
    let (l, r) = (b.input("L")?, b.input("R")?);
    let joined = b.push(PlanOp::Join {
        left: l,
        right: r,
        proj: JoinProjection {
            key: JoinColumn::Key,
            val: JoinColumn::Left,
        },
    })?;
    let out = b.push(PlanOp::Distinct { src: joined })?;
    let out_pos = b.output("out", out)?;
    let plan = b.build()?;
    let mut handle = plan.instantiate()?;

    let (mut hist_l, mut hist_r) = (Vec::new(), Vec::new());
    for epoch in 0..16i64 {
        let dl = ZBatch::singleton(epoch % 5, epoch, 1);
        let dr = ZBatch::singleton(epoch % 5, epoch * 10, 1);
        if epoch % 3 == 1 {
            let snap = handle.snapshot_state();
            handle.stage(&[dl, dr])?;
            assert!(
                handle
                    .prepare_with(&mut |n| {
                        if n == joined {
                            StepControl::Abort
                        } else {
                            StepControl::Continue
                        }
                    })
                    .is_err()
            );
            assert_eq!(handle.snapshot_state(), snap);
        } else {
            let _ = handle.step(&[dl, dr])?;
            hist_l.push(ZEntry::new(epoch % 5, epoch, 1));
            hist_r.push(ZEntry::new(epoch % 5, epoch * 10, 1));
        }
        let mut fresh = plan.instantiate()?;
        let _ = fresh.step(&[
            ZBatch::from_unsorted(hist_l.clone())?,
            ZBatch::from_unsorted(hist_r.clone())?,
        ])?;
        assert_eq!(
            handle.output_snapshot(out_pos),
            fresh.output_snapshot(out_pos)
        );
    }

    let mk = |id, action, op, inputs: &[u32]| RtNodeSpec {
        id: RtNodeId(id),
        stratum: RtStratum::WaveReactive,
        action,
        op,
        inputs: inputs.iter().copied().map(RtNodeId).collect(),
        is_untrusted: false,
        is_secret: false,
    };
    let specs = vec![
        mk(0, RtAction::InlineRecompute, RtOp::InputSlot(0), &[]),
        mk(
            1,
            RtAction::MemoCheckpoint { max_entries: 16 },
            RtOp::HeapArrayMake,
            &[0, 0],
        ),
        mk(2, RtAction::InlineRecompute, RtOp::HeapArraySum, &[1]),
    ];
    let (mut ha, mut hb) = (RtHeap::new(), RtHeap::new());
    let mut da = ReactiveDag::compile(
        &mut ha,
        specs.clone(),
        vec![RtNodeId(2)],
        ReactiveDagConfig::tiny(),
    )?;
    let mut db = ReactiveDag::compile(
        &mut hb,
        specs,
        vec![RtNodeId(2)],
        ReactiveDagConfig::throughput(),
    )?;
    for wave in 0..12i64 {
        let (oa, _) = da.eval_wave(&mut ha, vec![(0, OwnedWord::int(wave / 2))])?;
        let (ob, _) = db.eval_wave(&mut hb, vec![(0, OwnedWord::int(wave / 2))])?;
        assert_eq!(oa[0].as_raw_word(), ob[0].as_raw_word());
        assert_eq!(oa[0].as_raw_word().as_int(), Some((wave / 2) * 2));
        for w in oa {
            ha.release(w)?;
        }
        for w in ob {
            hb.release(w)?;
        }
    }
    da.release_all(&mut ha)?;
    db.release_all(&mut hb)?;
    assert_eq!((ha.live_objects(), hb.live_objects()), (0, 0));
    Ok(())
}
