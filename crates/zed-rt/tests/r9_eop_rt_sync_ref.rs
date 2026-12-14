//! Comprehensive runtime, concurrency, edge-case, zero-leak, and negative-control
//! tests for `R9-02c/eop-workflows`:
//! - `CancelGroup` EOP combinators (`race`, `delay`, `on_interrupt`)
//! - Capability-scoped `PureRef` (lock-free CAS) & `SyncRefHandle` (serialized effects)
//! - Virtual `TestClockRt` (`adjust_ms`, `#clockHang`) & composable `TestAspectRunner`

#![forbid(unsafe_code)]

use std::error::Error;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Barrier};
use std::thread;
use std::time::Duration;

use zed_rt::cancel_group::{
    CancelGroup, CancelToken, DEFAULT_HANG_POLL_THRESHOLD, DelayOutcome, EOP_ATOM_CANCELLED,
    EOP_ATOM_CLOCK_HANG, EopCancelError, EopEffectUpdateError, EopRefError, PureRef,
    RaceBranchResult, RaceOutcome, RefCapabilityGrant, ScalarCasWord, SyncRefHandle, TestAspect,
    TestAspectError, TestAspectRunner, TestClockError, TestClockRt, TimerId, TimerPoll,
    UpdaterEffectContract, delay_monotonic, delay_virtual, on_interrupt_scope, race_owned_words,
    race_parallel, race_serial, race_serial_with_cleanup, race_virtual,
};
use zed_rt::{
    HeartbeatConfig, HeartbeatScheduler, ManagedResource, ResourceSpec, ResourceTracker, RtHeap,
};

type TestRes = Result<(), Box<dyn Error>>;

struct DummyHandle(usize);
struct DummySpec;

impl ResourceSpec<DummyHandle, usize, ()> for DummySpec {
    const TYPE_NAME: &'static str = "EopDummyRes";
    fn init(cfg: usize) -> Result<DummyHandle, ()> {
        Ok(DummyHandle(cfg))
    }
    fn close(resource: DummyHandle) {
        let _ = resource.0;
    }
}

#[test]
fn on_interrupt_executes_strictly_once_and_propagates_outcomes() -> TestRes {
    // 1. Register before cancel -> runs strictly once on transition, never on repeated cancels.
    let group = CancelGroup::new(3);
    let hits = Arc::new(AtomicUsize::new(0));
    let h1 = Arc::clone(&hits);
    let mut reg = group.on_interrupt(move || {
        h1.fetch_add(1, Ordering::SeqCst);
    });
    assert!(!reg.was_invoked());
    let dbg_str = format!("{:?}", group.root_token());
    assert!(dbg_str.contains("InterruptState"));

    group.cancel_all();
    group.cancel_all();
    assert_eq!(hits.load(Ordering::SeqCst), 1);
    assert!(reg.was_invoked());
    // Disarming after firing returns false cleanly.
    assert!(!reg.disarm());
    assert!(!reg.disarm());

    // 2. Register AFTER already cancelled -> fires immediately strictly once.
    let h2 = Arc::clone(&hits);
    let reg_after = group.on_interrupt(move || {
        h2.fetch_add(1, Ordering::SeqCst);
    });
    assert!(reg_after.was_invoked());
    assert_eq!(hits.load(Ordering::SeqCst), 2);
    group.cancel_all();
    assert_eq!(hits.load(Ordering::SeqCst), 2);

    // 3. Disarm before cancel -> never fires.
    let g2 = CancelGroup::new(2);
    let disarmed_hits = Arc::new(AtomicUsize::new(0));
    let dh = Arc::clone(&disarmed_hits);
    let mut reg2 = g2.on_interrupt(move || {
        dh.fetch_add(1, Ordering::SeqCst);
    });
    assert!(reg2.disarm());
    assert!(!reg2.disarm());
    g2.cancel_all();
    assert_eq!(disarmed_hits.load(Ordering::SeqCst), 0);
    assert!(!reg2.was_invoked());

    // 4. Child cascade triggers lane `on_interrupt` hooks strictly once; OOB lane returns None.
    let g3 = CancelGroup::new(2);
    let lane_hits = Arc::new(AtomicUsize::new(0));
    let lh0 = Arc::clone(&lane_hits);
    let lh1 = Arc::clone(&lane_hits);
    assert!(
        g3.on_lane_interrupt(0, move || {
            lh0.fetch_add(1, Ordering::SeqCst);
        })
        .is_some()
    );
    assert!(
        g3.on_lane_interrupt(1, move || {
            lh1.fetch_add(1, Ordering::SeqCst);
        })
        .is_some()
    );
    assert!(g3.on_lane_interrupt(99, || {}).is_none());
    g3.cancel_all();
    g3.cancel_all();
    assert_eq!(lane_hits.load(Ordering::SeqCst), 2);

    // 5. `on_interrupt_scope`: normal Ok disarms cleanup; Err without cancel disarms;
    //    cancel during body fires cleanup strictly once and preserves Err/Ok propagation.
    let scope_hits = Arc::new(AtomicUsize::new(0));
    let g_ok = CancelGroup::new(1);
    let sh = Arc::clone(&scope_hits);
    let res_ok: Result<u64, &str> = on_interrupt_scope(
        &g_ok,
        |_| Ok(42),
        move || {
            sh.fetch_add(1, Ordering::SeqCst);
        },
    );
    assert_eq!(res_ok, Ok(42));
    assert_eq!(scope_hits.load(Ordering::SeqCst), 0);

    let g_err = CancelGroup::new(1);
    let sh2 = Arc::clone(&scope_hits);
    let res_err: Result<u64, &str> = on_interrupt_scope(
        &g_err,
        |g| {
            g.cancel_all();
            Err("preserved_err")
        },
        move || {
            sh2.fetch_add(1, Ordering::SeqCst);
        },
    );
    assert_eq!(res_err, Err("preserved_err"));
    assert_eq!(scope_hits.load(Ordering::SeqCst), 1);

    // 6. Concurrent register vs cancel across threads executes strictly once.
    for _ in 0..32 {
        let tok = CancelToken::new();
        let count = Arc::new(AtomicUsize::new(0));
        let bar = Arc::new(Barrier::new(2));
        let t_cancel = tok.clone();
        let b_cancel = Arc::clone(&bar);
        let jh = thread::spawn(move || {
            b_cancel.wait();
            t_cancel.cancel();
        });
        bar.wait();
        let c_hook = Arc::clone(&count);
        let _r = tok.on_interrupt(move || {
            c_hook.fetch_add(1, Ordering::SeqCst);
        });
        jh.join().map_err(|_| "cancel thread panicked")?;
        assert_eq!(count.load(Ordering::SeqCst), 1);
    }
    // 7. CancelGroup/CancelToken compaction (>64 children + shrink_to), tracked_children_len,
    //    cascading promote_to_mandatory on child tree, and OOB lane guards.
    let parent = CancelToken::with_priority(zed_rt::TaskPriority::Speculative);
    let grandchild = parent.child_with_priority(zed_rt::TaskPriority::Speculative);
    {
        let mut burst = Vec::new();
        for _ in 0..400 {
            burst.push(parent.child());
        }
        assert!(parent.tracked_children_len() >= 64);
    }
    for _ in 0..700 {
        let _ephemeral = parent.child();
    }
    assert!(parent.tracked_children_len() < 400);
    assert!(parent.promote_to_mandatory());
    assert_eq!(grandchild.priority(), zed_rt::TaskPriority::Mandatory);
    let g_oob = CancelGroup::new(1);
    assert!(!g_oob.cancel_lane(9));
    assert!(!g_oob.cancel_all_except(9));
    assert!(!g_oob.promote_to_mandatory(9));
    assert!(!g_oob.claim_winner(9));
    Ok(())
}

#[test]
fn delay_virtual_and_monotonic_wake_immediately_on_cancel() -> TestRes {
    // 1. Virtual delay: normal, zero-duration, pre-cancelled, and cancelled token.
    let mut clock = TestClockRt::with_start_ms(100);
    let group = CancelGroup::new(2);
    let zero = group.delay_virtual(&mut clock, 0)?;
    assert_eq!(
        zero,
        DelayOutcome::Completed {
            elapsed_ms: 0,
            completed_at_ms: 100
        }
    );
    assert!(zero.is_completed() && !zero.is_cancelled());
    assert_eq!(zero.atom_tag(), "#ok");

    let normal = group.root_token().delay_virtual(&mut clock, 25)?;
    assert_eq!(
        normal,
        DelayOutcome::Completed {
            elapsed_ms: 25,
            completed_at_ms: 125
        }
    );
    assert_eq!(clock.now_ms(), 125);

    group.cancel_all();
    let cancelled = delay_virtual(group.root_token(), &mut clock, 50);
    assert_eq!(cancelled, Err(EopCancelError::Cancelled));
    assert!(
        cancelled
            .unwrap_err()
            .to_string()
            .contains(EOP_ATOM_CANCELLED)
    );
    assert_eq!(clock.now_ms(), 125);

    // 2. Monotonic delay: zero, pre-cancelled, short completion, and immediate cross-thread wakeup.
    let tok_ok = CancelToken::new();
    assert!(tok_ok.delay_monotonic(Duration::ZERO).is_completed());
    let done = delay_monotonic(&tok_ok, Duration::from_millis(2));
    assert!(done.is_completed());

    let tok_pre = CancelToken::new();
    tok_pre.cancel();
    let pre = tok_pre.delay_monotonic(Duration::from_secs(10));
    assert!(pre.is_cancelled() && !pre.is_completed());
    assert_eq!(pre.atom_tag(), EOP_ATOM_CANCELLED);

    let g_wake = Arc::new(CancelGroup::new(1));
    let g_canceller = Arc::clone(&g_wake);
    let jh = thread::spawn(move || {
        thread::sleep(Duration::from_millis(8));
        g_canceller.cancel_all();
    });
    let woken = g_wake.delay_monotonic(Duration::from_secs(5));
    jh.join().map_err(|_| "wake thread panicked")?;
    assert!(woken.is_cancelled());
    assert_eq!(woken.atom_tag(), EOP_ATOM_CANCELLED);
    assert!(
        match woken {
            DelayOutcome::Cancelled { elapsed_ms } => elapsed_ms < 1_000,
            DelayOutcome::Completed { .. } => false,
        },
        "monotonic delay must wake immediately on cancel, got {woken:?}"
    );
    Ok(())
}

#[test]
fn race_serial_virtual_parallel_tiebreak_errors_and_zero_leaks() -> TestRes {
    // 1. Empty & pre-cancelled races fail closed.
    let g_empty = CancelGroup::new(0);
    assert_eq!(
        race_serial::<u64, &str, _>(&g_empty, |_, _| RaceBranchResult::ok(1)),
        RaceOutcome::Empty
    );
    let g_pre = CancelGroup::new(2);
    g_pre.cancel_all();
    assert_eq!(
        race_serial::<u64, &str, _>(&g_pre, |_, _| RaceBranchResult::ok(1)),
        RaceOutcome::Cancelled
    );

    // 2. Deterministic tie-breaking by lowest (completed_at_ms, branch_idx) + loser cancellation.
    let g_tie = CancelGroup::new(4);
    let loser_cleaned = Arc::new(AtomicUsize::new(0));
    for lane in 0..4 {
        let c = Arc::clone(&loser_cleaned);
        let _ = g_tie.on_lane_interrupt(lane, move || {
            c.fetch_add(1, Ordering::SeqCst);
        });
    }
    let mut discarded = Vec::new();
    let out = race_serial_with_cleanup(
        &g_tie,
        |idx, _| match idx {
            0 => RaceBranchResult::ok_at("b0_slow", 50),
            1 => RaceBranchResult::ok_at("b1_tie_winner", 20),
            2 => RaceBranchResult::ok_at("b2_tie_loser", 20),
            _ => RaceBranchResult::err("b3_err"),
        },
        |v| discarded.push(v),
    );
    assert_eq!(
        out,
        RaceOutcome::Won {
            branch: 1,
            value: "b1_tie_winner",
            completed_at_ms: 20,
        }
    );
    assert_eq!(discarded, vec!["b0_slow", "b2_tie_loser"]);
    assert_eq!(loser_cleaned.load(Ordering::SeqCst), 3);
    assert!(!g_tie.is_lane_cancelled(1));
    assert!(g_tie.is_lane_cancelled(0) && g_tie.is_lane_cancelled(2) && g_tie.is_lane_cancelled(3));

    // 3. `race_virtual` advances TestClockRt to winning timestamp.
    let mut clock = TestClockRt::with_start_ms(10);
    let g_virt = CancelGroup::new(3);
    let vout = race_virtual::<u64, &str, _>(&g_virt, &mut clock, |idx, _, base| match idx {
        0 => RaceBranchResult::ok_at(100, base + 40),
        1 => RaceBranchResult::ok_at(200, base + 15),
        _ => RaceBranchResult::cancelled(),
    });
    assert_eq!(
        vout,
        RaceOutcome::Won {
            branch: 1,
            value: 200,
            completed_at_ms: 25
        }
    );
    assert_eq!(clock.now_ms(), 25);
    let g_virt_empty = CancelGroup::new(0);
    assert_eq!(
        race_virtual::<u64, &str, _>(&g_virt_empty, &mut clock, |_, _, _| {
            RaceBranchResult::cancelled()
        }),
        RaceOutcome::Empty
    );

    // 4. AllFailed preserves errors in ascending branch order; zero-ts immediate winner cancels tail.
    let g_fail = CancelGroup::new(3);
    assert_eq!(
        race_serial::<u64, usize, _>(&g_fail, |idx, _| RaceBranchResult::err(idx + 10)),
        RaceOutcome::AllFailed(vec![10, 11, 12])
    );
    let g_all_cancel = CancelGroup::new(2);
    assert_eq!(
        race_serial::<u64, usize, _>(&g_all_cancel, |_, _| RaceBranchResult::cancelled()),
        RaceOutcome::Cancelled
    );
    let g_zero = CancelGroup::new(3);
    let mut ran_after = 0usize;
    let zout = race_serial::<u64, &str, _>(&g_zero, |idx, _| {
        if idx > 0 {
            ran_after += 1;
        }
        RaceBranchResult::ok(idx as u64)
    });
    assert_eq!(
        zout,
        RaceOutcome::Won {
            branch: 0,
            value: 0,
            completed_at_ms: 0
        }
    );
    assert_eq!(ran_after, 0);

    // External root cancellation mid-race (3 lanes so loop hits break) discards best & returns Cancelled.
    let g_mid = CancelGroup::new(3);
    let mut mid_discarded = 0usize;
    let mid_out = race_serial_with_cleanup::<u64, &str, _, _>(
        &g_mid,
        |idx, _| {
            if idx == 0 {
                RaceBranchResult::ok_at(7u64, 10)
            } else {
                g_mid.cancel_all();
                RaceBranchResult::cancelled()
            }
        },
        |_| mid_discarded += 1,
    );
    assert_eq!(mid_out, RaceOutcome::Cancelled);
    assert_eq!(mid_discarded, 1);

    // 5. Parallel race over HeartbeatScheduler: immediate wall-clock (ts=0) + virtual ts + ManagedResource 0-leak.
    let sched = HeartbeatScheduler::new(HeartbeatConfig::deterministic(4, 1))?;
    let g_p_imm = CancelGroup::new(3);
    let imm_out = race_parallel::<u64, &str, _>(&sched, &g_p_imm, |idx, tok, _| {
        if idx == 0 {
            RaceBranchResult::ok(0)
        } else if tok.is_cancelled() {
            RaceBranchResult::cancelled()
        } else {
            RaceBranchResult::err("slow")
        }
    });
    assert!(matches!(
        imm_out,
        RaceOutcome::Won {
            completed_at_ms: 0,
            ..
        }
    ));
    assert_eq!(
        race_parallel::<u64, &str, _>(&sched, &CancelGroup::new(0), |_, _, _| {
            RaceBranchResult::ok(0)
        }),
        RaceOutcome::Empty
    );
    let g_p_pre = CancelGroup::new(2);
    g_p_pre.cancel_all();
    assert_eq!(
        race_parallel::<u64, &str, _>(&sched, &g_p_pre, |_, _, _| RaceBranchResult::ok(0)),
        RaceOutcome::Cancelled
    );
    let g_p_fail = CancelGroup::new(2);
    assert_eq!(
        race_parallel::<u64, &str, _>(&sched, &g_p_fail, |_, _, _| RaceBranchResult::err("pe")),
        RaceOutcome::AllFailed(vec!["pe", "pe"])
    );
    let tracker = ResourceTracker::new();
    let g_par = CancelGroup::new(4);
    let par_out = race_parallel(&sched, &g_par, |idx, tok, _| {
        let res = ManagedResource::<DummyHandle>::acquire_with_deps::<_, _, DummySpec>(
            idx,
            Vec::new(),
            Some(tracker.clone()),
        )
        .ok();
        if tok.is_cancelled() {
            drop(res);
            return RaceBranchResult::cancelled();
        }
        match idx {
            2 => RaceBranchResult::ok_at((idx, res), 5),
            0 => RaceBranchResult::ok_at((idx, res), 25),
            1 => RaceBranchResult::err("e1"),
            _ => RaceBranchResult::ok_at((idx, res), 5),
        }
    });
    match par_out {
        RaceOutcome::Won {
            branch,
            value: (id, handle),
            completed_at_ms,
        } => {
            assert_eq!(branch, 2);
            assert_eq!(id, 2);
            assert_eq!(completed_at_ms, 5);
            drop(handle);
        }
        other => return Err(format!("expected branch 2 win, got {other:?}").into()),
    }
    assert_eq!(tracker.open_resources(), 0);
    sched.shutdown();

    // 6. `race_owned_words` on RtHeap proves live_objects() == 0 across all outcomes!
    let mut heap = RtHeap::new();
    assert!(matches!(
        race_owned_words::<&str, _>(&mut heap, &CancelGroup::new(0), |_, _, _| {
            RaceBranchResult::cancelled()
        }),
        RaceOutcome::Empty
    ));
    let g_ow_pre = CancelGroup::new(1);
    g_ow_pre.cancel_all();
    assert!(matches!(
        race_owned_words::<&str, _>(&mut heap, &g_ow_pre, |_, _, _| {
            RaceBranchResult::cancelled()
        }),
        RaceOutcome::Cancelled
    ));
    let g_ow = CancelGroup::new(4);
    let ow = race_owned_words::<&str, _>(&mut heap, &g_ow, |h, idx, _| match idx {
        0 => RaceBranchResult::ok_at(
            h.alloc_rope_str_owned("slow_0_heap_payload")
                .expect("alloc"),
            30,
        ),
        1 => RaceBranchResult::ok_at(
            h.alloc_rope_str_owned("win_1_heap_payload_")
                .expect("alloc"),
            10,
        ),
        2 => RaceBranchResult::ok_at(
            h.alloc_rope_str_owned("tie_2_heap_payload_")
                .expect("alloc"),
            10,
        ),
        _ => RaceBranchResult::err("e3"),
    });
    match ow {
        RaceOutcome::Won {
            branch,
            value,
            completed_at_ms,
        } => {
            assert_eq!(branch, 1);
            assert_eq!(completed_at_ms, 10);
            assert_eq!(heap.live_objects(), 1);
            heap.release(value)?;
        }
        other => return Err(format!("expected win_1, got {other:?}").into()),
    }
    assert_eq!(heap.live_objects(), 0);

    // Zero-ts immediate winner & mid-race cancel on `race_owned_words` also leak 0 objects.
    let g_ow_fast = CancelGroup::new(2);
    if let RaceOutcome::Won { value, .. } =
        race_owned_words::<&str, _>(&mut heap, &g_ow_fast, |h, idx, _| {
            RaceBranchResult::ok(
                h.alloc_rope_str_owned(&format!("fast_{idx}"))
                    .expect("alloc"),
            )
        })
    {
        heap.release(value)?;
    }
    assert_eq!(heap.live_objects(), 0);

    let g_ow_cancel = CancelGroup::new(3);
    let ow_c = race_owned_words::<&str, _>(&mut heap, &g_ow_cancel, |h, idx, _| {
        if idx == 0 {
            RaceBranchResult::ok_at(h.alloc_rope_str_owned("drop_me").expect("alloc"), 15)
        } else {
            g_ow_cancel.cancel_all();
            RaceBranchResult::cancelled()
        }
    });
    assert!(matches!(ow_c, RaceOutcome::Cancelled));
    assert_eq!(heap.live_objects(), 0);
    Ok(())
}

#[test]
fn pure_ref_and_sync_ref_effect_gating_and_multithread_contention() -> TestRes {
    // 1. ScalarCasWord round-trips for all supported scalar types including NaN canonicalization.
    assert_eq!(i64::from_cas_bits((-99i64).to_cas_bits()), -99i64);
    assert_eq!(u32::from_cas_bits(42u32.to_cas_bits()), 42u32);
    assert_eq!(i32::from_cas_bits((-7i32).to_cas_bits()), -7i32);
    assert!(bool::from_cas_bits(true.to_cas_bits()));
    assert!(!bool::from_cas_bits(false.to_cas_bits()));
    assert_eq!(f64::from_cas_bits(3.5f64.to_cas_bits()), 3.5f64);
    assert!(f64::from_cas_bits(f64::NAN.to_cas_bits()).is_nan());

    // 2. Effectful contracts fail closed in CAS (`EffectfulUpdaterForbiddenInCas`).
    let pref = PureRef::new(10u64);
    for bad in [
        UpdaterEffectContract::READS_EXTERNAL,
        UpdaterEffectContract::WRITES_EXTERNAL,
        UpdaterEffectContract::READ_WRITE_EXTERNAL,
        UpdaterEffectContract::new(true, false),
    ] {
        assert!(!bad.is_pure());
        assert_eq!(
            pref.update_pure(bad, |v| v + 1),
            Err(EopRefError::EffectfulUpdaterForbiddenInCas {
                reads_external: bad.reads_external,
                writes_external: bad.writes_external,
            })
        );
        assert_eq!(
            pref.set_pure(bad, 99),
            Err(EopRefError::EffectfulUpdaterForbiddenInCas {
                reads_external: bad.reads_external,
                writes_external: bad.writes_external,
            })
        );
    }
    assert_eq!(pref.get_snapshot()?, 10);
    assert_eq!(pref.set_pure(UpdaterEffectContract::PURE, 20)?, 10);
    let m_out = pref.modify_pure(UpdaterEffectContract::PURE, |v| (v + 5, v * 2))?;
    assert_eq!((m_out.previous, m_out.current, m_out.output), (20, 25, 40));

    // Capability denial fails closed on both PureRef and SyncRefHandle.
    let denied_cap = RefCapabilityGrant::denied("state_cap");
    assert!(!denied_cap.is_granted());
    assert_eq!(denied_cap.scope(), "state_cap");
    let denied_pure = PureRef::with_capability(0u64, denied_cap);
    assert_eq!(
        denied_pure.get_snapshot(),
        Err(EopRefError::CapabilityDenied { scope: "state_cap" })
    );
    let denied_sync = SyncRefHandle::with_capability(0u64, denied_cap);
    assert!(matches!(
        denied_sync.get_snapshot(),
        Err(EopRefError::CapabilityDenied { scope: "state_cap" })
    ));
    assert!(matches!(
        denied_sync.modify_pure(UpdaterEffectContract::PURE, |v| (v + 1, *v)),
        Err(EopRefError::CapabilityDenied { scope: "state_cap" })
    ));
    assert_eq!(
        denied_sync.update_effect(|v| v + 1),
        Err(EopRefError::CapabilityDenied { scope: "state_cap" })
    );
    assert!(matches!(
        denied_sync.try_modify_effect::<u64, &str, _>(|v| Ok((v + 1, *v))),
        Err(EopEffectUpdateError::Ref(EopRefError::CapabilityDenied {
            scope: "state_cap"
        }))
    ));

    // 3. 4-thread contention on PureRef lock-free CAS: exact sum + retry telemetry.
    let counter = PureRef::new(0u64);
    let barrier = Arc::new(Barrier::new(4));
    let mut handles = Vec::new();
    for _ in 0..4 {
        let c = counter.clone();
        let b = Arc::clone(&barrier);
        handles.push(thread::spawn(move || -> Result<(), EopRefError> {
            b.wait();
            for _ in 0..2_000 {
                let _ = c.update_pure(UpdaterEffectContract::PURE, |x| x + 1)?;
            }
            Ok(())
        }));
    }
    for h in handles {
        h.join().map_err(|_| "pure cas thread panicked")??;
    }
    assert_eq!(counter.get_snapshot()?, 8_000);
    let ptel = counter.telemetry();
    assert_eq!(ptel.cas_commits, 8_000);
    assert_eq!(ptel.effect_commits, 0);

    // 4. SyncRefHandle: effectful CAS rejected; try_update_effect rollback; 4-thread
    //    contention mixing update_pure + update_effect proves ZERO effect re-execution!
    let sref = SyncRefHandle::new(0u64);
    assert_eq!(
        sref.update_pure(UpdaterEffectContract::WRITES_EXTERNAL, |v| v + 1),
        Err(EopRefError::EffectfulUpdaterForbiddenInCas {
            reads_external: false,
            writes_external: true,
        })
    );
    let err_res: Result<_, EopEffectUpdateError<&str>> = sref.try_update_effect(|_| Err("boom"));
    assert!(matches!(
        err_res,
        Err(EopEffectUpdateError::UpdaterFailed("boom"))
    ));
    assert_eq!(*sref.get_snapshot()?, 0);
    let ok_try = sref
        .try_update_effect::<&str, _>(|v| Ok(v + 3))
        .map_err(|e| format!("{e:?}"))?;
    assert_eq!((*ok_try.previous, *ok_try.current), (0, 3));

    let effect_exec_count = Arc::new(AtomicUsize::new(0));
    let b2 = Arc::new(Barrier::new(4));
    let mut s_handles = Vec::new();
    for tid in 0..4 {
        let r = sref.clone();
        let b = Arc::clone(&b2);
        let eff_cnt = Arc::clone(&effect_exec_count);
        s_handles.push(thread::spawn(move || -> Result<(), EopRefError> {
            b.wait();
            for i in 0..400 {
                if tid % 2 == 0 {
                    let out = r.modify_effect(|v| {
                        eff_cnt.fetch_add(1, Ordering::SeqCst);
                        (v + 1, *v)
                    })?;
                    assert_eq!(*out.current, out.output + 1);
                } else if i % 4 == 0 {
                    let _ = r.get_snapshot()?;
                    let _ = r.update_effect(|v| {
                        eff_cnt.fetch_add(1, Ordering::SeqCst);
                        v + 1
                    })?;
                } else {
                    let _ = r.update_pure(UpdaterEffectContract::PURE, |v| v + 1)?;
                }
            }
            Ok(())
        }));
    }
    for h in s_handles {
        h.join().map_err(|_| "sync ref thread panicked")??;
    }
    // 2 * 400 + 2 * 100 = 1000 effect updates, 2 * 300 = 600 pure updates, initial 3 => 1603.
    assert_eq!(*sref.get_snapshot()?, 1_603);
    assert_eq!(effect_exec_count.load(Ordering::SeqCst), 1_000);
    let stel = sref.telemetry();
    assert_eq!(stel.cas_commits, 600);
    assert_eq!(stel.effect_commits, 1_001); // +1 from ok_try
    assert_eq!(stel.effect_invocations, 1_002); // +1 ok_try +1 rolled-back err_res
    assert_eq!(sref.version(), 1_601);
    Ok(())
}

#[test]
fn test_clock_rt_and_test_aspect_runner_determinism_and_hang_detection() -> TestRes {
    assert_eq!(DEFAULT_HANG_POLL_THRESHOLD, 1_000);

    // 1. Deterministic `(fire_at_ms, timer_id)` heap ordering, cancellation, and pruning.
    let mut clock = TestClockRt::default().with_hang_threshold(0); // clamped to 1
    assert_eq!(clock.now_ms(), 0);
    assert_eq!(clock.pending_count(), 0);
    assert!(clock.next_pending_fire_ms().is_none());
    assert!(clock.adjust_to_next().is_none());
    clock.check_hang()?; // no pending timers -> Ok

    let tok_cancel = CancelToken::new();
    let tok_pre = CancelToken::new();
    tok_pre.cancel();

    let t_pre = clock.schedule_after(5, Some(tok_pre));
    assert_eq!(clock.poll_timer(t_pre)?, TimerPoll::Cancelled);
    assert!(!clock.cancel_timer(t_pre));
    assert!(!clock.cancel_timer(TimerId(0)));
    assert_eq!(
        clock.poll_timer(TimerId(0)),
        Err(TestClockError::UnknownTimer(TimerId(0)))
    );
    assert_eq!(
        clock.poll_timer(TimerId(999)),
        Err(TestClockError::UnknownTimer(TimerId(999)))
    );

    let t_late = clock.schedule_after(30, None);
    let t_tie_a = clock.schedule_after(10, None);
    let t_cancelled_tok = clock.schedule_after(5, Some(tok_cancel.clone()));
    let t_cancelled_manual = clock.schedule_after(8, None);
    let t_tie_b = clock.schedule_after(10, None);

    assert!(clock.cancel_timer(t_cancelled_manual));
    tok_cancel.cancel();
    assert_eq!(clock.poll_timer(t_cancelled_tok)?, TimerPoll::Cancelled);
    assert_eq!(clock.next_pending_fire_ms(), Some(10));

    let fired = clock.adjust_ms(10);
    assert_eq!(fired.len(), 2);
    assert_eq!((fired[0].id, fired[0].fire_at_ms), (t_tie_a, 10));
    assert_eq!((fired[1].id, fired[1].fire_at_ms), (t_tie_b, 10));
    assert_eq!(
        clock.poll_timer(t_tie_a)?,
        TimerPoll::Fired { fired_at_ms: 10 }
    );
    assert_eq!(clock.pending_count(), 1);

    // Hang detection triggers `#clockHang` on idle poll when threshold == 1.
    let hang = clock.check_hang();
    assert_eq!(
        hang,
        Err(TestClockError::ClockHang {
            now_ms: 10,
            next_fire_at_ms: 30,
            polls: 1,
        })
    );
    assert!(hang.unwrap_err().to_string().contains(EOP_ATOM_CLOCK_HANG));

    // Higher threshold returns Pending then ClockHang; zero-delay timer fires on poll;
    // adjust_ms and adjust_to_next skip cancelled heap entries cleanly.
    let mut clock2 = TestClockRt::new().with_hang_threshold(2);
    let t_zero = clock2.schedule_after(0, None);
    assert_eq!(
        clock2.poll_timer(t_zero)?,
        TimerPoll::Fired { fired_at_ms: 0 }
    );
    let t_drop_in_adjust = clock2.schedule_after(5, None);
    assert!(clock2.cancel_timer(t_drop_in_adjust));
    assert!(clock2.adjust_ms(5).is_empty());
    let t_drop_in_next = clock2.schedule_after(1, None);
    let t_live_after = clock2.schedule_after(3, None);
    assert!(clock2.cancel_timer(t_drop_in_next));
    let jumped = clock2.adjust_to_next().ok_or("expected t_live_after")?;
    assert_eq!((jumped.id, jumped.fire_at_ms), (t_live_after, 8));
    let t_due_now = clock2.schedule_after(0, None);
    let jumped_now = clock2.adjust_to_next().ok_or("expected t_due_now")?;
    assert_eq!((jumped_now.id, jumped_now.fire_at_ms), (t_due_now, 8));
    let t_wait = clock2.schedule_after(20, None);
    assert_eq!(
        clock2.poll_timer(t_wait)?,
        TimerPoll::Pending { remaining_ms: 20 }
    );
    assert!(matches!(
        clock2.poll_timer(t_wait),
        Err(TestClockError::ClockHang { .. })
    ));

    // `adjust_to_next` advances directly to `t_late` (30ms).
    let next = clock.adjust_to_next().ok_or("expected t_late")?;
    assert_eq!((next.id, next.fire_at_ms, clock.now_ms()), (t_late, 30, 30));

    // 2. Composable `TestAspectRunner` (timeout min + repeat multiply + seeded PRNG determinism).
    let runner = TestAspectRunner::default()
        .with_timeout(100)
        .with_timeout(50)
        .with_timeout(80)
        .with_repeat(2)
        .with_repeat(2)
        .with_seed(0xDEAD_BEEF)
        .with_hang_threshold(4);

    let run_seq = |r: &TestAspectRunner| -> Result<Vec<(usize, u64, u64)>, TestAspectError<&str>> {
        let mut trace = Vec::new();
        let rep = r.run(|ctx| {
            let tok = ctx.cancel_token().clone();
            let tid = ctx.clock_mut().schedule_after(10, Some(tok));
            let fired = ctx.adjust_ms(10);
            assert_eq!(fired.len(), 1);
            assert_eq!(fired[0].id, tid);
            assert_eq!(ctx.clock().now_ms(), 10);
            trace.push((ctx.attempt(), ctx.seed(), ctx.next_u64()));
            Ok(ctx.now_ms())
        })?;
        assert_eq!(
            (rep.attempts, rep.final_value, rep.total_virtual_ms),
            (4, 10, 40)
        );
        assert_eq!(rep.seeds_used.len(), 4);
        Ok(trace)
    };
    assert_eq!(
        run_seq(&runner).map_err(|e| format!("{e:?}"))?,
        run_seq(&runner).map_err(|e| format!("{e:?}"))?
    );

    // Timeout aspect fails closed with `#timeout` and cancels attempt token.
    let timed_out: Result<_, TestAspectError<&str>> = TestAspectRunner::new()
        .with_aspect(TestAspect::Timeout { limit_ms: 25 })
        .run(|ctx| {
            let _ = ctx.adjust_ms(30);
            assert!(ctx.cancel_token().is_cancelled());
            Ok(0u64)
        });
    assert!(matches!(
        timed_out,
        Err(TestAspectError::Timeout {
            attempt: 0,
            elapsed_ms: 30,
            limit_ms: 25
        })
    ));

    // Zero repeat fails closed with InvalidConfig; body error surfaces cleanly.
    let zero_rep: Result<_, TestAspectError<&str>> = TestAspectRunner::new()
        .with_aspect(TestAspect::Repeat { count: 0 })
        .with_repeat(3)
        .run(|_| Ok(0u64));
    assert!(matches!(
        zero_rep,
        Err(TestAspectError::InvalidConfig { .. })
    ));

    let body_fail = TestAspectRunner::new()
        .with_seed(7)
        .run::<u64, &str, _>(|_| Err("fail"));
    assert!(matches!(
        body_fail,
        Err(TestAspectError::BodyFailed {
            attempt: 0,
            error: "fail",
            ..
        })
    ));
    Ok(())
}
