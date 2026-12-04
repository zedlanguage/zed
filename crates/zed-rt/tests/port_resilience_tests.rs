//! Unit & integration tests for `R5-01a/resilience`: resilience combinators
//! (`port_policy`) and declarative transactional stores with linear
//! `mustConsume` / `onAbort` `StoreTxn` (`store`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_rt::{
    BackoffSchedule, BoundedPortQueue, BreakerState, CANON_NAN_BITS, CircuitBreaker, ClockReading,
    CoalesceJoin, CommitStrength, ConcurrencyBound, ConcurrencyOutcome, Deadline, HedgeLegResult,
    HedgePolicy, HedgeWinner, InFlightCoalescer, IoReason, ManualClock, OverflowPolicy,
    PeerAssignMode, PeerRouter, PolicyClock, PolicyError, PortAck, PortKind, QueuePushOutcome,
    RateLimiter, ResourceConsumeContract, ResourceFinalizerRegistry, ResourceId, RetryOutcome,
    RetryPolicy, Store, StoreAccessMode, StoreColType, StoreColumn, StoreError, StoreKind,
    StoreRow, StoreSchema, StoreTxn, StoreValue, TimeoutPolicy, TxnLifecycleState, Word,
    builtin_atom, verify_catalog_handshake,
};

type TestRes = Result<(), Box<dyn Error>>;

fn leg(duration_ns: u64, outcome: Result<i32, PolicyError>) -> HedgeLegResult<i32> {
    HedgeLegResult {
        duration_ns,
        outcome,
    }
}

struct RetryEnv {
    policy: RetryPolicy,
    clk: ManualClock,
}

impl RetryEnv {
    fn run(
        &mut self,
        commit: CommitStrength,
        dl: Option<Deadline>,
        op: &mut dyn FnMut(u32, &mut ManualClock) -> Result<i32, PolicyError>,
    ) -> Result<RetryOutcome<i32>, PolicyError> {
        self.policy
            .execute(commit, &mut self.clk, dl, |a, c| op(a, c))
    }
}

struct HedgeEnv {
    hedge: HedgePolicy,
    clk: ManualClock,
}

impl HedgeEnv {
    fn race(
        &mut self,
        commit: CommitStrength,
        dl: Option<Deadline>,
        p: HedgeLegResult<i32>,
        s: HedgeLegResult<i32>,
    ) -> (Result<zed_rt::HedgeOutcome<i32>, PolicyError>, bool) {
        let mut sec_called = false;
        let res = self.hedge.execute_raced(
            commit,
            &mut self.clk,
            dl,
            || p,
            || {
                sec_called = true;
                s
            },
        );
        (res, sec_called)
    }
}

fn users_schema(commit: CommitStrength) -> Result<StoreSchema, StoreError> {
    use StoreColType as Ct;
    StoreSchema::new(
        "users",
        StoreKind::Postgres,
        commit,
        vec![
            col("id", Ct::Int64).primary_key(),
            col("email", utf8(Some(64))).unique(),
            col("nick", utf8(Some(32))).nullable().unique(),
            col("age", Ct::Int32).nullable(),
            col("active", Ct::Bool).with_default(),
            col("score", Ct::F64).nullable(),
            col("blob", Ct::Bytes { max_len: Some(16) }).nullable(),
            col("created_at", Ct::Timestamp).nullable(),
        ],
    )
}

fn user_row(id: i64, email: &str, age: Option<i64>) -> StoreRow {
    let mut row = StoreRow::new()
        .with_col("id", StoreValue::Int(id))
        .with_col("email", StoreValue::Utf8(email.to_owned()));
    row.set("age", age.map_or(StoreValue::Null, StoreValue::Int));
    row
}

fn col(name: &str, ty: StoreColType) -> StoreColumn {
    StoreColumn::new(name, ty)
}

fn utf8(max_len: Option<u32>) -> StoreColType {
    StoreColType::Utf8String { max_len }
}

fn pg_schema(cols: Vec<StoreColumn>) -> Result<StoreSchema, StoreError> {
    StoreSchema::new(
        "orders",
        StoreKind::Postgres,
        CommitStrength::Transactional,
        cols,
    )
}

fn assert_mismatch(
    pinned: &StoreSchema,
    live: &StoreSchema,
    mode: StoreAccessMode,
    used: Option<&[&str]>,
) {
    assert!(matches!(
        verify_catalog_handshake(pinned, live, mode, used),
        Err(StoreError::ContractMismatch { .. })
    ));
}

fn assert_invalid_cfg<T>(res: Result<T, PolicyError>) {
    assert!(matches!(res, Err(PolicyError::InvalidConfig { .. })));
}

fn assert_timeout<T>(res: Result<T, PolicyError>) {
    assert!(matches!(res, Err(PolicyError::Timeout { .. })));
}

fn assert_collision<T>(res: Result<T, StoreError>) {
    assert!(matches!(res, Err(StoreError::Collision { .. })));
}

#[test]
fn clock_timeout_and_policy_error_classification() -> TestRes {
    let mut reading = ClockReading {
        wall_ns: 1_000,
        monotonic_ns: 500,
    };
    assert_eq!(reading.now_monotonic_ns(), 500);
    reading.advance_ns(250);
    assert_eq!((reading.now_monotonic_ns(), reading.wall_ns), (750, 1_250));

    let mut clk = ManualClock::from_reading(reading);
    assert_eq!(clk.reading().monotonic_ns, 750);
    clk.set_monotonic_ns(400);
    assert_eq!(clk.now_monotonic_ns(), 750);
    clk.set_monotonic_ns(1_000);
    assert_eq!(clk.now_monotonic_ns(), 1_000);

    assert_invalid_cfg(TimeoutPolicy::new(0));
    let timeout = TimeoutPolicy::new(200)?;
    assert_eq!(timeout.duration_ns(), 200);
    let dl = timeout.start_deadline(1_000);
    assert_eq!(
        (
            dl.deadline_ns(),
            dl.remaining_ns(1_050),
            dl.remaining_ns(1_300)
        ),
        (1_200, 150, 0)
    );
    assert!(dl.check(1_199).is_ok());
    assert_timeout(dl.check(1_200));
    assert_eq!(
        timeout.execute(&mut clk, |c, _| {
            c.advance_ns(100);
            Ok(42u32)
        })?,
        42
    );
    assert_timeout(timeout.execute(&mut clk, |c, _| {
        c.advance_ns(200);
        Ok(99u32)
    }));

    assert!(PolicyError::from_ack(PortAck::Ok).is_ok());
    assert_timeout(PolicyError::from_ack(PortAck::Timeout));
    assert!(matches!(
        PolicyError::from_ack(PortAck::Full),
        Err(PolicyError::Full { .. })
    ));
    assert_eq!(
        PolicyError::from_ack(PortAck::IoError(IoReason::Busy)),
        Err(PolicyError::Io(IoReason::Busy))
    );
    let to_err = PolicyError::Timeout {
        deadline_ns: 1,
        observed_ns: 2,
    };
    assert!(to_err.is_retryable() && to_err.to_atom_word() == Word::atom(builtin_atom::TIMEOUT));
    for reason in IoReason::UNIT_VARIANTS {
        let err = PolicyError::Io(reason);
        assert_eq!(err.is_retryable(), reason.is_retryable());
        assert_eq!(err.to_atom_word(), reason.to_atom_word());
    }
    use {PolicyError as Pe, builtin_atom as ba};
    for (err, expected_atom) in [
        (
            Pe::Io(IoReason::Other(99)),
            IoReason::Other(99).to_atom_word(),
        ),
        (
            Pe::ContractMismatch { detail: "x".into() },
            Word::atom(ba::CONTRACT_MISMATCH),
        ),
        (
            Pe::BreakerOpen { retry_after_ns: 5 },
            Word::atom(ba::BREAKER_OPEN),
        ),
        (Pe::Full { capacity: 1 }, Word::atom(ba::FULL)),
        (Pe::RateLimited { retry_after_ns: 5 }, Word::atom(ba::FULL)),
        (
            Pe::InvalidConfig { detail: "x" },
            Word::atom(ba::INVALID_LIMIT),
        ),
        (Pe::NoPeers, Word::atom(ba::IO_UNREACHABLE)),
    ] {
        assert!(!err.is_retryable() && err.to_atom_word() == expected_atom);
    }
    Ok(())
}

#[test]
fn retry_backoff_idempotency_and_deadline_enforcement() -> TestRes {
    use {BackoffSchedule as Bs, CommitStrength as Cs, PolicyError as Pe};
    assert_eq!(Bs::Constant { delay_ns: 50 }.delay_for_attempt(3), 50);
    let lin = Bs::Linear {
        base_ns: 10,
        step_ns: 15,
        max_ns: 35,
    };
    assert_eq!(
        (
            lin.delay_for_attempt(0),
            lin.delay_for_attempt(1),
            lin.delay_for_attempt(2)
        ),
        (10, 25, 35)
    );
    let exp = Bs::Exponential {
        base_ns: 10,
        max_ns: 100,
    };
    assert_eq!(
        (
            exp.delay_for_attempt(0),
            exp.delay_for_attempt(2),
            exp.delay_for_attempt(99)
        ),
        (10, 40, 100)
    );
    let jit = Bs::DeterministicJitter {
        base_ns: 20,
        max_ns: 200,
        seed: 0x1234_5678,
    };
    let d0 = jit.delay_for_attempt(0);
    assert!(d0 == jit.delay_for_attempt(0) && (10..=20).contains(&d0));
    assert_eq!(
        Bs::DeterministicJitter {
            base_ns: 1,
            max_ns: 1,
            seed: 7
        }
        .delay_for_attempt(0),
        1
    );

    let policy = RetryPolicy::new(3, Bs::Constant { delay_ns: 50 });
    assert_eq!(
        (policy.max_retries(), policy.backoff()),
        (3, Bs::Constant { delay_ns: 50 })
    );

    let mut re = RetryEnv {
        policy,
        clk: ManualClock::new(0),
    };
    let (mut invoked, mut denied_calls, mut lost_calls) = (0u32, 0u32, 0u32);
    let raw_err = re.run(Cs::Raw, None, &mut |_, _| {
        invoked += 1;
        Ok(1)
    });
    assert!(matches!(raw_err, Err(Pe::ContractMismatch { .. })) && invoked == 0);

    let res = re.run(Cs::Idempotent, None, &mut |a, _| match a {
        0 => Err(Pe::Io(IoReason::Busy)),
        1 => Err(Pe::Io(IoReason::Refused)),
        _ => Ok(42),
    })?;
    assert_eq!(
        (
            res.value,
            res.attempts,
            res.total_backoff_ns,
            re.clk.now_monotonic_ns()
        ),
        (42, 3, 100, 100)
    );

    let denied = re.run(Cs::Transactional, None, &mut |_, _| {
        denied_calls += 1;
        Err(Pe::Io(IoReason::Denied))
    });
    assert_eq!((denied, denied_calls), (Err(Pe::Io(IoReason::Denied)), 1));

    let exhausted = re.run(Cs::Transactional, None, &mut |_, _| {
        lost_calls += 1;
        Err(Pe::Io(IoReason::Lost))
    });
    assert_eq!((exhausted, lost_calls), (Err(Pe::Io(IoReason::Lost)), 4));

    re.clk = ManualClock::new(1_000);
    let dl1040 = Some(Deadline::at_ns(1_040));
    assert_timeout(re.run(Cs::Idempotent, dl1040, &mut |_, _| {
        Err(Pe::Io(IoReason::Unreachable))
    }));
    assert_timeout(re.run(Cs::Idempotent, dl1040, &mut |_, c| {
        c.advance_ns(50);
        Ok(7)
    }));
    assert_timeout(
        re.run(Cs::Idempotent, Some(Deadline::at_ns(900)), &mut |_, _| {
            Ok(1)
        }),
    );
    Ok(())
}

#[test]
fn hedge_races_idempotency_and_deadlines() -> TestRes {
    assert!(matches!(
        HedgePolicy::new(0),
        Err(PolicyError::InvalidConfig { .. })
    ));
    let hedge = HedgePolicy::new(100)?;
    assert_eq!(hedge.hedge_after_ns(), 100);
    let mut he = HedgeEnv {
        hedge,
        clk: ManualClock::new(1_000),
    };
    let (idem, tx) = (CommitStrength::Idempotent, CommitStrength::Transactional);
    let dummy = || leg(1, Ok(0));

    let (raw_r, raw_s) = he.race(CommitStrength::Raw, None, leg(10, Ok(1)), leg(10, Ok(2)));
    assert!(matches!(raw_r, Err(PolicyError::ContractMismatch { .. })) && !raw_s);

    let (fast, fast_s) = he.race(idem, None, leg(40, Ok(1)), leg(1, Ok(2)));
    let fast = fast?;
    assert!(
        !fast_s
            && fast.winner == HedgeWinner::Primary
            && !fast.secondary_launched
            && !fast.cancelled_loser
            && fast.elapsed_ns == 40
    );

    let sec = he.race(tx, None, leg(300, Ok(1)), leg(30, Ok(2))).0?;
    assert!(
        sec.winner == HedgeWinner::Secondary
            && sec.secondary_launched
            && sec.cancelled_loser
            && sec.elapsed_ns == 130
    );

    let pri = he.race(idem, None, leg(150, Ok(1)), leg(50, Ok(2))).0?;
    assert!(pri.winner == HedgeWinner::Primary && pri.secondary_launched && pri.cancelled_loser);

    let nf = PolicyError::Io(IoReason::NotFound);
    let (nr_r, nr_s) = he.race(idem, None, leg(20, Err(nf.clone())), leg(10, Ok(1)));
    assert_eq!((nr_r, nr_s), (Err(nf), false));

    let t1 = he.clk.now_monotonic_ns();
    let dl1 = Some(Deadline::at_ns(t1 + 10));
    assert_timeout(
        he.race(
            idem,
            dl1,
            leg(25, Err(PolicyError::Io(IoReason::Denied))),
            dummy(),
        )
        .0,
    );

    let fb = he
        .race(
            idem,
            None,
            leg(20, Err(PolicyError::Io(IoReason::Busy))),
            leg(15, Ok(77)),
        )
        .0?;
    assert_eq!(
        (fb.value, fb.winner, fb.cancelled_loser, fb.elapsed_ns),
        (77, HedgeWinner::Secondary, false, 35)
    );

    let pok = he
        .race(
            idem,
            None,
            leg(120, Ok(88)),
            leg(50, Err(PolicyError::Io(IoReason::Lost))),
        )
        .0?;
    assert_eq!(
        (pok.value, pok.winner, pok.cancelled_loser),
        (88, HedgeWinner::Primary, true)
    );

    let (lim, rfs) = (
        PolicyError::Io(IoReason::Limit),
        PolicyError::Io(IoReason::Refused),
    );
    assert_eq!(
        he.race(
            idem,
            None,
            leg(200, Err(lim.clone())),
            leg(10, Err(rfs.clone()))
        )
        .0,
        Err(lim.clone())
    );
    assert_eq!(
        he.race(
            idem,
            None,
            leg(110, Err(lim.clone())),
            leg(80, Err(rfs.clone()))
        )
        .0,
        Err(rfs.clone())
    );

    for (off, p, s) in [
        (50, leg(80, Ok(1)), leg(10, Ok(2))),
        (50, leg(200, Ok(1)), leg(10, Ok(2))),
        (120, leg(200, Err(lim)), leg(80, Err(rfs))),
    ] {
        let now = he.clk.now_monotonic_ns();
        assert_timeout(he.race(idem, Some(Deadline::at_ns(now + off)), p, s).0);
        if off == 120 {
            assert_eq!(he.clk.now_monotonic_ns(), now + 120);
        }
    }
    let past = Some(Deadline::at_ns(he.clk.now_monotonic_ns()));
    assert_timeout(he.race(idem, past, leg(10, Ok(1)), dummy()).0);
    Ok(())
}

#[test]
fn circuit_breaker_state_transitions() -> TestRes {
    assert_invalid_cfg(CircuitBreaker::new(0, 100));
    assert_invalid_cfg(CircuitBreaker::new(2, 0));

    let mut cb = CircuitBreaker::new(2, 500)?;
    assert_eq!((cb.failure_threshold(), cb.open_duration_ns()), (2, 500));
    let closed = |n| BreakerState::Closed {
        consecutive_failures: n,
    };
    cb.allow_request(100)?;
    cb.record_failure(100);
    assert_eq!(cb.state(), closed(1));
    cb.record_success();
    assert_eq!(cb.state(), closed(0));

    cb.record_failure(200);
    cb.record_failure(250);
    assert_eq!(cb.state(), BreakerState::Open { opened_at_ns: 250 });
    assert_eq!(
        cb.allow_request(400),
        Err(PolicyError::BreakerOpen {
            retry_after_ns: 350
        })
    );

    cb.allow_request(750)?;
    assert_eq!(cb.state(), BreakerState::HalfOpen);
    assert_eq!(
        cb.allow_request(751),
        Err(PolicyError::BreakerOpen { retry_after_ns: 0 })
    );

    cb.record_failure(760);
    assert_eq!(cb.state(), BreakerState::Open { opened_at_ns: 760 });
    cb.allow_request(1_260)?;
    cb.record_success();
    assert_eq!(cb.state(), closed(0));
    Ok(())
}

#[test]
fn bounded_queue_rate_limiter_concurrency_coalescer_and_peers() -> TestRes {
    use {
        ConcurrencyOutcome as Co, OverflowPolicy as Op, PeerAssignMode as Pm, PolicyError as Pe,
        QueuePushOutcome as Qo,
    };
    assert_invalid_cfg(BoundedPortQueue::<u32>::new(0, Op::Full));
    assert!(matches!(
        BoundedPortQueue::<u32>::new_for_kind(4, PortKind::NonPausingSource, Op::Block),
        Err(Pe::ContractMismatch { .. })
    ));

    let mut q_old = BoundedPortQueue::new_for_kind(2, PortKind::NonPausingSource, Op::DropOldest)?;
    assert_eq!(
        (
            q_old.is_empty(),
            q_old.capacity(),
            q_old.policy(),
            q_old.peek()
        ),
        (true, 2, Op::DropOldest, None)
    );
    assert_eq!(
        (q_old.push(10), q_old.push(20)),
        (Qo::Enqueued, Qo::Enqueued)
    );
    assert!(q_old.is_full() && q_old.peek() == Some(&10));
    assert_eq!(q_old.push(30), Qo::DroppedOldest(10));
    assert_eq!(
        (q_old.dropped_count(), q_old.pop(), q_old.pop(), q_old.pop()),
        (1, Some(20), Some(30), None)
    );

    let mut q_new = BoundedPortQueue::new(1, Op::DropNewest)?;
    assert_eq!(
        (q_new.push(1), q_new.push(2), q_new.dropped_count()),
        (Qo::Enqueued, Qo::DroppedNewest(2), 1)
    );

    let mut q_blk = BoundedPortQueue::new(1, Op::Block)?;
    assert_eq!(
        (q_blk.push(1), q_blk.push(2), q_blk.blocked_waiters()),
        (Qo::Enqueued, Qo::Blocked(2), 1)
    );
    assert_eq!((q_blk.pop(), q_blk.blocked_waiters()), (Some(1), 0));

    let mut q_full = BoundedPortQueue::new_for_kind(1, PortKind::Call, Op::Full)?;
    assert_eq!(
        (q_full.push(1), q_full.push(2), q_full.len()),
        (Qo::Enqueued, Qo::Full(2), 1)
    );

    assert_invalid_cfg(RateLimiter::new(0, 1_000, 0));
    let mut rl = RateLimiter::new(3, 1_000, 100)?;
    assert_eq!(
        (rl.burst(), rl.period_ns(), rl.available_tokens(100)),
        (3, 1_000, 3)
    );
    for _ in 0..3 {
        rl.try_acquire(100)?;
    }
    assert_eq!(
        rl.try_acquire(100),
        Err(Pe::RateLimited {
            retry_after_ns: 334
        })
    );
    assert!(rl.try_acquire(433).is_err());
    rl.try_acquire(434)?;
    assert_eq!(rl.available_tokens(5_000), 3);

    assert_invalid_cfg(ConcurrencyBound::new(0, Op::Block));
    assert!(matches!(
        ConcurrencyBound::new(2, Op::DropOldest),
        Err(Pe::ContractMismatch { .. })
    ));
    let mut lim = ConcurrencyBound::new(2, Op::Block)?;
    assert_eq!(lim.limit(), 2);
    assert_eq!(
        (lim.try_acquire(), lim.try_acquire(), lim.in_flight()),
        (Co::Acquired, Co::Acquired, 2)
    );
    assert_eq!(lim.try_acquire(), Co::Blocked);
    lim.release();
    assert_eq!(lim.try_acquire(), Co::Acquired);
    let mut flim = ConcurrencyBound::new(1, Op::Full)?;
    assert_eq!(
        (flim.try_acquire(), flim.try_acquire()),
        (Co::Acquired, Co::Full)
    );

    let mut coal = InFlightCoalescer::new();
    assert_eq!(coal.join("u1"), CoalesceJoin::Leader { waiter_id: 1 });
    assert_eq!(coal.join("u1"), CoalesceJoin::Follower { waiter_id: 2 });
    assert_eq!(coal.join("u1"), CoalesceJoin::Follower { waiter_id: 3 });
    assert!(
        coal.active_requests() == 1
            && coal.cancel_waiter(&"u1", 2)
            && !coal.cancel_waiter(&"u1", 99)
            && !coal.cancel_waiter(&"missing", 1)
    );
    assert_eq!(coal.complete(&"u1"), Some(vec![1, 3]));
    assert_eq!(coal.join("u2"), CoalesceJoin::Leader { waiter_id: 4 });
    assert!(coal.cancel_waiter(&"u2", 4) && coal.active_requests() == 0);

    assert_eq!(
        PeerRouter::new(vec![], Pm::ConsistentHash),
        Err(Pe::NoPeers)
    );
    assert_invalid_cfg(PeerRouter::new(vec!["".into()], Pm::KeyedMod));
    assert_invalid_cfg(PeerRouter::new(vec!["a".into(), "a".into()], Pm::KeyedMod));
    let router = PeerRouter::new(
        vec!["n0".into(), "n1".into(), "n2".into(), "n3".into()],
        Pm::ConsistentHash,
    )?;
    assert_eq!(
        (router.mode(), router.peers().len()),
        (Pm::ConsistentHash, 4)
    );
    assert_eq!(
        router.select_by_bytes(b"order-123"),
        router.select_by_bytes(b"order-123")
    );
    let km = PeerRouter::new(vec!["a".into(), "b".into(), "c".into()], Pm::KeyedMod)?;
    assert_eq!(km.select_by_key(5), "c");
    Ok(())
}

#[test]
fn store_schema_bidirectional_handshake_and_drift_rejections() -> TestRes {
    use {StoreAccessMode as Am, StoreColType as Ct, StoreKind as Sk, StoreValue as Sv};
    let tx = CommitStrength::Transactional;
    let id32 = col("id", Ct::Int32).primary_key();
    let sku40 = col("sku", utf8(Some(40)));
    for bad in [
        StoreSchema::new("", Sk::Kv, tx, vec![]),
        StoreSchema::new("t", Sk::Kv, tx, vec![col("", Ct::Int).primary_key()]),
        StoreSchema::new(
            "t",
            Sk::Kv,
            tx,
            vec![col("id", Ct::Int).primary_key().nullable()],
        ),
        StoreSchema::new("t", Sk::Kv, tx, vec![id32.clone(), col("id", Ct::Int)]),
        StoreSchema::new("t", Sk::Kv, tx, vec![col("v", Ct::Int)]),
    ] {
        assert!(matches!(bad, Err(StoreError::InvalidSchema { .. })));
    }

    let (tag, raw, cnt) = (
        col("tag", utf8(Some(16))),
        col("raw", Ct::Bytes { max_len: None }),
        col("cnt", Ct::Int),
    );
    let s1 = StoreSchema::new(
        "s",
        Sk::File,
        tx,
        vec![id32.clone(), tag.clone(), cnt.clone(), raw.clone()],
    )?;
    let s2 = StoreSchema::new("s", Sk::File, tx, vec![raw, tag, cnt, id32.clone()])?;
    assert_eq!(
        (
            s1.fingerprint(),
            s1.commit_strength(),
            s1.allows_collision_discharge()
        ),
        (s2.fingerprint(), tx, true)
    );
    assert!(utf8(Some(2)).matches_value(&Sv::Utf8("éé".into())));
    assert!(!utf8(Some(2)).matches_value(&Sv::Utf8("ééé".into())));
    assert!(!Ct::Bool.matches_value(&Sv::Int(1)));
    assert_eq!(Sv::f64(1.5), Sv::F64(1.5f64.to_bits()));
    assert_eq!(
        StoreError::NotFound { key: "k".into() }.to_atom_word(),
        Word::atom(builtin_atom::NOT_FOUND)
    );
    assert!(
        Ct::Int32.is_subtype_of(Ct::Int64)
            && Ct::Int64.is_subtype_of(Ct::Int)
            && !Ct::Int64.is_subtype_of(Ct::Int32)
    );
    assert!(
        utf8(Some(40)).is_subtype_of(utf8(Some(80)))
            && utf8(Some(40)).is_subtype_of(utf8(None))
            && !utf8(None).is_subtype_of(utf8(Some(80)))
    );
    assert!(Ct::Bytes { max_len: Some(8) }.is_subtype_of(Ct::Bytes { max_len: Some(16) }));

    let live = pg_schema(vec![
        id32.clone(),
        sku40.clone(),
        col("note", utf8(None)).nullable(),
        col("status", utf8(Some(16))).with_default(),
        col("opt_n", Ct::Int32).nullable(),
        col("code", utf8(Some(16))).nullable().unique(),
    ])?;
    let pinned_rw = pg_schema(vec![id32.clone(), sku40.clone()])?;
    let rep = verify_catalog_handshake(&pinned_rw, &live, Am::ReadWrite, Some(&["id", "sku"]))?;
    assert_eq!(
        (
            rep.schema_name.as_str(),
            rep.checked_read_columns,
            rep.checked_required_write_columns
        ),
        ("orders", 2, 2)
    );

    let pinned_ro = pg_schema(vec![col("id", Ct::Int64).primary_key()])?;
    assert_eq!(
        verify_catalog_handshake(&pinned_ro, &live, Am::ReadOnly, None)?.checked_read_columns,
        1
    );
    assert_mismatch(&pinned_ro, &live, Am::ReadWrite, None);

    // Commit-strength downgrade rejected; upgrades succeed (#1300 1B).
    let with_cs = |cs| {
        StoreSchema::new(
            "orders",
            Sk::Postgres,
            cs,
            vec![id32.clone(), sku40.clone()],
        )
    };
    let (s_raw, s_idem) = (
        with_cs(CommitStrength::Raw)?,
        with_cs(CommitStrength::Idempotent)?,
    );
    assert_mismatch(&pinned_rw, &s_raw, Am::ReadOnly, None);
    assert_mismatch(&pinned_rw, &s_idem, Am::ReadOnly, None);
    assert_mismatch(&s_idem, &s_raw, Am::ReadOnly, None);
    assert!(verify_catalog_handshake(&s_raw, &live, Am::ReadWrite, None).is_ok());
    assert!(verify_catalog_handshake(&s_idem, &live, Am::ReadWrite, None).is_ok());
    assert!(verify_catalog_handshake(&s_raw, &s_idem, Am::ReadOnly, None).is_ok());

    // Unique drift & ReadWrite optional-column checks under used_columns (#1300 1A, 1C).
    let pg3 = |c| pg_schema(vec![id32.clone(), sku40.clone(), c]);
    let req_uniq = pg_schema(vec![id32.clone(), sku40.clone().unique()])?;
    let omit_uniq = pg3(col("code", utf8(Some(16))).nullable())?;
    let opt_wide = pg3(col("opt_n", Ct::Int64).nullable())?;
    let null_def = pg3(col("status", utf8(Some(16))).nullable())?;
    assert!(verify_catalog_handshake(&omit_uniq, &live, Am::ReadOnly, None).is_ok());
    assert!(verify_catalog_handshake(&opt_wide, &live, Am::ReadOnly, Some(&["id"])).is_ok());

    let wrong_kind = StoreSchema::new("orders", Sk::Kv, tx, vec![id32.clone()])?;
    let wrong_pk = pg_schema(vec![sku40.clone().primary_key()])?;
    let extra_prog = pg3(col("zzz_ghost", Ct::Bool))?;
    let missing_req_live = pg_schema(vec![id32.clone()])?;
    let fake_default = pg_schema(vec![id32.clone(), sku40.clone().with_default()])?;
    let wide_write = pg_schema(vec![id32.clone(), col("sku", utf8(Some(80)))])?;
    let bad_null_r = pg_schema(vec![id32.clone(), col("note", utf8(None))])?;
    let bad_null_w = pg_schema(vec![id32.clone(), sku40.nullable()])?;
    let bad_read_ty = pg_schema(vec![id32, col("sku", Ct::Int64)])?;

    let only_id = Some(&["id"][..]);
    assert_eq!(
        verify_catalog_handshake(&extra_prog, &live, Am::ReadOnly, only_id)?.checked_read_columns,
        1
    );
    for (s, m, u) in [
        (&wrong_kind, Am::ReadOnly, None),
        (&wrong_pk, Am::ReadOnly, None),
        (&extra_prog, Am::ReadOnly, None),
        (&extra_prog, Am::ReadWrite, only_id),
        (&missing_req_live, Am::ReadWrite, None),
        (&fake_default, Am::ReadWrite, None),
        (&wide_write, Am::ReadWrite, None),
        (&bad_null_r, Am::ReadOnly, None),
        (&bad_null_w, Am::ReadWrite, None),
        (&bad_read_ty, Am::ReadOnly, None),
        (&req_uniq, Am::ReadOnly, None),
        (&req_uniq, Am::ReadWrite, only_id),
        (&omit_uniq, Am::ReadWrite, None),
        (&omit_uniq, Am::ReadWrite, only_id),
        (&opt_wide, Am::ReadWrite, only_id),
        (&null_def, Am::ReadWrite, only_id),
        (&pinned_rw, Am::ReadOnly, Some(&["bogus"][..])),
    ] {
        assert_mismatch(s, &live, m, u);
    }
    Ok(())
}

#[test]
fn store_transactions_collisions_unique_swaps_and_linear_on_abort() -> TestRes {
    use {StoreError as Se, StoreValue as Sv, TxnLifecycleState as Tls};
    let c = StoreTxn::contract();
    assert!(
        c.type_name == "StoreTxn"
            && c.is_valid_consumer("commit")
            && c.is_valid_consumer("rollback")
            && !c.is_valid_consumer("drop")
    );
    assert!(!c.satisfies_normal_drop() && c.abort_handler() == Some("rollback"));
    let _validated =
        ResourceConsumeContract::new(c.type_name, c.consumers, c.else_msg, c.on_abort)?;

    let schema = users_schema(CommitStrength::Transactional)?;
    let (mut st, _) =
        Store::with_catalog_handshake(schema.clone(), &schema, StoreAccessMode::ReadWrite, None)?;
    let mut reg: ResourceFinalizerRegistry<Store> = ResourceFinalizerRegistry::new();
    assert!(st.is_empty() && st.schema().name() == "users");
    assert_eq!(
        st.get("missing"),
        Err(Se::NotFound {
            key: "missing".into()
        })
    );

    let mut tx1 = StoreTxn::begin(&mut st, &mut reg)?;
    assert_eq!(
        (tx1.txn_id(), tx1.base_gen(), st.active_txn_count()),
        (0, 0, 1)
    );
    let mut r1 = user_row(1, "alice@zed.dev", None)
        .with_col("score", Sv::f64(f64::NAN))
        .with_col("blob", Sv::Bytes(vec![1, 2, 3]))
        .with_col("created_at", Sv::Timestamp(999))
        .with_col("active", Sv::Bool(true));
    assert!(
        r1.get("score") == Some(&Sv::F64(CANON_NAN_BITS)) && r1.get("age").is_some_and(Sv::is_null)
    );
    tx1.put("u1", r1.clone());
    assert_eq!((tx1.pending_write_count(), tx1.get(&st, "u1")?), (1, &r1));
    assert_eq!(tx1.commit(&mut st, &mut reg)?, 1);
    assert!(
        st.generation() == 1
            && st.len() == 1
            && st.committed_count() == 1
            && reg.active_count() == 0
    );
    assert!(st.txn_state(0) == Some(Tls::Committed) && st.audit_unconsumed_txns().is_ok());

    let (mut ta, mut tb, mut tc) = (
        StoreTxn::begin(&mut st, &mut reg)?,
        StoreTxn::begin(&mut st, &mut reg)?,
        StoreTxn::begin(&mut st, &mut reg)?,
    );
    ta.put("u2", user_row(2, "bob@zed.dev", Some(30)));
    tb.put("u3", user_row(3, "carol@zed.dev", Some(25)));
    tc.put("u2", user_row(2, "conflict@zed.dev", Some(40)));
    assert_eq!(
        (ta.commit(&mut st, &mut reg)?, tb.commit(&mut st, &mut reg)?),
        (2, 3)
    );
    let coll = tc.commit(&mut st, &mut reg);
    assert!(matches!(coll, Err(Se::Collision { ref key, .. }) if key == "u2"));
    assert_eq!(
        coll.err().map(|e| e.to_atom_word()),
        Some(Word::atom(builtin_atom::COLLISION))
    );
    assert_eq!(
        st.get("u2")?.get("email"),
        Some(&Sv::Utf8("bob@zed.dev".into()))
    );

    let mut t_dup = StoreTxn::begin(&mut st, &mut reg)?;
    t_dup.put("u4", user_row(4, "alice@zed.dev", Some(20)));
    assert_collision(t_dup.commit(&mut st, &mut reg));

    let mut t_intra = StoreTxn::begin(&mut st, &mut reg)?;
    t_intra.put("u5", user_row(5, "same@zed.dev", Some(20)));
    t_intra.put("u6", user_row(6, "same@zed.dev", Some(21)));
    assert_collision(t_intra.commit(&mut st, &mut reg));

    let mut t_swap = StoreTxn::begin(&mut st, &mut reg)?;
    t_swap.put(
        "u1",
        user_row(1, "bob@zed.dev", Some(22)).with_col("nick", Sv::Null),
    );
    t_swap.put("u2", user_row(2, "alice@zed.dev", Some(30)));
    t_swap.commit(&mut st, &mut reg)?;
    assert_eq!(
        st.get("u1")?.get("email"),
        Some(&Sv::Utf8("bob@zed.dev".into()))
    );
    assert_eq!(
        st.get("u2")?.get("email"),
        Some(&Sv::Utf8("alice@zed.dev".into()))
    );

    let (mut t_del, mut t_stale) = (
        StoreTxn::begin(&mut st, &mut reg)?,
        StoreTxn::begin(&mut st, &mut reg)?,
    );
    assert_eq!(t_del.get(&st, "u1")?.get("id"), Some(&Sv::Int(1)));
    t_del.delete("u3");
    assert!(matches!(t_del.get(&st, "u3"), Err(Se::NotFound { .. })));
    t_del.commit(&mut st, &mut reg)?;
    t_stale.put("u3", user_row(3, "zombie@zed.dev", Some(99)));
    assert_collision(t_stale.commit(&mut st, &mut reg));

    let mut t_over = StoreTxn::begin(&mut st, &mut reg)?;
    t_over.put(
        "u1",
        user_row(1, "bob2@zed.dev", Some(23)).with_col("nick", Sv::Null),
    );
    t_over.commit(&mut st, &mut reg)?;
    let mut t_vac = StoreTxn::begin(&mut st, &mut reg)?;
    t_vac.delete("u_never");
    t_vac.commit(&mut st, &mut reg)?;

    let (mut t_ms, mut t_mu) = (
        StoreTxn::begin(&mut st, &mut reg)?,
        StoreTxn::begin(&mut st, &mut reg)?,
    );
    t_mu.put("u1", user_row(1, "bob3@zed.dev", Some(24)));
    t_mu.delete("u_never");
    t_mu.commit(&mut st, &mut reg)?;
    t_ms.put("u1", user_row(1, "old@zed.dev", Some(24)));
    t_ms.put("u9", user_row(9, "nine@zed.dev", Some(29)));
    assert_collision(t_ms.commit(&mut st, &mut reg));

    let mut t_mc = StoreTxn::begin(&mut st, &mut reg)?;
    t_mc.delete("u_never");
    t_mc.put("u9", user_row(9, "alice@zed.dev", Some(29)));
    assert_collision(t_mc.commit(&mut st, &mut reg));

    assert!(matches!(
        StoreTxn::begin_with_deps(&mut st, &mut reg, &[ResourceId(999)]),
        Err(Se::ResourceRegistry(_))
    ));
    assert_eq!(st.active_txn_count(), 0);
    let parent_res = reg.register("db_conn", &[], |_| {})?;
    let t_dep = StoreTxn::begin_with_deps(&mut st, &mut reg, &[parent_res])?;
    assert!(reg.release_all(&mut st) == 2 && st.txn_state(t_dep.txn_id()) == Some(Tls::Aborted));
    drop(t_dep);

    r1.set("email", Sv::Utf8("x".repeat(100)));
    for bad_row in [
        r1,
        StoreRow::new().with_col("id", Sv::Int(10)),
        StoreRow::new()
            .with_col("id", Sv::Int(10))
            .with_col("email", Sv::Null),
        user_row(10, "ok@zed.dev", Some(i64::MAX)),
        user_row(10, "ok2@zed.dev", None).with_col("extra", Sv::Bool(true)),
    ] {
        let mut tb = StoreTxn::begin(&mut st, &mut reg)?;
        tb.put("u10", bad_row);
        let err = tb.commit(&mut st, &mut reg);
        assert!(matches!(err, Err(Se::InvalidRow { .. })));
        assert_eq!(
            err.err().map(|e| e.to_atom_word()),
            Some(Word::atom(builtin_atom::TYPE_MISMATCH))
        );
    }

    let mut t_rb = StoreTxn::begin(&mut st, &mut reg)?;
    t_rb.put("u99", user_row(99, "rb@zed.dev", None));
    t_rb.rollback(&mut st, &mut reg)?;
    assert!(matches!(st.get("u99"), Err(Se::NotFound { .. })) && st.rolled_back_count() >= 1);

    let (mut t_ab1, mut t_ab2) = (
        StoreTxn::begin(&mut st, &mut reg)?,
        StoreTxn::begin(&mut st, &mut reg)?,
    );
    t_ab1.put("u77", user_row(77, "ab1@zed.dev", None));
    t_ab2.put("u78", user_row(78, "ab2@zed.dev", None));
    let ab1_id = t_ab1.txn_id();
    assert_eq!(reg.release_all(&mut st), 2);
    assert_eq!(
        (
            st.aborted_count(),
            st.active_txn_count(),
            st.txn_state(ab1_id)
        ),
        (3, 0, Some(Tls::Aborted))
    );
    let late = t_ab1.commit(&mut st, &mut reg);
    assert_eq!(late, Err(Se::TxnAlreadyConsumed { txn_id: ab1_id }));
    assert_eq!(
        late.err().map(|e| e.to_atom_word()),
        Some(Word::atom(builtin_atom::CONTRACT_MISMATCH))
    );
    drop(t_ab2);

    let (leaked_id, leaked_res);
    {
        let mut t_leak = StoreTxn::begin(&mut st, &mut reg)?;
        (leaked_id, leaked_res) = (t_leak.txn_id(), t_leak.resource_id());
        t_leak.put("u_leak", user_row(500, "leak@zed.dev", None));
    }
    assert!(matches!(st.get("u_leak"), Err(Se::NotFound { .. })) && st.active_txn_count() == 1);
    let vs = st
        .audit_unconsumed_txns()
        .err()
        .ok_or("expected violation")?;
    assert_eq!(
        (vs.len(), vs[0].txn_id, vs[0].resource_id),
        (1, leaked_id, leaked_res)
    );
    assert!(vs[0].else_msg.contains("commit") && vs[0].else_msg.contains("rollback"));
    assert!(reg.release_all(&mut st) == 1 && st.audit_unconsumed_txns().is_ok());
    Ok(())
}
