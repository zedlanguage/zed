#![forbid(unsafe_code)]
//! Comprehensive verification of universal Perceus-managed resource lifecycles
//! (`ResourceSpec`, `ManagedResource`, `ErasedManagedHandle`, `ResourceTracker`,
//! `ResourceRegistry`, constant-stack `ResourceDropQueue`) and runtime
//! `WriteIdempotencyPolicy` enforcement in `RetryPolicy` / `HedgePolicy`
//! (`design/05-09 §§1, 4.1`).

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Barrier, Mutex};
use std::thread;

use zed_rt::{
    BackoffSchedule, ErasedManagedHandle, FailureAtom, HedgeLegResult, HedgePolicy, HedgeWinner,
    IoReason, ManagedResource, ManualClock, PolicyError, ResourceAccessError, ResourceEventKind,
    ResourceRegistry, ResourceSpec, ResourceTracker, RetryPolicy, Scheduler, SerialScheduler,
    WriteIdempotencyPolicy, builtin_atom, drop_queue_stats,
};

struct MockHandle {
    tag: u64,
    error_seen: AtomicU64,
    rolled_back: AtomicBool,
    close_log: Arc<MutexLog>,
}

#[derive(Default)]
struct MutexLog {
    closed_order: std::sync::Mutex<Vec<u64>>,
    close_calls: AtomicU64,
}

impl MutexLog {
    fn record_close(&self, tag: u64) {
        self.close_calls.fetch_add(1, Ordering::AcqRel);
        self.closed_order
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .push(tag);
    }

    fn order(&self) -> Vec<u64> {
        self.closed_order
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .clone()
    }

    fn count(&self) -> u64 {
        self.close_calls.load(Ordering::Acquire)
    }
}

struct SharedFdSpec;

impl ResourceSpec<MockHandle, (u64, Arc<MutexLog>), &'static str> for SharedFdSpec {
    const TYPE_NAME: &'static str = "SharedFd";

    fn init((tag, close_log): (u64, Arc<MutexLog>)) -> Result<MockHandle, &'static str> {
        if tag == 0 {
            return Err("invalid fd tag 0");
        }
        Ok(MockHandle {
            tag,
            error_seen: AtomicU64::new(0),
            rolled_back: AtomicBool::new(false),
            close_log,
        })
    }

    fn close(resource: MockHandle) {
        resource.close_log.record_close(resource.tag);
    }
}

struct DbTxnSpec;

impl ResourceSpec<MockHandle, (u64, Arc<MutexLog>), &'static str> for DbTxnSpec {
    const TYPE_NAME: &'static str = "DbTxn";

    fn init((tag, close_log): (u64, Arc<MutexLog>)) -> Result<MockHandle, &'static str> {
        Ok(MockHandle {
            tag,
            error_seen: AtomicU64::new(0),
            rolled_back: AtomicBool::new(false),
            close_log,
        })
    }

    fn on_error(resource: &MockHandle, err: FailureAtom) {
        resource
            .error_seen
            .store(u64::from(err.code), Ordering::Release);
        resource.rolled_back.store(true, Ordering::Release);
    }

    fn close(resource: MockHandle) {
        resource.close_log.record_close(resource.tag);
    }
}

struct ClosingOnErrorSpec;

impl ResourceSpec<MockHandle, (u64, Arc<MutexLog>), &'static str> for ClosingOnErrorSpec {
    const TYPE_NAME: &'static str = "ClosingOnErrorRes";
    const ON_ERROR_CLOSES: bool = true;

    fn init((tag, close_log): (u64, Arc<MutexLog>)) -> Result<MockHandle, &'static str> {
        Ok(MockHandle {
            tag,
            error_seen: AtomicU64::new(0),
            rolled_back: AtomicBool::new(false),
            close_log,
        })
    }

    fn on_error(resource: &MockHandle, err: FailureAtom) {
        resource
            .error_seen
            .store(u64::from(err.code), Ordering::Release);
    }

    fn close(resource: MockHandle) {
        resource.close_log.record_close(resource.tag);
    }
}

struct ChainNode {
    index: u64,
    counter: Arc<AtomicU64>,
    last_closed: Arc<AtomicU64>,
    monotone_ok: Arc<AtomicBool>,
}

struct ChainNodeSpec;

impl ResourceSpec<ChainNode, (u64, Arc<AtomicU64>, Arc<AtomicU64>, Arc<AtomicBool>), &'static str>
    for ChainNodeSpec
{
    const TYPE_NAME: &'static str = "SpillFileSlice";

    fn init(
        (index, counter, last_closed, monotone_ok): (
            u64,
            Arc<AtomicU64>,
            Arc<AtomicU64>,
            Arc<AtomicBool>,
        ),
    ) -> Result<ChainNode, &'static str> {
        Ok(ChainNode {
            index,
            counter,
            last_closed,
            monotone_ok,
        })
    }

    fn close(resource: ChainNode) {
        let prev = resource.last_closed.swap(resource.index, Ordering::AcqRel);
        if prev != u64::MAX && resource.index >= prev {
            resource.monotone_ok.store(false, Ordering::Release);
        }
        resource.counter.fetch_add(1, Ordering::AcqRel);
    }
}

#[test]
fn perceus_rc_lifecycle_non_closing_on_error_and_idempotent_close()
-> Result<(), Box<dyn std::error::Error>> {
    let log = Arc::new(MutexLog::default());
    let reg = ResourceRegistry::with_event_log();

    // Failed init must not leak or touch open count.
    let err = reg.acquire::<MockHandle, _, _, SharedFdSpec>((0, Arc::clone(&log)));
    assert!(err.is_err());
    assert_eq!(reg.open_resources(), 0);
    assert_eq!(reg.tracker().init_count(), 0);

    // Default ResourceSpec: ON_ERROR_CLOSES == false, CLOSE_IDEMPOTENT_WRITE == true.
    let txn = reg.acquire::<MockHandle, _, _, DbTxnSpec>((7, Arc::clone(&log)))?;
    let sibling = txn.clone();
    assert_eq!(txn.rc(), 2);
    assert!(!txn.meta().on_error_closes);
    assert!(txn.meta().close_idempotent_write);
    assert_eq!(txn.meta().type_name, "DbTxn");
    assert!(!txn.is_closed());
    assert!(!format!("{txn:?}").is_empty());

    // Error notification invokes rollback hook WITHOUT closing the resource,
    // so sibling holders remain completely safe and usable!
    let closed_by_err = txn.notify_error(FailureAtom::timeout());
    assert!(!closed_by_err);
    assert!(!txn.is_closed());
    assert!(!sibling.is_closed());
    assert_eq!(reg.open_resources(), 1);
    assert_eq!(log.count(), 0);
    let (seen_code, rolled) = sibling.with_ref(|h| {
        (
            h.error_seen.load(Ordering::Acquire),
            h.rolled_back.load(Ordering::Acquire),
        )
    })?;
    assert_eq!(seen_code, u64::from(builtin_atom::TIMEOUT));
    assert!(rolled);

    // Dropping one clone drops RC 2 -> 1 without closing.
    drop(txn);
    assert_eq!(sibling.rc(), 1);
    assert!(!sibling.is_closed());
    assert_eq!(log.count(), 0);

    // Explicit early close executes physical close ONCE; repeated close & final
    // Perceus rc == 0 drop become guaranteed idempotent no-ops.
    assert!(sibling.close());
    assert!(sibling.is_closed());
    assert!(!sibling.close());
    assert!(!sibling.close());
    assert!(!sibling.notify_error(FailureAtom::io_lost()));
    let post_close = sibling.with_ref(|h| h.tag);
    assert!(matches!(
        post_close,
        Err(ResourceAccessError::Closed {
            type_name: "DbTxn",
            ..
        })
    ));
    drop(sibling);

    assert!(reg.is_conserved());
    assert_eq!(reg.open_resources(), 0);
    assert_eq!(reg.tracker().init_count(), 1);
    assert_eq!(reg.tracker().physical_close_count(), 1);
    assert_eq!(reg.tracker().idempotent_noop_close_count(), 3);
    assert_eq!(reg.tracker().on_error_count(), 1);
    assert_eq!(reg.tracker().on_error_close_count(), 0);
    assert_eq!(log.count(), 1);
    assert_eq!(log.order(), vec![7]);

    let events = reg.tracker().events();
    assert_eq!(events.len(), 6);
    assert_eq!(events[0].kind, ResourceEventKind::Init);
    assert_eq!(
        events[1].kind,
        ResourceEventKind::OnError(FailureAtom::timeout())
    );
    assert_eq!(events[2].kind, ResourceEventKind::PhysicalClose);
    assert_eq!(events[3].kind, ResourceEventKind::IdempotentNoopClose);
    assert!(!format!("{:?}", reg.tracker()).is_empty());
    Ok(())
}

#[test]
fn custom_closing_on_error_and_standalone_untracked_resource()
-> Result<(), Box<dyn std::error::Error>> {
    let log = Arc::new(MutexLog::default());
    let reg = ResourceRegistry::new();
    let res = reg.acquire::<MockHandle, _, _, ClosingOnErrorSpec>((42, Arc::clone(&log)))?;
    assert!(res.meta().on_error_closes);
    assert_eq!(reg.tracker().events().len(), 0);

    let err_atom = FailureAtom::custom("abortCustom", 999);
    assert_eq!(err_atom.to_word().as_atom(), Some(999));
    assert_eq!(
        FailureAtom::contract_mismatch().to_word().as_atom(),
        Some(builtin_atom::CONTRACT_MISMATCH)
    );

    // Custom closing on_error triggers physical close exactly once; subsequent
    // explicit close and Perceus rc == 0 drop run zero extra physical closes.
    assert!(res.notify_error(err_atom));
    assert!(res.is_closed());
    assert!(!res.close());
    drop(res);

    assert!(reg.is_conserved());
    assert_eq!(reg.tracker().physical_close_count(), 1);
    assert_eq!(reg.tracker().on_error_close_count(), 1);
    assert_eq!(log.count(), 1);

    // Untracked standalone ManagedResource::acquire closes automatically at rc == 0.
    {
        let standalone = ManagedResource::acquire::<_, _, SharedFdSpec>((99, Arc::clone(&log)))?;
        assert!(standalone.id().0 >= 1);
        assert_eq!(standalone.with_ref(|h| h.tag)?, 99);
        let erased = standalone.erase();
        let erased_clone = erased.clone();
        assert_eq!(erased.rc(), 3);
        assert_eq!(erased.id(), standalone.id());
        assert_eq!(erased.meta(), standalone.meta());
        assert!(!format!("{erased:?}").is_empty());
        assert!(!erased.notify_error(FailureAtom::io_lost()));
        drop(erased_clone);
        assert_eq!(standalone.rc(), 2);
        assert!(erased.close());
        assert!(!erased.close());
        drop(erased);
        assert_eq!(standalone.rc(), 1);
    }
    assert_eq!(log.count(), 2);
    assert_eq!(log.order(), vec![42, 99]);

    // Verify re-entrant drop inside a `close(R)` hook + multi-dep fan-out drain + SerialScheduler.
    struct ReentrantHolder {
        inner: Option<ManagedResource<MockHandle>>,
    }
    struct ReentrantSpec;
    impl ResourceSpec<ReentrantHolder, ManagedResource<MockHandle>, &'static str> for ReentrantSpec {
        const TYPE_NAME: &'static str = "ReentrantHolder";
        fn init(inner: ManagedResource<MockHandle>) -> Result<ReentrantHolder, &'static str> {
            Ok(ReentrantHolder { inner: Some(inner) })
        }
        fn close(mut resource: ReentrantHolder) {
            drop(resource.inner.take());
        }
    }
    let fan_reg = ResourceRegistry::new();
    let d_a = fan_reg.acquire::<MockHandle, _, _, SharedFdSpec>((101, Arc::clone(&log)))?;
    let d_b = fan_reg.acquire::<MockHandle, _, _, SharedFdSpec>((102, Arc::clone(&log)))?;
    let nested = fan_reg.acquire::<MockHandle, _, _, SharedFdSpec>((103, Arc::clone(&log)))?;
    let parent = fan_reg.acquire_with_deps::<ReentrantHolder, _, _, ReentrantSpec>(
        nested,
        vec![d_a.erase(), d_b.erase()],
    )?;
    drop(d_a);
    drop(d_b);
    drop(parent);
    assert!(fan_reg.is_conserved());

    assert_eq!(SerialScheduler.idle_workers(), 0);
    assert_eq!(SerialScheduler.join(|| 11, || 22), (11, 22));

    let default_tracker = ResourceTracker::default();
    assert!(default_tracker.is_conserved());
    Ok(())
}

#[test]
fn shared_dependency_dag_and_100k_constant_stack_teardown() -> Result<(), Box<dyn std::error::Error>>
{
    let log = Arc::new(MutexLog::default());
    let reg = ResourceRegistry::with_event_log();

    // SharedFd (1) <- NestedMount (2) <- SpillFileSlice A (3) & SpillFileSlice B (4)
    let fd = reg.acquire::<MockHandle, _, _, SharedFdSpec>((1, Arc::clone(&log)))?;
    let mount = reg.acquire_with_deps::<MockHandle, _, _, SharedFdSpec>(
        (2, Arc::clone(&log)),
        vec![fd.erase()],
    )?;
    let slice_a = reg.acquire_with_deps::<MockHandle, _, _, SharedFdSpec>(
        (3, Arc::clone(&log)),
        vec![mount.erase()],
    )?;
    let slice_b = reg.acquire_with_deps::<MockHandle, _, _, SharedFdSpec>(
        (4, Arc::clone(&log)),
        vec![mount.erase()],
    )?;
    drop(fd);
    drop(mount);
    assert_eq!(reg.open_resources(), 4);

    // Dropping slice A releases ONLY slice A; mount & fd stay alive for slice B.
    drop(slice_a);
    assert_eq!(log.order(), vec![3]);
    assert_eq!(reg.open_resources(), 3);
    assert_eq!(slice_b.with_ref(|h| h.tag)?, 4);

    // Dropping slice B triggers reverse dependency chain: 4 -> 2 -> 1.
    drop(slice_b);
    assert_eq!(log.order(), vec![3, 4, 2, 1]);
    assert!(reg.is_conserved());

    // 100,000-deep chain must tear down in strictly O(1) call stack space!
    let chain_reg = ResourceRegistry::new();
    let closed_count = Arc::new(AtomicU64::new(0));
    let last_closed = Arc::new(AtomicU64::new(u64::MAX));
    let monotone_ok = Arc::new(AtomicBool::new(true));
    let depth = 100_000u64;
    let mut tip = chain_reg.acquire::<ChainNode, _, _, ChainNodeSpec>((
        0,
        Arc::clone(&closed_count),
        Arc::clone(&last_closed),
        Arc::clone(&monotone_ok),
    ))?;
    for i in 1..depth {
        let next = chain_reg.acquire_with_deps::<ChainNode, _, _, ChainNodeSpec>(
            (
                i,
                Arc::clone(&closed_count),
                Arc::clone(&last_closed),
                Arc::clone(&monotone_ok),
            ),
            vec![tip.erase()],
        )?;
        drop(tip);
        tip = next;
    }
    assert_eq!(chain_reg.open_resources(), depth);
    drop(tip);

    assert!(chain_reg.is_conserved());
    assert_eq!(chain_reg.open_resources(), 0);
    assert_eq!(chain_reg.tracker().physical_close_count(), depth);
    assert_eq!(closed_count.load(Ordering::Acquire), depth);
    assert_eq!(last_closed.load(Ordering::Acquire), 0);
    assert!(monotone_ok.load(Ordering::Acquire));
    assert!(drop_queue_stats().total_drained >= depth);
    Ok(())
}

#[test]
fn retry_and_hedge_enforce_write_idempotency_policy() -> Result<(), Box<dyn std::error::Error>> {
    let retry = RetryPolicy::new(2, BackoffSchedule::Constant { delay_ns: 10 });
    let hedge = HedgePolicy::new(20)?;
    let mut clock = ManualClock::new(0);

    // Non-idempotent external write WITHOUT idempotency key fails closed before attempt 0.
    let mut called = 0u32;
    let err_retry = retry.execute_checked(
        WriteIdempotencyPolicy::NON_IDEMPOTENT_WRITE,
        &mut clock,
        None,
        |_, _| {
            called += 1;
            Ok::<u32, PolicyError>(1)
        },
    );
    assert_eq!(called, 0);
    assert!(matches!(
        err_retry,
        Err(PolicyError::NonIdempotentRetry {
            policy_kind: "retry",
            ..
        })
    ));
    if let Err(ref e) = err_retry {
        assert!(!e.is_retryable());
        assert_eq!(
            e.to_atom_word().as_atom(),
            Some(builtin_atom::CONTRACT_MISMATCH)
        );
    }

    let err_hedge = hedge.execute_raced_checked(
        WriteIdempotencyPolicy::NON_IDEMPOTENT_WRITE,
        &mut clock,
        None,
        || HedgeLegResult {
            duration_ns: 5,
            outcome: Ok(1u32),
        },
        || HedgeLegResult {
            duration_ns: 5,
            outcome: Ok(2u32),
        },
    );
    assert!(matches!(
        err_hedge,
        Err(PolicyError::NonIdempotentRetry {
            policy_kind: "hedge",
            ..
        })
    ));

    // Idempotent external write IS admitted for retry and hedge!
    let mut attempts = 0u32;
    let ok_retry = retry.execute_checked(
        WriteIdempotencyPolicy::IDEMPOTENT_WRITE,
        &mut clock,
        None,
        |attempt, _| {
            attempts += 1;
            if attempt == 0 {
                Err(PolicyError::Io(IoReason::Busy))
            } else {
                Ok(42u32)
            }
        },
    )?;
    assert_eq!(ok_retry.value, 42);
    assert_eq!(ok_retry.attempts, 2);
    assert_eq!(attempts, 2);

    // Non-idempotent write WITH explicit idempotency-key witness is admitted.
    let ok_keyed = retry.execute_checked(
        WriteIdempotencyPolicy::NON_IDEMPOTENT_WRITE.with_idempotency_key(),
        &mut clock,
        None,
        |_, _| Ok(7u32),
    )?;
    assert_eq!(ok_keyed.value, 7);

    // Pure and idempotent operations succeed under hedged tail-latency racing.
    let ok_hedge = hedge.execute_raced_checked(
        WriteIdempotencyPolicy::PURE,
        &mut clock,
        None,
        || HedgeLegResult {
            duration_ns: 50,
            outcome: Ok(10u32),
        },
        || HedgeLegResult {
            duration_ns: 5,
            outcome: Ok(20u32),
        },
    )?;
    assert_eq!(ok_hedge.winner, HedgeWinner::Secondary);
    assert_eq!(ok_hedge.value, 20);
    assert!(ok_hedge.secondary_launched);
    Ok(())
}

struct ReentrantCloseRes {
    self_handle: Mutex<Option<ErasedManagedHandle>>,
    closes: Arc<AtomicU64>,
}

struct ReentrantCloseSpec;

impl ResourceSpec<ReentrantCloseRes, Arc<AtomicU64>, ()> for ReentrantCloseSpec {
    const TYPE_NAME: &'static str = "ReentrantClose";

    fn init(closes: Arc<AtomicU64>) -> Result<ReentrantCloseRes, ()> {
        Ok(ReentrantCloseRes {
            self_handle: Mutex::new(None),
            closes,
        })
    }

    fn on_error(resource: &ReentrantCloseRes, _err: FailureAtom) {
        let maybe_handle = resource
            .self_handle
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .clone();
        if let Some(h) = maybe_handle {
            // Custom `on_error` explicitly calls `close()` re-entrantly while
            // `notify_error` holds a read borrow: must NEVER deadlock!
            let _ = h.close();
        }
    }

    fn close(resource: ReentrantCloseRes) {
        let _ = resource
            .self_handle
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
            .take();
        resource.closes.fetch_add(1, Ordering::AcqRel);
    }
}

#[test]
fn reentrant_borrows_multithread_contention_and_tls_teardown_never_deadlock_or_panic()
-> Result<(), Box<dyn std::error::Error>> {
    // 1. Single-thread re-entrancy: with_ref -> with_ref, sibling with_ref,
    //    with_ref -> notify_error, and with_ref -> close (deferred physical close!).
    let reg = ResourceRegistry::new();
    let log = Arc::new(MutexLog::default());
    let r = reg
        .acquire::<MockHandle, _, _, SharedFdSpec>((77, Arc::clone(&log)))
        .map_err(|e| format!("acquire: {e}"))?;
    let sib = r.clone();

    let nested_tag = r.with_ref(|h1| {
        let inner = sib.with_ref(|h2| h1.tag + h2.tag);
        assert!(!r.notify_error(FailureAtom::timeout()));
        // Re-entrant close inside active borrow: sets closed latch immediately,
        // defers physical close until outer borrow exits, and blocks new borrows!
        assert!(r.close());
        assert!(!r.close());
        assert!(r.is_closed());
        assert!(matches!(
            sib.with_ref(|_| ()),
            Err(ResourceAccessError::Closed { .. })
        ));
        assert_eq!(log.count(), 0);
        inner
    })?;
    assert_eq!(nested_tag?, 154);
    // Physical close ran strictly once the instant the outer borrow exited!
    assert_eq!(log.count(), 1);
    assert_eq!(reg.tracker().physical_close_count(), 1);
    assert_eq!(reg.tracker().on_error_count(), 1);
    drop(sib);
    drop(r);
    assert!(reg.is_conserved());

    // 2. Custom `on_error` re-entrantly calling `handle.close()` (no deadlock!).
    let rc_closes = Arc::new(AtomicU64::new(0));
    let rc_res = reg
        .acquire::<ReentrantCloseRes, _, _, ReentrantCloseSpec>(Arc::clone(&rc_closes))
        .map_err(|()| "acquire reentrant".to_owned())?;
    rc_res.with_ref(|inner| {
        *inner
            .self_handle
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner) = Some(rc_res.erase());
    })?;
    assert!(!rc_res.notify_error(FailureAtom::io_lost()));
    assert!(rc_res.is_closed());
    assert_eq!(rc_closes.load(Ordering::Acquire), 1);
    drop(rc_res);
    assert_eq!(rc_closes.load(Ordering::Acquire), 1);
    assert!(reg.is_conserved());

    // 3. Multi-thread contention: 4 threads racing `with_ref`, `notify_error`, `close`.
    let mt_reg = ResourceRegistry::new();
    let mt_log = Arc::new(MutexLog::default());
    let mut handles = Vec::with_capacity(200);
    for idx in 1..=200u64 {
        let h = mt_reg
            .acquire::<MockHandle, _, _, SharedFdSpec>((idx, Arc::clone(&mt_log)))
            .map_err(|e| format!("mt acquire: {e}"))?;
        handles.push(h);
    }
    let barrier = Arc::new(Barrier::new(4));
    let mut threads = Vec::new();
    for tid in 0..4usize {
        let b = Arc::clone(&barrier);
        let cloned = handles.to_vec();
        threads.push(thread::spawn(move || {
            b.wait();
            for (i, h) in cloned.iter().enumerate() {
                let _ = h.with_ref(|m| m.tag);
                if (i + tid).is_multiple_of(3) {
                    let _ = h.notify_error(FailureAtom::timeout());
                }
                if (i + tid).is_multiple_of(2) {
                    let _ = h.close();
                }
            }
        }));
    }
    for t in threads {
        t.join().map_err(|_| "worker panicked".to_owned())?;
    }
    drop(handles);
    assert_eq!(mt_log.count(), 200);
    assert_eq!(mt_reg.tracker().physical_close_count(), 200);
    assert!(mt_reg.is_conserved());

    // 4. Non-panicking `Drop` during TLS teardown after `DROP_QUEUE` is destroyed:
    //    initialize `USER_TLS_CHAIN` FIRST, then trigger `DROP_QUEUE` on that thread
    //    so LIFO TLS destruction drops `DROP_QUEUE` before `USER_TLS_CHAIN`!
    thread_local! {
        static USER_TLS_CHAIN: Mutex<Option<ManagedResource<MockHandle>>> =
            const { Mutex::new(None) };
    }
    let tls_reg = ResourceRegistry::new();
    let tls_log = Arc::new(MutexLog::default());
    let tls_reg_bg = tls_reg.clone();
    let tls_log_bg = Arc::clone(&tls_log);
    let join = thread::spawn(move || -> Result<(), String> {
        let mut tip = tls_reg_bg
            .acquire::<MockHandle, _, _, SharedFdSpec>((1, Arc::clone(&tls_log_bg)))
            .map_err(|e| e.to_owned())?;
        for i in 2..=64u64 {
            let next = tls_reg_bg
                .acquire_with_deps::<MockHandle, _, _, SharedFdSpec>(
                    (i, Arc::clone(&tls_log_bg)),
                    vec![tip.erase()],
                )
                .map_err(|e| e.to_owned())?;
            tip = next;
        }
        // Step A: initialize USER_TLS_CHAIN first (no DROP_QUEUE access yet!).
        USER_TLS_CHAIN.with(|cell| {
            *cell
                .lock()
                .unwrap_or_else(std::sync::PoisonError::into_inner) = Some(tip);
        });
        // Step B: drop one dummy resource on this thread to initialize DROP_QUEUE AFTER USER_TLS_CHAIN.
        let dummy = tls_reg_bg
            .acquire::<MockHandle, _, _, SharedFdSpec>((999, Arc::clone(&tls_log_bg)))
            .map_err(|e| e.to_owned())?;
        drop(dummy);
        Ok(())
    });
    join.join()
        .map_err(|_| "TLS teardown thread panicked".to_owned())??;
    assert_eq!(tls_log.count(), 65);
    assert!(tls_reg.is_conserved());
    Ok(())
}
