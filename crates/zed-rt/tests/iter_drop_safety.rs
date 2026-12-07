//! Safe-Rust (`#![forbid(unsafe_code)]`) soundness, cross-heap isolation, and
//! zero-allocation multi-resource shutdown regression tests for `RetireQueue`,
//! `ResourceFinalizerRegistry`, and `exit_reclaim_owned`.

#![forbid(unsafe_code)]

use zed_rt::{
    ExitReclaimError, ExitReclaimPolicy, LimitTracker, MainLimits, OwnedWord, ResourceError,
    ResourceFinalizerRegistry, ResourceId, RetireEnqueueOutcome, RetireQueue, RtError, RtHeap,
    exit_reclaim_owned,
};

#[test]
fn retire_queue_rejects_cross_heap_access_in_safe_rust_without_ub_or_stats_corruption() {
    let mut heap_a = RtHeap::new();
    let mut heap_b = RtHeap::new();
    let mut rq = RetireQueue::new();

    // Allocate `bytes` + `tup([bytes])` on `heap_a` (`bytes.rc == 2`), then retire `tup`.
    let bytes = heap_a
        .alloc_rope_str_owned("cross-heap-safe-check")
        .unwrap();
    let tup = heap_a.alloc_tuple_owned(&[&bytes]).unwrap();
    assert!(matches!(
        rq.retire_owned(&mut heap_a, tup).unwrap(),
        RetireEnqueueOutcome::Enqueued { .. }
    ));
    let stats_a_before = heap_a.stats();

    // Allocate an unrelated object on `heap_b` so `heap_b` has a distinct non-zero `heap_id`.
    let owned_b = heap_b.alloc_tuple_owned(&[&OwnedWord::int(42)]).unwrap();
    let stats_b_before = heap_b.stats();

    // Hold a live immutable `&RcHeader` borrow on `bytes` inside `heap_a` while attempting
    // every safe `RetireQueue` & `exit_reclaim_owned` entry point against foreign `heap_b`.
    let hdr = heap_a
        .inspect_header(bytes.as_ref(&heap_a).unwrap())
        .unwrap();
    assert_eq!(hdr.refcount.load(std::sync::atomic::Ordering::Relaxed), 2);

    assert!(matches!(
        rq.drain_all(&mut heap_b),
        Err(RtError::RefCount { .. })
    ));
    assert!(matches!(
        rq.drain_quantum(&mut heap_b, 1),
        Err(RtError::RefCount { .. })
    ));
    assert!(matches!(
        rq.drain_quantum(&mut heap_b, 0),
        Err(RtError::RefCount { .. })
    ));
    assert!(matches!(
        rq.drain_until_under_budget(&mut heap_b, 0),
        Err(RtError::RefCount { .. })
    ));
    let limits = LimitTracker::new(MainLimits::unbounded().with_heap_bytes(0));
    assert!(matches!(
        rq.drain_for_limit_tracker(&mut heap_b, &limits),
        Err(RtError::RefCount { .. })
    ));
    assert!(matches!(
        rq.drain_heartbeat_step(&mut heap_b, Some(&limits), true, 4),
        Err(RtError::RefCount { .. })
    ));

    // Interleaving `retire_owned` on `heap_b` fails closed AND returns `owned_b` untouched.
    let err = rq.retire_owned(&mut heap_b, owned_b).unwrap_err();
    let (owned_b, rt_err) = err.into_parts();
    assert!(matches!(rt_err, RtError::RefCount { .. }));

    // `exit_reclaim_owned` rejects foreign `retire_queue` BEFORE executing any finalizer
    // under both `FullTeardownVerify` and `ExitNoFreePure`.
    let mut reg_b: ResourceFinalizerRegistry<Vec<&'static str>> = ResourceFinalizerRegistry::new();
    let mut log_b = Vec::new();
    reg_b.register("port_b", &[], |l| l.push("port_b")).unwrap();
    let mut roots_b = vec![owned_b];
    for policy in [
        ExitReclaimPolicy::FullTeardownVerify,
        ExitReclaimPolicy::ExitNoFreePure,
    ] {
        let exit_err = exit_reclaim_owned(
            &mut heap_b,
            &mut rq,
            &mut reg_b,
            &mut log_b,
            &mut roots_b,
            policy,
        )
        .unwrap_err();
        assert!(matches!(
            exit_err,
            ExitReclaimError::Runtime(RtError::RefCount { .. })
        ));
        assert!(log_b.is_empty(), "finalizers must not run on invalid exit");
        assert_eq!(reg_b.active_count(), 1);
        assert_eq!(roots_b.len(), 1);
    }

    // `hdr` on `heap_a` stayed untouched with refcount == 2 and zero aliasing UB!
    assert_eq!(hdr.refcount.load(std::sync::atomic::Ordering::Relaxed), 2);
    assert_eq!(heap_a.stats(), stats_a_before);
    assert_eq!(heap_b.stats(), stats_b_before);

    // Draining `rq` on its true owner `heap_a` succeeds and clears the heap binding,
    // allowing `rq` to be reused cleanly on `heap_b`.
    let drained = rq.drain_all(&mut heap_a).unwrap();
    assert_eq!(drained.freed_objects, 1);
    assert!(rq.is_empty());
    heap_a.release(bytes).unwrap();
    assert_eq!(heap_a.live_objects(), 0);
    assert_eq!(heap_a.stats().live_bytes, 0);

    let owned_b = roots_b.pop().unwrap();
    assert!(matches!(
        rq.retire_owned(&mut heap_b, owned_b).unwrap(),
        RetireEnqueueOutcome::Enqueued { .. }
    ));
    let rep_b = exit_reclaim_owned(
        &mut heap_b,
        &mut rq,
        &mut reg_b,
        &mut log_b,
        &mut roots_b,
        ExitReclaimPolicy::FullTeardownVerify,
    )
    .unwrap();
    assert_eq!(rep_b.finalizers_run, 1);
    assert_eq!(rep_b.freed_objects, 1);
    assert_eq!(log_b, vec!["port_b"]);
    assert_eq!(heap_b.live_objects(), 0);
    assert_eq!(heap_b.stats().live_bytes, 0);
}

#[test]
fn exit_reclaim_owned_rejects_foreign_roots_before_running_finalizers() {
    let mut heap_a = RtHeap::new();
    let mut heap_b = RtHeap::new();
    let mut rq = RetireQueue::new();
    let mut reg: ResourceFinalizerRegistry<Vec<&'static str>> = ResourceFinalizerRegistry::new();
    let mut log = Vec::new();
    reg.register("db_a", &[], |l| l.push("db_a")).unwrap();

    let foreign = heap_b.alloc_tuple_owned(&[&OwnedWord::int(9)]).unwrap();
    let mut roots = vec![foreign];
    let err = exit_reclaim_owned(
        &mut heap_a,
        &mut rq,
        &mut reg,
        &mut log,
        &mut roots,
        ExitReclaimPolicy::FullTeardownVerify,
    )
    .unwrap_err();
    assert!(matches!(
        err,
        ExitReclaimError::Runtime(RtError::RefCount { .. })
    ));
    assert!(log.is_empty());
    assert_eq!(reg.active_count(), 1);
    assert_eq!(roots.len(), 1);

    // Clean up both heaps and registry cleanly.
    for w in roots {
        heap_b.release(w).unwrap();
    }
    assert_eq!(reg.release_all(&mut log), 1);
    assert_eq!(log, vec!["db_a"]);
    assert_eq!(heap_a.live_objects(), 0);
    assert_eq!(heap_b.live_objects(), 0);
}

#[test]
fn resource_registry_releases_32_independent_and_chained_resources_in_dag_postorder() {
    let mut reg: ResourceFinalizerRegistry<Vec<usize>> = ResourceFinalizerRegistry::new();
    let base = reg.register("base", &[], |log| log.push(0)).unwrap();
    let mid = reg.register("mid", &[base], |log| log.push(1)).unwrap();
    let _top = reg.register("top", &[mid], |log| log.push(2)).unwrap();
    for idx in 3..32usize {
        reg.register("independent", &[], move |log| log.push(idx))
            .unwrap();
    }
    assert_eq!(reg.active_count(), 32);

    let mut log = Vec::new();
    let released = reg.release_all(&mut log);
    assert_eq!(released, 32);
    assert_eq!(reg.active_count(), 0);
    assert_eq!(log.len(), 32);

    // Deterministic reverse-ID order for independent roots, strict DAG postorder for chain.
    let pos = |id: usize| log.iter().position(|&x| x == id).unwrap();
    assert!(pos(2) < pos(1));
    assert!(pos(1) < pos(0));
    assert_eq!(log[0], 31);
    assert_eq!(log.last(), Some(&0));
}

#[test]
fn resource_finalizer_registry_dag_postorder_and_negative_controls() {
    let mut reg: ResourceFinalizerRegistry<Vec<&'static str>> =
        ResourceFinalizerRegistry::default();
    let mut log: Vec<&'static str> = Vec::new();
    assert_eq!(reg.active_count(), 0);
    assert_eq!(reg.total_registered(), 0);
    assert_eq!(reg.release_all(&mut log), 0);
    assert_eq!(reg.is_released(ResourceId(99)), None);
    assert_eq!(reg.active_dependents(ResourceId(99)), None);
    assert!(format!("{reg:?}").contains("ResourceFinalizerRegistry"));

    // Build diamond + chain DAG: query -> [tx, cache] -> db; cursor -> stmt -> db.
    let db = reg.register("db", &[], |l| l.push("db")).unwrap();
    let tx = reg.register("tx", &[db, db], |l| l.push("tx")).unwrap();
    assert_eq!(reg.active_dependents(db), Some(1));
    let cache = reg.register("cache", &[db], |l| l.push("cache")).unwrap();
    let query = reg
        .register("query", &[tx, cache], |l| l.push("query"))
        .unwrap();
    let stmt = reg.register("stmt", &[db], |l| l.push("stmt")).unwrap();
    let cursor = reg
        .register("cursor", &[stmt], |l| l.push("cursor"))
        .unwrap();
    assert_eq!(reg.active_dependents(db), Some(3));
    assert_eq!(reg.total_registered(), 6);
    assert_eq!(reg.active_count(), 6);
    assert_eq!(reg.is_released(db), Some(false));

    // Negative controls: unknown deps, self-cycle, 2-cycle, 3-cycle, diamond reachability,
    // and early release of a depended resource.
    assert!(matches!(
        reg.register("bad", &[ResourceId(999)], |_| {}),
        Err(ResourceError::UnknownDependency { .. })
    ));
    assert!(matches!(
        reg.add_dependency(ResourceId(999), db),
        Err(ResourceError::UnknownResource { .. })
    ));
    assert!(matches!(
        reg.add_dependency(stmt, ResourceId(999)),
        Err(ResourceError::UnknownDependency { .. })
    ));
    assert!(matches!(
        reg.add_dependency(db, db),
        Err(ResourceError::CyclicDependency { .. })
    ));
    assert!(matches!(
        reg.add_dependency(db, stmt),
        Err(ResourceError::CyclicDependency { .. })
    ));
    assert!(matches!(
        reg.add_dependency(db, cursor),
        Err(ResourceError::CyclicDependency { .. })
    ));
    assert!(matches!(
        reg.add_dependency(db, query),
        Err(ResourceError::CyclicDependency { .. })
    ));
    let leaf_node = reg
        .register("leaf_node", &[], |l| l.push("leaf_node"))
        .unwrap();
    reg.add_dependency(leaf_node, query).unwrap();
    assert_eq!(reg.release_one(leaf_node, &mut log).unwrap(), "leaf_node");
    assert!(matches!(
        reg.release_one(db, &mut log),
        Err(ResourceError::HasActiveDependents {
            dependent_count: 3,
            ..
        })
    ));
    assert!(matches!(
        reg.release_one(ResourceId(999), &mut log),
        Err(ResourceError::UnknownResource { .. })
    ));

    // Valid post-registration dependency (`cursor -> cache`) + idempotent duplicate edge.
    reg.add_dependency(cursor, cache).unwrap();
    reg.add_dependency(cursor, cache).unwrap();
    assert_eq!(reg.active_dependents(cache), Some(2));

    // Early release of leaf `cursor` succeeds; releasing it twice or depending on it fails closed.
    assert_eq!(reg.release_one(cursor, &mut log).unwrap(), "cursor");
    assert_eq!(reg.is_released(cursor), Some(true));
    assert!(matches!(
        reg.release_one(cursor, &mut log),
        Err(ResourceError::AlreadyReleased { .. })
    ));
    assert!(matches!(
        reg.register("after_cursor", &[cursor], |_| {}),
        Err(ResourceError::AlreadyReleasedDependency { .. })
    ));
    assert!(matches!(
        reg.add_dependency(cursor, db),
        Err(ResourceError::AlreadyReleased { .. })
    ));
    assert!(matches!(
        reg.add_dependency(stmt, cursor),
        Err(ResourceError::AlreadyReleasedDependency { .. })
    ));

    // Release remaining resources in strict deterministic DAG postorder.
    let mut observed: Vec<(ResourceId, &'static str)> = Vec::new();
    let count = reg.release_all_with_observer(&mut log, |id, lbl| observed.push((id, lbl)));
    assert_eq!(count, 5);
    assert_eq!(reg.active_count(), 0);
    assert_eq!(observed.len(), 5);

    let pos = |name: &str| log.iter().position(|&s| s == name).unwrap();
    assert!(pos("cursor") < pos("stmt"));
    assert!(pos("cursor") < pos("cache"));
    assert!(pos("stmt") < pos("db"));
    assert!(pos("query") < pos("tx"));
    assert!(pos("query") < pos("cache"));
    assert!(pos("tx") < pos("db"));
    assert!(pos("cache") < pos("db"));
    assert_eq!(log.last(), Some(&"db"));
}

#[test]
fn shutdown_retry_releases_dependencies_after_callback_unwind() {
    use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};

    // 1. Finalizer panic unwind: `child` is already committed as released and `db`'s
    //    active-dependent count is already decremented BEFORE the finalizer runs, so
    //    retrying `release_all` cleanly releases `db` without getting wedged.
    let mut reg: ResourceFinalizerRegistry<Vec<&'static str>> = ResourceFinalizerRegistry::new();
    let mut log = Vec::new();
    let db = reg.register("db", &[], |l| l.push("db")).unwrap();
    let child = reg
        .register("child", &[db], |_| {
            resume_unwind(Box::new("simulated finalizer unwind"))
        })
        .unwrap();
    assert_eq!(reg.active_dependents(db), Some(1));

    let res = catch_unwind(AssertUnwindSafe(|| reg.release_all(&mut log)));
    assert!(res.is_err(), "finalizer panic must propagate");
    assert_eq!(reg.is_released(child), Some(true));
    assert_eq!(reg.is_released(db), Some(false));
    assert_eq!(reg.active_dependents(db), Some(0));
    assert_eq!(reg.active_count(), 1);

    let retried = reg.release_all(&mut log);
    assert_eq!(retried, 1);
    assert_eq!(reg.active_count(), 0);
    assert_eq!(reg.is_released(db), Some(true));
    assert_eq!(log, vec!["db"]);

    // 2. Observer panic unwind in `release_all_with_observer`: `dep` still becomes ready
    //    and releases cleanly on retry without double-running `leaf`'s finalizer.
    let mut reg2: ResourceFinalizerRegistry<Vec<&'static str>> = ResourceFinalizerRegistry::new();
    let mut log2 = Vec::new();
    let base = reg2.register("base", &[], |l| l.push("base")).unwrap();
    let leaf = reg2.register("leaf", &[base], |l| l.push("leaf")).unwrap();

    let obs_res = catch_unwind(AssertUnwindSafe(|| {
        reg2.release_all_with_observer(&mut log2, |id, _| {
            if id == leaf {
                resume_unwind(Box::new("simulated observer unwind"));
            }
        });
    }));
    assert!(obs_res.is_err());
    assert_eq!(log2, vec!["leaf"]);
    assert_eq!(reg2.is_released(leaf), Some(true));
    assert_eq!(reg2.active_dependents(base), Some(0));
    assert_eq!(reg2.active_count(), 1);

    assert_eq!(reg2.release_all(&mut log2), 1);
    assert_eq!(reg2.active_count(), 0);
    assert_eq!(log2, vec!["leaf", "base"]);
}
