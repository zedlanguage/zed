//! Coverage integration tests for `abi_resource.rs` and `abi_resource_table.rs`
//! covering `RtResourceTable`, `ManagedResource` bridges, `IntrusiveDropQueue`
//! parent-after-child teardown, OOM rollback, C-ABI entrypoints, and zero leaks.

use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, PoisonError};

use zed_rt::abi_resource::{
    INTERNAL_RESOURCE_TAG, RESOURCE_HEADER_FLAG, RtResourceStats, zed_rt_resource_acquire,
    zed_rt_resource_close, zed_rt_resource_is_closed, zed_rt_resource_on_error,
    zed_rt_resource_stats,
};
use zed_rt::resource::{FailureAtom, ManagedResource, ResourceSpec, ResourceTracker};
use zed_rt::{OwnedWord, RtContext, RtError, Word, builtin_atom, tag};

struct LogSpec;
struct CloseOnErrSpec;

struct SpyHandle {
    id: u64,
    events: Arc<Mutex<Vec<String>>>,
}

impl ResourceSpec<SpyHandle, (u64, Arc<Mutex<Vec<String>>>), ()> for LogSpec {
    const TYPE_NAME: &'static str = "SpyLog";
    const ON_ERROR_CLOSES: bool = false;

    fn init((id, events): (u64, Arc<Mutex<Vec<String>>>)) -> Result<SpyHandle, ()> {
        Ok(SpyHandle { id, events })
    }

    fn on_error(r: &SpyHandle, err: FailureAtom) {
        r.events
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(format!("err:{}:{}", r.id, err.code));
    }

    fn close(r: SpyHandle) {
        r.events
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(format!("close:{}", r.id));
    }
}

impl ResourceSpec<SpyHandle, (u64, Arc<Mutex<Vec<String>>>), ()> for CloseOnErrSpec {
    const TYPE_NAME: &'static str = "SpyCloseErr";
    const ON_ERROR_CLOSES: bool = true;

    fn init((id, events): (u64, Arc<Mutex<Vec<String>>>)) -> Result<SpyHandle, ()> {
        Ok(SpyHandle { id, events })
    }

    fn on_error(r: &SpyHandle, err: FailureAtom) {
        r.events
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(format!("close_err:{}:{}", r.id, err.code));
    }

    fn close(r: SpyHandle) {
        r.events
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .push(format!("close:{}", r.id));
    }
}

#[test]
fn perceus_resource_heap_owned_managed_order_and_oom() {
    let mut ctx = RtContext::new(64);
    assert_eq!(ctx.resource_stats(), RtResourceStats::default());
    assert!(ctx.resource_stats().is_conserved());
    ctx.heap.attach_resource_tracker(ResourceTracker::new());

    // Managed resources: non-closing on_error vs closing on_error + parent dependency order.
    let events = Arc::new(Mutex::new(Vec::new()));
    let m_parent = ManagedResource::acquire::<_, _, LogSpec>((1, Arc::clone(&events))).expect("p");
    let m_child =
        ManagedResource::acquire::<_, _, CloseOnErrSpec>((2, Arc::clone(&events))).expect("c");

    let parent_ow = ctx
        .heap
        .alloc_managed_resource_owned(10, &m_parent, None)
        .expect("parent ow");
    let child_ow = ctx
        .heap
        .alloc_managed_resource_owned(20, &m_child, Some(&parent_ow))
        .expect("child ow");
    assert!(!ctx.heap.resource_is_closed_owned(&parent_ow));
    assert!(!ctx.heap.resource_is_closed_owned(&child_ow));
    assert!(!ctx.resource_stats().is_conserved());
    // Exercises `Debug` on `RtResourceTable` and `RtResourceSlot`.
    let dbg_str = format!("{:?}", ctx.heap);
    assert!(dbg_str.contains("RtResourceSlot"));

    // Non-closing on_error notifies without closing; closing on_error notifies AND closes once.
    assert_eq!(ctx.heap.resource_on_error_owned(&parent_ow, 42), Ok(false));
    assert!(!ctx.heap.resource_is_closed_owned(&parent_ow));
    assert_eq!(ctx.heap.resource_on_error_owned(&child_ow, 99), Ok(true));
    assert!(ctx.heap.resource_is_closed_owned(&child_ow));
    // Second on_error on already-closed slot returns false immediately.
    assert_eq!(ctx.heap.resource_on_error_owned(&child_ow, 100), Ok(false));
    // Idempotent close on already-closed child returns false; explicit close on parent returns true.
    assert_eq!(ctx.heap.resource_close_owned(&child_ow), Ok(false));
    assert_eq!(ctx.heap.resource_close_owned(&parent_ow), Ok(true));
    assert_eq!(ctx.heap.resource_close_owned(&parent_ow), Ok(false));

    ctx.heap.release(child_ow).expect("rel child");
    ctx.heap.release(parent_ow).expect("rel parent");
    drop(m_child);
    drop(m_parent);
    assert!(ctx.resource_stats().is_conserved());
    assert_eq!(ctx.heap.live_objects(), 0);

    // Finalizer callback order via IntrusiveDropQueue: child finalizes strictly before parent!
    let order = Arc::new(Mutex::new(Vec::new()));
    let o1 = Arc::clone(&order);
    let p_ow = ctx
        .acquire_resource_with_finalizer(1, 101, None, false, move |v| {
            o1.lock().expect("l").push(v);
        })
        .expect("p_ow");
    let o2 = Arc::clone(&order);
    let c_ow = ctx
        .acquire_resource_with_finalizer(2, 202, Some(&p_ow), false, move |v| {
            o2.lock().expect("l").push(v);
        })
        .expect("c_ow");
    // Release our handle to parent first; child still retains parent.
    let p_raw = p_ow.as_raw_word();
    ctx.heap.release(p_ow).expect("rel parent");
    #[expect(
        unsafe_code,
        reason = "checking C-ABI is_closed on still-live retained parent"
    )]
    // SAFETY: `p_raw` is retained by `c_ow` (refcount == 1) on `ctx.heap`.
    let p_closed_before =
        unsafe { zed_rt_resource_is_closed(&raw const ctx, p_raw.tag(), p_raw.payload()) };
    assert_eq!(p_closed_before, 0);
    // Releasing child closes child (202) then parent (101) in IntrusiveDropQueue!
    ctx.heap.release(c_ow).expect("rel child");
    assert_eq!(*order.lock().expect("l"), vec![202, 101]);
    assert!(ctx.resource_stats().is_conserved());
    assert_eq!(ctx.heap.live_objects(), 0);

    // Non-resource AtomPayload drop exercises `finalize_dead_resource_ptr` early return,
    // and non-resource OwnedWords hit `resource_slot_ref` tag mismatch / error branches.
    let rope_ow = ctx
        .heap
        .alloc_rope_str_owned("not-a-resource-heap-rope")
        .expect("rope");
    let payload = OwnedWord::int(7);
    let user_atom = ctx
        .heap
        .alloc_atom_payload_owned(55, &payload)
        .expect("atom payload");
    assert!(matches!(
        ctx.heap.resource_close_owned(&rope_ow),
        Err(RtError::TagMismatch { .. })
    ));
    assert!(matches!(
        ctx.heap.resource_close_owned(&user_atom),
        Err(RtError::TagMismatch { .. })
    ));
    assert!(ctx.heap.resource_is_closed_owned(&OwnedWord::int(5)));
    assert!(ctx.heap.resource_is_closed_owned(&rope_ow));
    assert!(ctx.heap.resource_is_closed_owned(&user_atom));
    ctx.heap.release(rope_ow).expect("rel rope");
    ctx.heap.release(user_atom).expect("rel user_atom");
    assert_eq!(ctx.heap.live_objects(), 0);

    // Cross-heap OwnedWord must fail closed with RefCount heap-mismatch (zero safe-Rust UAF).
    let mut other_ctx = RtContext::new(64);
    let foreign_res = other_ctx
        .acquire_resource_with_finalizer(3, 303, None, false, |_| {})
        .expect("foreign res");
    assert!(matches!(
        ctx.heap.resource_close_owned(&foreign_res),
        Err(RtError::RefCount { .. })
    ));
    assert!(matches!(
        ctx.heap.resource_on_error_owned(&foreign_res, 1),
        Err(RtError::RefCount { .. })
    ));
    assert!(ctx.heap.resource_is_closed_owned(&foreign_res));
    assert!(matches!(
        ctx.acquire_resource_with_finalizer(4, 404, Some(&foreign_res), false, |_| {}),
        Err(RtError::RefCount { .. })
    ));
    let m_cross = ManagedResource::acquire::<_, _, LogSpec>((9, Arc::clone(&events))).expect("mc");
    assert!(matches!(
        ctx.heap
            .alloc_managed_resource_owned(30, &m_cross, Some(&foreign_res)),
        Err(RtError::RefCount { .. })
    ));
    other_ctx.heap.release(foreign_res).expect("rel foreign");
    drop(m_cross);
    assert_eq!(other_ctx.heap.live_objects(), 0);

    // OOM rollback during `alloc_perceus_resource_inner` closes slot cleanly and leaves 0 live objects.
    let mut oom_ctx = RtContext::with_limits(64, 16);
    let closed_oom = Arc::new(AtomicU64::new(0));
    let closed_oom_cb = Arc::clone(&closed_oom);
    let oom_res = oom_ctx.acquire_resource_with_finalizer(7, 777, None, false, move |v| {
        closed_oom_cb.store(v, Ordering::Relaxed);
    });
    assert!(matches!(oom_res, Err(RtError::OutOfMemory { .. })));
    assert_eq!(closed_oom.load(Ordering::Relaxed), 777);
    assert!(oom_ctx.resource_stats().is_conserved());
    assert_eq!(oom_ctx.heap.live_objects(), 0);
    assert_ne!(INTERNAL_RESOURCE_TAG, 0);
    assert_eq!(RESOURCE_HEADER_FLAG, 1);

    // Dropping an RtHeap with an open resource runs `RtResourceTable::drop` cleanup.
    let dropped_flag = Arc::new(AtomicU64::new(0));
    let dropped_cb = Arc::clone(&dropped_flag);
    {
        let mut scoped = RtContext::new(64);
        let _leaked_in_scope = scoped
            .acquire_resource_with_finalizer(9, 999, None, false, move |v| {
                dropped_cb.store(v, Ordering::Relaxed);
            })
            .expect("scoped res");
    }
    assert_eq!(dropped_flag.load(Ordering::Relaxed), 999);
}

#[test]
#[expect(unsafe_code, reason = "exercising C-ABI zed_rt_resource_* entrypoints")]
fn perceus_resource_cabi_entrypoints_and_negative_controls() {
    let mut ctx = RtContext::new(64);
    let ctx_p = &raw mut ctx;
    let null_m: *mut RtContext = std::ptr::null_mut();
    let null_c: *const RtContext = std::ptr::null();
    let u = Word::unit();

    // SAFETY: Null pointers are explicitly handled; non-null pointers/words belong to `ctx`.
    unsafe {
        // Null ctx checks on all 5 C-ABI entrypoints.
        assert_eq!(
            zed_rt_resource_acquire(null_m, 1, 1, u.tag(), u.payload(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_resource_close(null_m, u.tag(), u.payload()),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_resource_on_error(null_m, u.tag(), u.payload(), 7),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(zed_rt_resource_is_closed(null_c, u.tag(), u.payload()), 1);
        assert_eq!(zed_rt_resource_stats(null_c, 0), 0);

        // Error paths on non-resource words.
        assert_eq!(
            zed_rt_resource_close(ctx_p, u.tag(), u.payload()),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_resource_on_error(ctx_p, u.tag(), u.payload(), 1),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );

        // Acquire two resources (non-closing + closing on error) and query all stats indices.
        let r1 = zed_rt_resource_acquire(ctx_p, 1, 10, u.tag(), u.payload(), 0);
        let r2 = zed_rt_resource_acquire(ctx_p, 2, 20, r1.tag(), r1.payload(), 1);
        assert_eq!(zed_rt_resource_is_closed(ctx_p, r1.tag(), r1.payload()), 0);
        assert_eq!(zed_rt_resource_is_closed(ctx_p, r2.tag(), r2.payload()), 0);

        assert_eq!(
            zed_rt_resource_on_error(ctx_p, r1.tag(), r1.payload(), 11),
            Word::bool(false)
        );
        assert_eq!(
            zed_rt_resource_on_error(ctx_p, r2.tag(), r2.payload(), 22),
            Word::bool(true)
        );
        assert_eq!(zed_rt_resource_is_closed(ctx_p, r2.tag(), r2.payload()), 1);
        assert_eq!(
            zed_rt_resource_close(ctx_p, r2.tag(), r2.payload()),
            Word::bool(false)
        );
        assert_eq!(
            zed_rt_resource_close(ctx_p, r1.tag(), r1.payload()),
            Word::bool(true)
        );
        assert_eq!(zed_rt_resource_is_closed(ctx_p, r1.tag(), r1.payload()), 1);

        assert_eq!(zed_rt_resource_stats(ctx_p, 0), 2);
        assert_eq!(zed_rt_resource_stats(ctx_p, 1), 0);
        assert_eq!(zed_rt_resource_stats(ctx_p, 2), 2);
        assert_eq!(zed_rt_resource_stats(ctx_p, 3), 1);
        assert_eq!(zed_rt_resource_stats(ctx_p, 4), 2);
        assert_eq!(zed_rt_resource_stats(ctx_p, 99), 0);

        ctx.heap.dec_rc(r2).expect("dec r2");
        ctx.heap.dec_rc(r1).expect("dec r1");

        // Invalid null-heap parent pointer hits `header_inner(parent_dep)?` Err cleanly!
        let null_heap = Word::from_raw_parts(tag::HEAP_PTR, 0);
        assert_eq!(
            zed_rt_resource_acquire(ctx_p, 1, 1, null_heap.tag(), null_heap.payload(), 0),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );

        // OOM via C-ABI acquire returns ALLOC_FAILED.
        let mut tiny = RtContext::with_limits(64, 16);
        assert_eq!(
            zed_rt_resource_acquire(&raw mut tiny, 1, 1, u.tag(), u.payload(), 0),
            Word::atom(builtin_atom::ALLOC_FAILED)
        );
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}

#[test]
fn perceus_resource_acquire_release_cycles_reuse_single_slot_without_leaking() {
    let mut ctx = RtContext::default();
    for i in 0..10_000u64 {
        let res = ctx
            .acquire_resource_with_finalizer(7, i, None, false, |_payload| {})
            .expect("acquire resource");
        ctx.heap.release(res).expect("release resource");
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.allocated_resource_slots(), 1);
    let stats = ctx.resource_stats();
    assert_eq!(stats.init_count, 10_000);
    assert_eq!(stats.physical_close_count, 10_000);
    assert!(stats.is_conserved());
}
