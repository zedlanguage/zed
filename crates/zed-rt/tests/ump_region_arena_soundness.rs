//! Exhaustive soundness and poisoned-heap isolation tests for UMP-3B
//! scoped bump `RegionArena` (`crates/zed-rt/src/region_arena.rs`).

use std::ptr;

use zed_rt::abi::{
    zed_rt_arena_alloc_flat_i64, zed_rt_arena_alloc_tuple, zed_rt_arena_enter, zed_rt_arena_leave,
    zed_rt_arena_live_bytes, zed_rt_arena_reset_count,
};
use zed_rt::heap::region_arena::{
    ArenaMark, DEFAULT_ARENA_CHUNK_BYTES, RC_REGION_ARENA, REGION_ARENA_FLAG, RegionArena,
    is_region_arena_ptr,
};
use zed_rt::{ObjTag, RtContext, RtError, RtHeap, Word, builtin_atom};

#[test]
fn region_arena_nested_marks_chunk_growth_and_reuse() {
    let mut arena = RegionArena::default();
    assert_eq!(arena.live_bytes(), 0);
    assert_eq!(arena.live_objects(), 0);
    assert_eq!(arena.reset_count(), 0);
    assert_eq!(arena.depth(), 0);
    assert_eq!(arena.chunk_count(), 0);
    assert_eq!(DEFAULT_ARENA_CHUNK_BYTES, 64 * 1024);
    assert_ne!(RC_REGION_ARENA, 0);
    assert_ne!(REGION_ARENA_FLAG, 0);

    // Leave before any allocation (out-of-bounds chunk_idx fallback path).
    let empty_mark = arena.enter_region();
    assert_eq!(arena.depth(), 1);
    assert_eq!(arena.leave_region(empty_mark), (0, 0));
    assert_eq!(arena.depth(), 0);
    assert_eq!(arena.reset_count(), 1);

    // Small chunk size forces multi-chunk growth and subsequent reuse on reset.
    let mut small = RegionArena::with_chunk_bytes(128);
    let m0 = small.enter_region();
    let p0 = small.alloc_raw_header(ObjTag::Tuple, 2, 2, 40).unwrap();
    assert!(is_region_arena_ptr(p0));

    let m1 = small.enter_region();
    assert_eq!(small.depth(), 2);
    for _ in 0..8 {
        let p = small.alloc_raw_header(ObjTag::FlatI64, 4, 4, 56).unwrap();
        assert!(is_region_arena_ptr(p));
    }
    let chunks_after_growth = small.chunk_count();
    assert!(chunks_after_growth >= 3);
    assert_eq!(small.live_objects(), 9);

    // Inner O(1) teardown restores exact outer state without freeing chunks.
    let (freed_inner, bytes_inner) = small.leave_region(m1);
    assert_eq!(freed_inner, 8);
    assert_eq!(bytes_inner, 8 * 56);
    assert_eq!(small.live_objects(), 1);
    assert_eq!(small.live_bytes(), 40);
    assert_eq!(small.depth(), 1);

    // Re-allocating reuses existing chunks without growing chunk_count (and skips too-small chunks).
    let m2 = small.enter_region();
    for _ in 0..6 {
        let _ = small.alloc_raw_header(ObjTag::FlatI64, 4, 4, 56).unwrap();
    }
    assert_eq!(small.chunk_count(), chunks_after_growth);
    // Oversized allocation skips small retained chunks and allocates a dedicated large chunk.
    let _big = small
        .alloc_raw_header(ObjTag::FlatI64, 32, 32, 280)
        .unwrap();
    assert_eq!(small.chunk_count(), chunks_after_growth + 1);
    let _ = small.leave_region(m2);
    let (freed_outer, bytes_outer) = small.leave_region(m0);
    assert_eq!((freed_outer, bytes_outer), (1, 40));
    assert_eq!(small.live_objects(), 0);
    assert_eq!(small.live_bytes(), 0);

    // Token API edge cases: invalid token 0 or out-of-range returns None.
    assert!(small.leave_region_token(0).is_none());
    assert!(small.leave_region_token(99).is_none());
    let t1 = small.enter_region_token();
    assert_eq!(t1, 1);
    let _ = small.alloc_raw_header(ObjTag::Tuple, 0, 0, 24).unwrap();
    assert_eq!(small.leave_region_token(t1), Some((1, 24)));
}

#[test]
fn heap_region_arena_budget_oom_and_zero_leak_accounting() {
    // Tight memory limit fails closed on OOM and restores exact zero live objects/bytes on leave.
    let mut heap = RtHeap::with_memory_limit(192);
    assert_eq!(heap.arena_live_bytes(), 0);
    assert_eq!(heap.arena_live_objects(), 0);
    assert_eq!(heap.arena_reset_count(), 0);
    // Leaving when arena was never initialized is a clean no-op.
    heap.leave_region(ArenaMark::default());

    heap.set_arena_chunk_bytes(128);
    let mark = heap.enter_region();
    let _w0 = heap.alloc_arena_flat_i64(0).unwrap(); // 24 bytes
    let _w1 = heap.alloc_arena_flat_i64(4).unwrap(); // 56 bytes
    let _t0 = heap.alloc_arena_tuple(&[]).unwrap(); // 24 bytes
    let _t1 = heap
        .alloc_arena_tuple(&[Word::int(7), Word::int(11)])
        .unwrap(); // 40 bytes
    assert_eq!(heap.live_objects(), 4);
    assert_eq!(heap.arena_live_objects(), 4);
    assert_eq!(heap.stats().live_bytes, heap.arena_live_bytes());

    // Next allocation exceeds 192-byte limit and fails closed with OutOfMemory.
    let oom = heap.alloc_arena_flat_i64(16);
    assert!(matches!(oom, Err(RtError::OutOfMemory { .. })));

    // O(1) bulk teardown restores exact zero live objects & live bytes.
    heap.leave_region(mark);
    assert_eq!(heap.live_objects(), 0);
    assert_eq!(heap.stats().live_bytes, 0);
    assert_eq!(heap.arena_live_objects(), 0);
    assert_eq!(heap.arena_live_bytes(), 0);
    assert_eq!(heap.arena_reset_count(), 1);

    // Budget is fully freed; another region cycle succeeds cleanly.
    let m2 = heap.enter_region();
    assert!(heap.alloc_arena_flat_i64(8).is_ok());
    heap.leave_region(m2);
    assert_eq!(heap.live_objects(), 0);
    assert_eq!(heap.stats().live_bytes, 0);
}

#[test]
fn poisoned_heap_guard_catches_rogue_rc_ops_on_arena_objects() {
    let mut heap = RtHeap::new();
    let mark = heap.enter_region();
    let arena_arr = heap.alloc_arena_flat_i64(4).unwrap();
    let arena_tup = heap
        .alloc_arena_tuple(&[Word::int(1), Word::int(2)])
        .unwrap();

    // 1. Rogue dec_rc fails closed and increments unique_poison_trips.
    let before = heap.unique_poison_trips();
    #[expect(
        unsafe_code,
        reason = "testing poisoned-heap guard on rogue dec_rc of arena word"
    )]
    // SAFETY: `arena_arr` is a valid live pointer inside `heap`'s RegionArena.
    let dec_res = unsafe { heap.dec_rc(arena_arr) };
    assert!(matches!(dec_res, Err(RtError::RefCount { .. })));
    assert_eq!(heap.unique_poison_trips(), before + 1);

    // 2. Rogue drop_unique fails closed and increments unique_poison_trips.
    assert!(matches!(
        heap.drop_unique_inner(arena_tup),
        Err(RtError::RefCount { .. })
    ));
    assert_eq!(heap.unique_poison_trips(), before + 2);

    // 3. Rogue heap container holding an arena child trips the guard during iterative drop.
    #[expect(
        unsafe_code,
        reason = "constructing synthetic poisoned container holding arena word"
    )]
    // SAFETY: `arena_tup` is a live arena-allocated word for the duration of this test.
    let bad_holder = unsafe { heap.alloc_tuple_moving(&[arena_tup]) }.unwrap();
    #[expect(
        unsafe_code,
        reason = "testing poisoned-heap guard during iterative child drop"
    )]
    // SAFETY: `bad_holder` is a valid heap-allocated tuple owned by `heap`.
    let drop_holder = unsafe { heap.dec_rc(bad_holder) };
    assert!(matches!(drop_holder, Err(RtError::RefCount { .. })));
    assert_eq!(heap.unique_poison_trips(), before + 2);
    // 3b. Rogue inc_rc also fails closed and increments unique_poison_trips.
    #[expect(
        unsafe_code,
        reason = "testing poisoned-heap guard on rogue inc_rc of arena word"
    )]
    // SAFETY: `arena_arr` is a live arena-allocated word.
    let inc_res = unsafe { heap.inc_rc(arena_arr) };
    assert!(matches!(inc_res, Err(RtError::RefCount { .. })));
    assert_eq!(heap.unique_poison_trips(), before + 3);

    // 4. Clean O(1) region exit still succeeds and leaves exact zero arena objects.
    heap.leave_region(mark);
    assert_eq!(heap.arena_live_objects(), 0);
    assert_eq!(heap.arena_live_bytes(), 0);
}

#[test]
fn c_abi_region_arena_entrypoints_and_null_guards() {
    #[expect(unsafe_code, reason = "testing C-ABI null-context fail-closed guards")]
    // SAFETY: Null pointers are explicitly handled fail-closed by every C-ABI entrypoint.
    unsafe {
        assert_eq!(zed_rt_arena_enter(ptr::null_mut()), 0);
        zed_rt_arena_leave(ptr::null_mut(), 1);
        assert_eq!(
            zed_rt_arena_alloc_flat_i64(ptr::null_mut(), 4),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(
            zed_rt_arena_alloc_tuple(ptr::null_mut(), ptr::null(), 1),
            Word::atom(builtin_atom::TYPE_MISMATCH)
        );
        assert_eq!(zed_rt_arena_live_bytes(ptr::null()), 0);
        assert_eq!(zed_rt_arena_reset_count(ptr::null()), 0);
    }

    let mut ctx = RtContext::with_limits(64, 256);
    let ctx_ptr: *mut RtContext = &raw mut ctx;
    let elems = [Word::int(10), Word::int(20), Word::int(30)];

    #[expect(
        unsafe_code,
        reason = "exercising C-ABI RegionArena enter/alloc/query/leave lifecycle"
    )]
    // SAFETY: `ctx_ptr` is an exclusively borrowed live `RtContext`; `elems` has 3 valid words.
    unsafe {
        let m1 = zed_rt_arena_enter(ctx_ptr);
        assert_eq!(m1, 1);

        let arr = zed_rt_arena_alloc_flat_i64(ctx_ptr, 4);
        assert!(!arr.is_scalar());
        let tup = zed_rt_arena_alloc_tuple(ctx_ptr, elems.as_ptr(), elems.len());
        assert!(!tup.is_scalar());
        assert!(zed_rt_arena_live_bytes(ctx_ptr.cast_const()) > 0);

        // OOM via C-ABI returns an error atom rather than panicking.
        let oom_word = zed_rt_arena_alloc_flat_i64(ctx_ptr, 128);
        assert!(oom_word.is_scalar());
        let big = [Word::int(1); 40];
        let oom_tup = zed_rt_arena_alloc_tuple(ctx_ptr, big.as_ptr(), big.len());
        assert!(oom_tup.is_scalar());

        // Null elems with non-zero len fails closed with TYPE_MISMATCH.
        let bad_tup = zed_rt_arena_alloc_tuple(ctx_ptr, ptr::null(), 2);
        assert_eq!(bad_tup, Word::atom(builtin_atom::TYPE_MISMATCH));

        zed_rt_arena_leave(ctx_ptr, m1);
        assert_eq!(zed_rt_arena_live_bytes(ctx_ptr.cast_const()), 0);
        assert_eq!(zed_rt_arena_reset_count(ctx_ptr.cast_const()), 1);
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.stats().live_bytes, 0);
}
