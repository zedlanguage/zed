//! Coverage integration tests for `abi_memo.rs` and `abi_memo_par.rs`
//! covering context-scoped, standalone, and concurrent memo C-ABI entrypoints,
//! mixed scalar/heap hashing (`<= 8` and `> 8` args), unhashable closure and
//! null-pointer guards, early cutoff, capacity caps, and zero Perceus leaks.

use zed_rt::abi_memo::{
    MEMO_CUTOFF_ERROR, MEMO_CUTOFF_UNCHANGED, MEMO_CUTOFF_UPDATED, MEMO_STATUS_HIT,
    MEMO_STATUS_MISS, MEMO_STATUS_SKIP, zed_rt_concurrent_memo_free, zed_rt_concurrent_memo_insert,
    zed_rt_concurrent_memo_lookup, zed_rt_concurrent_memo_new, zed_rt_memo_arena_free,
    zed_rt_memo_arena_new, zed_rt_memo_arena_stats, zed_rt_memo_ctx_insert, zed_rt_memo_ctx_lookup,
    zed_rt_memo_cutoff_update, zed_rt_memo_insert, zed_rt_memo_lookup, zed_rt_memo_scope_enter,
    zed_rt_memo_scope_exit,
};
use zed_rt::{RtContext, Word, builtin_atom, tag};

#[test]
#[expect(
    unsafe_code,
    reason = "exercising abi_memo and abi_memo_par C-ABI entrypoints"
)]
fn abi_memo_and_concurrent_memo_full_matrix() {
    let mut ctx = RtContext::new(64);
    let cp = &raw mut ctx;
    let null_m: *mut RtContext = std::ptr::null_mut();
    let r = ctx.heap.alloc_rope_str("mixed-arg-heap-rope").expect("r");
    let r2 = ctx.heap.alloc_rope_str("value-v2-heap-rope").expect("r2");
    // SAFETY: No captured words (`&[]`), valid code pointer sentinel for hash-rejection test.
    let clo = unsafe { ctx.heap.alloc_closure(0x2000, 1, &[]) }.expect("clo");
    let mixed_args = [Word::int(7), r];
    let bad_args = [Word::int(7), clo];
    let ten_ok = [r; 10];
    let mut ten_bad = [r; 10];
    ten_bad[9] = clo;
    let mut key_buf = [0u8; 32];
    let mut out = Word::unit();

    // SAFETY: All non-null pointers and words are valid and exclusively owned by this test.
    unsafe {
        let null_heap = Word::from_raw_parts(tag::HEAP_PTR, 0);
        zed_rt_memo_scope_enter(null_m);
        assert_eq!(zed_rt_memo_scope_exit(null_m), 0);
        assert_eq!(
            zed_rt_memo_ctx_lookup(
                null_m,
                1,
                mixed_args.as_ptr(),
                2,
                &raw mut key_buf,
                &raw mut out
            ),
            MEMO_STATUS_SKIP
        );
        assert_eq!(
            zed_rt_memo_ctx_lookup(
                cp,
                1,
                mixed_args.as_ptr(),
                2,
                &raw mut key_buf,
                &raw mut out
            ),
            MEMO_STATUS_SKIP
        );
        assert_eq!(
            zed_rt_memo_ctx_insert(null_m, &raw const key_buf, Word::int(1)),
            0
        );
        assert_eq!(
            zed_rt_memo_ctx_insert(cp, &raw const key_buf, Word::int(1)),
            0
        );
        assert_eq!(zed_rt_memo_arena_free(cp, std::ptr::null_mut()), 0);
        assert_eq!(zed_rt_concurrent_memo_free(cp, std::ptr::null_mut()), 0);
        assert_eq!(
            zed_rt_memo_arena_stats(
                std::ptr::null(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
                std::ptr::null_mut(),
            ),
            0
        );
        assert_eq!(
            zed_rt_memo_lookup(
                null_m,
                std::ptr::null_mut(),
                1,
                mixed_args.as_ptr(),
                2,
                &raw mut out
            ),
            MEMO_STATUS_SKIP
        );
        assert_eq!(
            zed_rt_memo_insert(
                null_m,
                std::ptr::null_mut(),
                1,
                mixed_args.as_ptr(),
                2,
                Word::int(1),
                0
            ),
            0
        );
        assert_eq!(
            zed_rt_memo_cutoff_update(
                null_m,
                std::ptr::null_mut(),
                1,
                mixed_args.as_ptr(),
                2,
                Word::int(1),
                0
            ),
            MEMO_CUTOFF_ERROR
        );
        assert_eq!(
            zed_rt_concurrent_memo_lookup(
                std::ptr::null(),
                std::ptr::null(),
                1,
                mixed_args.as_ptr(),
                2,
                &raw mut out
            ),
            MEMO_STATUS_SKIP
        );
        assert_eq!(
            zed_rt_concurrent_memo_insert(
                null_m,
                std::ptr::null(),
                1,
                mixed_args.as_ptr(),
                2,
                Word::int(1),
                0
            ),
            0
        );

        zed_rt_memo_scope_enter(cp);
        assert_eq!(
            zed_rt_memo_ctx_lookup(
                cp,
                1,
                mixed_args.as_ptr(),
                2,
                std::ptr::null_mut(),
                &raw mut out
            ),
            MEMO_STATUS_SKIP
        );
        assert_eq!(
            zed_rt_memo_ctx_lookup(
                cp,
                1,
                mixed_args.as_ptr(),
                2,
                &raw mut key_buf,
                std::ptr::null_mut()
            ),
            MEMO_STATUS_SKIP
        );
        assert_eq!(
            zed_rt_memo_ctx_lookup(cp, 1, bad_args.as_ptr(), 2, &raw mut key_buf, &raw mut out),
            MEMO_STATUS_SKIP
        );
        assert_eq!(
            zed_rt_memo_ctx_lookup(cp, 1, ten_bad.as_ptr(), 10, &raw mut key_buf, &raw mut out),
            MEMO_STATUS_SKIP
        );
        assert_eq!(
            zed_rt_memo_ctx_insert(cp, std::ptr::null(), Word::int(1)),
            0
        );
        assert_eq!(
            zed_rt_memo_ctx_lookup(cp, 1, ten_ok.as_ptr(), 10, &raw mut key_buf, &raw mut out),
            MEMO_STATUS_MISS
        );
        assert_eq!(zed_rt_memo_ctx_insert(cp, &raw const key_buf, r), 1);
        assert_eq!(
            zed_rt_memo_ctx_insert(cp, &raw const key_buf, Word::int(1234)),
            1
        );
        assert_eq!(
            zed_rt_memo_ctx_lookup(cp, 1, ten_ok.as_ptr(), 10, &raw mut key_buf, &raw mut out),
            MEMO_STATUS_HIT
        );
        assert_eq!(out, Word::int(1234));
        assert_eq!(zed_rt_memo_scope_exit(cp), 1);

        let arena = zed_rt_memo_arena_new(1, 4096, 1);
        assert_eq!(
            zed_rt_memo_lookup(cp, arena, 1, mixed_args.as_ptr(), 2, std::ptr::null_mut()),
            MEMO_STATUS_SKIP
        );
        assert_eq!(
            zed_rt_memo_lookup(cp, arena, 1, &raw const null_heap, 1, &raw mut out),
            MEMO_STATUS_SKIP
        );
        assert_eq!(
            zed_rt_memo_lookup(cp, arena, 1, bad_args.as_ptr(), 2, &raw mut out),
            MEMO_STATUS_SKIP
        );
        assert_eq!(
            zed_rt_memo_lookup(cp, arena, 1, mixed_args.as_ptr(), 2, &raw mut out),
            MEMO_STATUS_MISS
        );
        assert_eq!(
            zed_rt_memo_insert(cp, arena, 1, bad_args.as_ptr(), 2, Word::int(1), 0),
            0
        );
        assert_eq!(
            zed_rt_memo_insert(cp, arena, 1, mixed_args.as_ptr(), 2, r, 1),
            1
        );
        assert_eq!(
            zed_rt_memo_insert(cp, arena, 1, mixed_args.as_ptr(), 2, r2, 1),
            1
        );
        assert_eq!(
            zed_rt_memo_lookup(cp, arena, 1, mixed_args.as_ptr(), 2, &raw mut out),
            MEMO_STATUS_HIT
        );
        ctx.heap.dec_rc(out).expect("dec out");
        // Cross-heap lookup returns HeapMismatch (`MEMO_STATUS_SKIP` + CONTRACT_MISMATCH atom).
        let mut other_ctx = RtContext::new(64);
        let other_r = other_ctx
            .heap
            .alloc_rope_str("mixed-arg-heap-rope")
            .expect("or");
        let other_args = [Word::int(7), other_r];
        assert_eq!(
            zed_rt_memo_lookup(
                &raw mut other_ctx,
                arena,
                1,
                other_args.as_ptr(),
                2,
                &raw mut out
            ),
            MEMO_STATUS_SKIP
        );
        assert_eq!(out, Word::atom(builtin_atom::CONTRACT_MISMATCH));
        other_ctx.heap.dec_rc(other_r).expect("dec or");
        assert_eq!(other_ctx.heap.live_objects(), 0);
        let k2 = [Word::int(999)];
        assert_eq!(zed_rt_memo_insert(cp, arena, 1, k2.as_ptr(), 1, r, 1), 0);
        assert_eq!(
            zed_rt_memo_cutoff_update(cp, arena, 1, bad_args.as_ptr(), 2, Word::int(1), 0),
            MEMO_CUTOFF_ERROR
        );
        assert_eq!(
            zed_rt_memo_cutoff_update(cp, arena, 1, mixed_args.as_ptr(), 2, null_heap, 1),
            MEMO_CUTOFF_ERROR
        );
        assert_eq!(
            zed_rt_memo_cutoff_update(cp, arena, 1, mixed_args.as_ptr(), 2, r2, 2),
            MEMO_CUTOFF_UNCHANGED
        );
        assert_eq!(
            zed_rt_memo_cutoff_update(cp, arena, 1, mixed_args.as_ptr(), 2, Word::int(55), 3),
            MEMO_CUTOFF_UPDATED
        );
        assert_eq!(
            zed_rt_memo_cutoff_update(cp, arena, 1, k2.as_ptr(), 1, r, 4),
            MEMO_CUTOFF_ERROR
        );
        let (mut e, mut h, mut m) = (0u64, 0u64, 0u64);
        assert_eq!(
            zed_rt_memo_arena_stats(arena, &raw mut e, &raw mut h, &raw mut m),
            1
        );
        assert_eq!(
            zed_rt_memo_arena_stats(
                arena,
                std::ptr::null_mut(),
                std::ptr::null_mut(),
                std::ptr::null_mut()
            ),
            1
        );
        assert_eq!(zed_rt_memo_arena_free(cp, arena), 1);
        assert_eq!(
            zed_rt_memo_arena_free(null_m, zed_rt_memo_arena_new(0, 0, 1)),
            0
        );

        let carena = zed_rt_concurrent_memo_new(1, 4096, 1);
        assert_eq!(
            zed_rt_concurrent_memo_lookup(
                cp,
                carena,
                1,
                mixed_args.as_ptr(),
                2,
                std::ptr::null_mut()
            ),
            MEMO_STATUS_SKIP
        );
        assert_eq!(
            zed_rt_concurrent_memo_lookup(cp, carena, 1, bad_args.as_ptr(), 2, &raw mut out),
            MEMO_STATUS_SKIP
        );
        assert_eq!(out, Word::atom(builtin_atom::TYPE_MISMATCH));
        assert_eq!(
            zed_rt_concurrent_memo_lookup(cp, carena, 1, mixed_args.as_ptr(), 2, &raw mut out),
            MEMO_STATUS_MISS
        );
        assert_eq!(
            zed_rt_concurrent_memo_insert(cp, carena, 1, bad_args.as_ptr(), 2, Word::int(1), 0),
            0
        );
        assert_eq!(
            zed_rt_concurrent_memo_insert(cp, carena, 1, mixed_args.as_ptr(), 2, null_heap, 0),
            0
        );
        assert_eq!(
            zed_rt_concurrent_memo_insert(cp, carena, 1, mixed_args.as_ptr(), 2, clo, 0),
            0
        );
        assert_eq!(
            zed_rt_concurrent_memo_insert(cp, carena, 1, mixed_args.as_ptr(), 2, Word::int(77), 1),
            1
        );
        assert_eq!(
            zed_rt_concurrent_memo_insert(cp, carena, 1, mixed_args.as_ptr(), 2, Word::int(77), 2),
            1
        );
        assert_eq!(
            zed_rt_concurrent_memo_lookup(cp, carena, 1, mixed_args.as_ptr(), 2, &raw mut out),
            MEMO_STATUS_HIT
        );
        assert_eq!(out, Word::int(77));
        assert_eq!(
            zed_rt_concurrent_memo_insert(cp, carena, 1, k2.as_ptr(), 1, r, 2),
            0
        );
        assert_eq!(zed_rt_concurrent_memo_free(cp, carena), 1);
        assert_eq!(
            zed_rt_concurrent_memo_free(null_m, zed_rt_concurrent_memo_new(0, 0, 0)),
            0
        );

        ctx.heap.dec_rc(r).expect("dec r");
        ctx.heap.dec_rc(r2).expect("dec r2");
        ctx.heap.dec_rc(clo).expect("dec clo");
    }
    assert_eq!(ctx.heap.live_objects(), 0);
}
