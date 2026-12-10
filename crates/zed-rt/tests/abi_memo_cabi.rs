//! Direct C-ABI integration tests for `crates/zed-rt/src/abi_memo.rs` and
//! `abi_memo_par.rs` (`R5-02b/fact-cache`: `MemoArena`, `ConcurrentMemoArena`,
//! `MemoScopeStack`, `CryptoWipeOnDrop`, multi-threaded CAS lookup/insert, and
//! zero-leak `live_objects() == 0` teardown).

use std::sync::Arc;
use std::thread;

use zed_rt::abi::{
    MEMO_CUTOFF_ERROR, MEMO_CUTOFF_UNCHANGED, MEMO_CUTOFF_UPDATED, MEMO_STATUS_HIT,
    MEMO_STATUS_MISS, MEMO_STATUS_SKIP, zed_rt_concurrent_memo_free, zed_rt_concurrent_memo_insert,
    zed_rt_concurrent_memo_lookup, zed_rt_concurrent_memo_new, zed_rt_memo_arena_free,
    zed_rt_memo_arena_new, zed_rt_memo_arena_stats, zed_rt_memo_ctx_insert, zed_rt_memo_ctx_lookup,
    zed_rt_memo_cutoff_update, zed_rt_memo_insert, zed_rt_memo_lookup, zed_rt_memo_scope_enter,
    zed_rt_memo_scope_exit,
};
use zed_rt::{ConcurrentMemoArena, RtContext, Word, builtin_atom};

#[test]
fn abi_memo_sequential_cutoff_budget_and_crypto_wipe() {
    let mut ctx = RtContext::default();
    let ctx_p: *mut RtContext = &raw mut ctx;

    #[expect(unsafe_code, reason = "exercising standalone MemoArena C-ABI symbols")]
    // SAFETY: `ctx_p` and `arena` remain live and exclusively owned for the entire block.
    unsafe {
        let arena = zed_rt_memo_arena_new(4, 0, 1);
        assert!(!arena.is_null());

        let mut out = Word::unit();
        let neg_zero = [Word::f64(-0.0)];
        let pos_zero = [Word::f64(0.0)];

        // Bit-exact float keys: -0.0 and +0.0 remain distinct entries.
        assert_eq!(
            zed_rt_memo_lookup(ctx_p, arena, 7, neg_zero.as_ptr(), 1, &raw mut out),
            MEMO_STATUS_MISS
        );
        assert_eq!(
            zed_rt_memo_insert(ctx_p, arena, 7, neg_zero.as_ptr(), 1, Word::int(-1), 1),
            1
        );
        assert_eq!(
            zed_rt_memo_lookup(ctx_p, arena, 7, pos_zero.as_ptr(), 1, &raw mut out),
            MEMO_STATUS_MISS
        );
        assert_eq!(
            zed_rt_memo_insert(ctx_p, arena, 7, pos_zero.as_ptr(), 1, Word::int(1), 1),
            1
        );
        assert_eq!(
            zed_rt_memo_lookup(ctx_p, arena, 7, neg_zero.as_ptr(), 1, &raw mut out),
            MEMO_STATUS_HIT
        );
        assert_eq!(out, Word::int(-1));
        assert_eq!(
            zed_rt_memo_lookup(ctx_p, arena, 7, pos_zero.as_ptr(), 1, &raw mut out),
            MEMO_STATUS_HIT
        );
        assert_eq!(out, Word::int(1));

        // Heap-valued Adapton cutoff: Unchanged -> Updated -> zero leaks on teardown.
        let k_heap = [ctx.heap.alloc_rope_str("key-1").expect("key rope")];
        let v1 = ctx.heap.alloc_rope_str("val-1").expect("val1 rope");
        let v1_dup = ctx.heap.alloc_rope_str("val-1").expect("val1 dup");
        let v2 = ctx.heap.alloc_rope_str("val-2").expect("val2 rope");
        assert_eq!(
            zed_rt_memo_cutoff_update(ctx_p, arena, 7, k_heap.as_ptr(), 1, v1, 2),
            MEMO_CUTOFF_UPDATED
        );
        assert_eq!(
            zed_rt_memo_cutoff_update(ctx_p, arena, 7, k_heap.as_ptr(), 1, v1_dup, 3),
            MEMO_CUTOFF_UNCHANGED
        );
        assert_eq!(
            zed_rt_memo_cutoff_update(ctx_p, arena, 7, k_heap.as_ptr(), 1, v2, 4),
            MEMO_CUTOFF_UPDATED
        );
        assert_eq!(
            zed_rt_memo_lookup(ctx_p, arena, 7, k_heap.as_ptr(), 1, &raw mut out),
            MEMO_STATUS_HIT
        );
        assert_eq!(ctx.heap.rope_to_string(out).ok().as_deref(), Some("val-2"));
        let _ = ctx.heap.dec_rc(out);

        // Fourth entry fills max_entries == 4; fifth fails closed without leaking.
        let k4 = [Word::int(400)];
        let k5 = [Word::int(500)];
        let v5 = ctx.heap.alloc_rope_str("overflow").expect("overflow rope");
        assert_eq!(
            zed_rt_memo_insert(ctx_p, arena, 7, k4.as_ptr(), 1, Word::int(4), 5),
            1
        );
        assert_eq!(
            zed_rt_memo_insert(ctx_p, arena, 7, k5.as_ptr(), 1, v5, 5),
            0
        );
        assert_eq!(
            zed_rt_memo_cutoff_update(ctx_p, arena, 7, k5.as_ptr(), 1, v5, 5),
            MEMO_CUTOFF_ERROR
        );

        let (mut entries, mut hits, mut misses) = (0u64, 0u64, 0u64);
        assert_eq!(
            zed_rt_memo_arena_stats(arena, &raw mut entries, &raw mut hits, &raw mut misses),
            1
        );
        assert_eq!((entries, hits, misses), (4, 3, 2));

        for w in [k_heap[0], v1, v1_dup, v2, v5] {
            let _ = ctx.heap.dec_rc(w);
        }
        assert_eq!(zed_rt_memo_arena_free(ctx_p, arena), 4);
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}

#[test]
fn abi_memo_context_nested_scopes_and_closure_rejection() {
    let mut ctx = RtContext::default();
    let ctx_p: *mut RtContext = &raw mut ctx;
    let mut key = [0u8; 32];
    let mut out = Word::unit();

    #[expect(unsafe_code, reason = "exercising context-scoped memo C-ABI symbols")]
    // SAFETY: All pointers reference live stack/heap storage owned by this test.
    unsafe {
        let clo = ctx.heap.alloc_closure(0x2000, 1, &[]).expect("closure");
        zed_rt_memo_scope_enter(ctx_p);
        zed_rt_memo_scope_enter(ctx_p);
        assert_eq!(
            zed_rt_memo_ctx_lookup(ctx_p, 1, &raw const clo, 1, &raw mut key, &raw mut out),
            MEMO_STATUS_SKIP
        );
        let a = [Word::int(42)];
        assert_eq!(
            zed_rt_memo_ctx_lookup(ctx_p, 1, a.as_ptr(), 1, &raw mut key, &raw mut out),
            MEMO_STATUS_MISS
        );
        let s = ctx.heap.alloc_rope_str("answer").expect("answer");
        assert_eq!(zed_rt_memo_ctx_insert(ctx_p, &raw const key, s), 1);
        // Inner exit preserves cache for outer scope.
        assert_eq!(zed_rt_memo_scope_exit(ctx_p), 0);
        assert_eq!(
            zed_rt_memo_ctx_lookup(ctx_p, 1, a.as_ptr(), 1, &raw mut key, &raw mut out),
            MEMO_STATUS_HIT
        );
        assert_eq!(ctx.heap.rope_to_string(out).ok().as_deref(), Some("answer"));
        let _ = ctx.heap.dec_rc(out);
        let _ = ctx.heap.dec_rc(s);
        let _ = ctx.heap.dec_rc(clo);
        assert_eq!(zed_rt_memo_scope_exit(ctx_p), 1);
        assert_eq!(ctx.heap.live_objects(), 0);
    }
}

struct SyncArenaPtr(*const ConcurrentMemoArena);

#[expect(
    unsafe_code,
    reason = "ConcurrentMemoArena is Sync; raw pointer shares read-only access across scoped worker threads"
)]
// SAFETY: `ConcurrentMemoArena` is `Sync`, and the owning test joins all threads before freeing it.
unsafe impl Sync for SyncArenaPtr {}
#[expect(
    unsafe_code,
    reason = "ConcurrentMemoArena is Sync; raw pointer shares read-only access across scoped worker threads"
)]
// SAFETY: `ConcurrentMemoArena` is `Sync`, and the owning test joins all threads before freeing it.
unsafe impl Send for SyncArenaPtr {}

#[test]
fn abi_concurrent_memo_multithreaded_lookup_and_insert_zero_leaks() {
    let mut main_ctx = RtContext::default();
    let main_p: *mut RtContext = &raw mut main_ctx;

    #[expect(
        unsafe_code,
        reason = "exercising ConcurrentMemoArena C-ABI across threads"
    )]
    // SAFETY: `arena` outlives all spawned worker threads and is freed once after join.
    unsafe {
        let arena = zed_rt_concurrent_memo_new(0, 0, 1);
        assert!(!arena.is_null());

        // Pre-populate scalar entries via C-ABI.
        for k in 0i64..64 {
            let arg = [Word::int(k)];
            assert_eq!(
                zed_rt_concurrent_memo_insert(
                    main_p,
                    arena,
                    3,
                    arg.as_ptr(),
                    1,
                    Word::int(k * k),
                    1
                ),
                1
            );
        }

        // 4 concurrent threads hammering lock-free C-ABI lookups + scalar CAS inserts.
        let shared = Arc::new(SyncArenaPtr(arena));
        let mut handles = Vec::new();
        for tid in 0..4usize {
            let arena_ref = Arc::clone(&shared);
            handles.push(thread::spawn(move || {
                let mut local_ctx = RtContext::default();
                let local_p: *mut RtContext = &raw mut local_ctx;
                let mut out = Word::unit();
                for k in 0i64..64 {
                    let arg = [Word::int(k)];
                    let st = zed_rt_concurrent_memo_lookup(
                        local_p,
                        arena_ref.0,
                        3,
                        arg.as_ptr(),
                        1,
                        &raw mut out,
                    );
                    assert_eq!(st, MEMO_STATUS_HIT);
                    assert_eq!(out, Word::int(k * k));
                }
                let start = 64 + (tid as i64) * 16;
                for k in start..(start + 16) {
                    let arg = [Word::int(k)];
                    assert_eq!(
                        zed_rt_concurrent_memo_insert(
                            local_p,
                            arena_ref.0,
                            3,
                            arg.as_ptr(),
                            1,
                            Word::int(k * k),
                            2
                        ),
                        1
                    );
                    let st = zed_rt_concurrent_memo_lookup(
                        local_p,
                        arena_ref.0,
                        3,
                        arg.as_ptr(),
                        1,
                        &raw mut out,
                    );
                    assert_eq!(st, MEMO_STATUS_HIT);
                    assert_eq!(out, Word::int(k * k));
                }
                assert_eq!(local_ctx.heap.live_objects(), 0);
            }));
        }
        for h in handles {
            assert!(h.join().is_ok());
        }
        drop(shared);

        // Closure argument fails closed cleanly with TYPE_MISMATCH atom.
        let clo = main_ctx.heap.alloc_closure(0x3000, 1, &[]).expect("clo");
        let mut out = Word::unit();
        assert_eq!(
            zed_rt_concurrent_memo_lookup(main_p, arena, 3, &raw const clo, 1, &raw mut out),
            MEMO_STATUS_SKIP
        );
        assert_eq!(out, Word::atom(builtin_atom::TYPE_MISMATCH));
        let _ = main_ctx.heap.dec_rc(clo);

        let released = zed_rt_concurrent_memo_free(main_p, arena);
        assert_eq!(released, 128);
        assert_eq!(main_ctx.heap.live_objects(), 0);
    }
}
