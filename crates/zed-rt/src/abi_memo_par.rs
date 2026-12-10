//! C-ABI (`extern "C"`) runtime entrypoints for thread-safe CAS-growing
//! [`ConcurrentMemoArena`] (`ConcurrentHashGrow`, `R5-02b/fact-cache`, `design/05-05 §4.2`).

use crate::abi::{ctx_mut, ctx_ref, slice_from_raw};
use crate::abi_memo::{
    MEMO_STATUS_HIT, MEMO_STATUS_MISS, MEMO_STATUS_SKIP, hash_memo_call_key, make_limits,
    make_policy, retain_raw_to_owned,
};
use crate::memo::{ConcurrentMemoArena, FactHasher, MemoError, PromotedWord};
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

/// Allocates a thread-safe CAS-growing [`ConcurrentMemoArena`] (`0` limit = unbounded;
/// `crypto_wipe != 0` enables [`crate::ArenaPolicy::CryptoWipeOnDrop`]).
#[expect(
    unsafe_code,
    reason = "exporting unmangled C-ABI ConcurrentMemoArena constructor"
)]
#[unsafe(no_mangle)]
pub extern "C" fn zed_rt_concurrent_memo_new(
    max_entries: usize,
    max_bytes: usize,
    crypto_wipe: u8,
) -> *mut ConcurrentMemoArena {
    let arena = ConcurrentMemoArena::with_config(
        make_limits(max_entries, max_bytes),
        make_policy(crypto_wipe),
    );
    Box::into_raw(Box::new(arena))
}

/// Releases all committed & retired [`PromotedWord`]s in `arena` onto `ctx.heap`
/// and frees `arena`. Returns released count or `u64::MAX` on error.
///
/// # Safety
/// `arena` must be null or an exclusively owned pointer returned by
/// [`zed_rt_concurrent_memo_new`] freed at most once after all worker threads
/// have stopped accessing it; `ctx` must be null or exclusively borrowed.
#[expect(
    unsafe_code,
    reason = "reclaiming heap-allocated ConcurrentMemoArena across C-ABI"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_concurrent_memo_free(
    ctx: *mut RtContext,
    arena: *mut ConcurrentMemoArena,
) -> u64 {
    if arena.is_null() {
        return 0;
    }
    // SAFETY: Caller transferred exclusive ownership of `arena` after joining workers.
    let mut boxed = unsafe { Box::from_raw(arena) };
    // SAFETY: Forwarded to `ctx_mut` under caller's exclusive context contract.
    if let Some(c) = unsafe { ctx_mut(ctx) } {
        return boxed
            .release_all(&mut c.heap)
            .map_or(u64::MAX, |n| u64::try_from(n).unwrap_or(u64::MAX));
    }
    0
}

/// Lock-free read lookup on a shared [`ConcurrentMemoArena`], atomically
/// retaining any hit heap object on `ctx.heap` and writing it to `out_val`.
///
/// # Safety
/// `ctx` and `arena` must be null or valid shared live pointers; `(args_ptr, args_len)`
/// must reference live `Word`s; `out_val` must be writable when non-null.
#[expect(unsafe_code, reason = "C-ABI ConcurrentMemoArena lock-free lookup")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_concurrent_memo_lookup(
    ctx: *const RtContext,
    arena: *const ConcurrentMemoArena,
    fn_id: u64,
    args_ptr: *const Word,
    args_len: usize,
    out_val: *mut Word,
) -> u8 {
    // SAFETY: Caller guarantees valid shared references for `ctx`, `arena`, and `args`.
    let (Some(c), Some(a), Some(args)) =
        (unsafe { ctx_ref(ctx) }, unsafe { arena.as_ref() }, unsafe {
            slice_from_raw(args_ptr, args_len)
        })
    else {
        return MEMO_STATUS_SKIP;
    };
    if out_val.is_null() {
        return MEMO_STATUS_SKIP;
    }
    let key = match hash_memo_call_key(&c.heap, fn_id, args) {
        Ok(k) => k,
        Err(err) => {
            // SAFETY: `out_val` is non-null and writable per caller contract.
            unsafe { out_val.write(Word::atom(err.builtin_atom_id())) };
            return MEMO_STATUS_SKIP;
        }
    };
    let Some(hit) = a.get(key) else {
        return MEMO_STATUS_MISS;
    };
    if c.heap.inc_rc_atomic_inner(hit.word).is_err() {
        // SAFETY: `out_val` is non-null and writable per caller contract.
        unsafe { out_val.write(Word::atom(builtin_atom::CONTRACT_MISMATCH)) };
        return MEMO_STATUS_SKIP;
    }
    // SAFETY: `out_val` is non-null and writable per caller contract.
    unsafe { out_val.write(hit.word) };
    MEMO_STATUS_HIT
}

/// Promotes `val` to atomic RC and inserts (or retires duplicate race) into
/// `arena` under `(fn_id, args[0..args_len])`. Returns `1` on success, `0` on error.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `arena` must be null or a valid
/// shared live [`ConcurrentMemoArena`]; `(args_ptr, args_len)` and `val` must be live.
#[expect(
    unsafe_code,
    reason = "C-ABI ConcurrentMemoArena CAS insert entrypoint"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_concurrent_memo_insert(
    ctx: *mut RtContext,
    arena: *const ConcurrentMemoArena,
    fn_id: u64,
    args_ptr: *const Word,
    args_len: usize,
    val: Word,
    epoch: u64,
) -> u8 {
    // SAFETY: Caller guarantees exclusive `ctx`, shared `arena`, and valid `args`.
    let (Some(c), Some(a), Some(args)) =
        (unsafe { ctx_mut(ctx) }, unsafe { arena.as_ref() }, unsafe {
            slice_from_raw(args_ptr, args_len)
        })
    else {
        return 0;
    };
    let Ok(key) = hash_memo_call_key(&c.heap, fn_id, args) else {
        return 0;
    };
    let Ok(owned) = retain_raw_to_owned(&mut c.heap, val) else {
        return 0;
    };
    let val_digest = match owned
        .as_ref(&c.heap)
        .map_err(MemoError::Heap)
        .and_then(|r| FactHasher::hash_word(&c.heap, r))
    {
        Ok(d) => d,
        Err(_) => {
            let _ = c.heap.release(owned);
            return 0;
        }
    };
    let promoted = match PromotedWord::promote(&mut c.heap, owned) {
        Ok(p) => p,
        Err((returned, _)) => {
            let _ = c.heap.release(returned);
            return 0;
        }
    };
    match a.insert_or_retire(key, promoted, val_digest, epoch) {
        Ok(_) => 1,
        Err((returned, _)) => {
            let _ = returned.release(&mut c.heap);
            0
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::abi_memo::{
        MEMO_CUTOFF_ERROR, MEMO_CUTOFF_UNCHANGED, MEMO_CUTOFF_UPDATED, zed_rt_memo_arena_free,
        zed_rt_memo_arena_new, zed_rt_memo_arena_stats, zed_rt_memo_ctx_insert,
        zed_rt_memo_ctx_lookup, zed_rt_memo_cutoff_update, zed_rt_memo_insert, zed_rt_memo_lookup,
        zed_rt_memo_scope_enter, zed_rt_memo_scope_exit,
    };

    #[test]
    fn abi_memo_full_lifecycle_and_negative_controls() {
        let mut ctx = RtContext::default();
        let ctx_p: *mut RtContext = &raw mut ctx;
        let args = [Word::int(7), Word::int(11)];
        let mut key_buf = [0u8; 32];
        let mut out = Word::unit();

        #[expect(
            unsafe_code,
            reason = "unit testing C-ABI memo symbols on live context"
        )]
        // SAFETY: All pointers are live stack/heap allocations owned by this test.
        unsafe {
            // Null & inactive controls fail closed with zero leaks.
            assert_eq!(
                zed_rt_memo_ctx_lookup(ctx_p, 1, args.as_ptr(), 2, &raw mut key_buf, &raw mut out),
                MEMO_STATUS_SKIP
            );
            assert_eq!(
                zed_rt_memo_ctx_insert(ctx_p, &raw const key_buf, Word::int(9)),
                0
            );
            assert_eq!(
                zed_rt_memo_ctx_insert(std::ptr::null_mut(), &raw const key_buf, Word::int(9)),
                0
            );
            zed_rt_memo_scope_enter(std::ptr::null_mut());
            assert_eq!(zed_rt_memo_scope_exit(std::ptr::null_mut()), 0);
            assert_eq!(zed_rt_memo_arena_free(ctx_p, std::ptr::null_mut()), 0);
            assert_eq!(zed_rt_concurrent_memo_free(ctx_p, std::ptr::null_mut()), 0);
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
                    std::ptr::null_mut(),
                    std::ptr::null_mut(),
                    1,
                    args.as_ptr(),
                    2,
                    &raw mut out,
                ),
                MEMO_STATUS_SKIP
            );
            assert_eq!(
                zed_rt_memo_insert(
                    std::ptr::null_mut(),
                    std::ptr::null_mut(),
                    1,
                    args.as_ptr(),
                    2,
                    Word::int(1),
                    0,
                ),
                0
            );
            assert_eq!(
                zed_rt_memo_cutoff_update(
                    std::ptr::null_mut(),
                    std::ptr::null_mut(),
                    1,
                    args.as_ptr(),
                    2,
                    Word::int(1),
                    0,
                ),
                MEMO_CUTOFF_ERROR
            );
            assert_eq!(
                zed_rt_concurrent_memo_lookup(
                    std::ptr::null(),
                    std::ptr::null(),
                    1,
                    args.as_ptr(),
                    2,
                    &raw mut out,
                ),
                MEMO_STATUS_SKIP
            );
            assert_eq!(
                zed_rt_concurrent_memo_insert(
                    std::ptr::null_mut(),
                    std::ptr::null(),
                    1,
                    args.as_ptr(),
                    2,
                    Word::int(1),
                    0,
                ),
                0
            );

            // Context-scoped lifecycle with >8 heap args + heap return -> 0 leaks.
            zed_rt_memo_scope_enter(ctx_p);
            let mut ten_args = Vec::with_capacity(10);
            for i in 0..10 {
                ten_args.push(ctx.heap.alloc_rope_str(&format!("arg-{i}")).expect("arg"));
            }
            assert_eq!(
                zed_rt_memo_ctx_lookup(
                    ctx_p,
                    2,
                    ten_args.as_ptr(),
                    ten_args.len(),
                    &raw mut key_buf,
                    &raw mut out,
                ),
                MEMO_STATUS_MISS
            );
            let s = ctx.heap.alloc_rope_str("hello-memo").expect("rope");
            assert_eq!(zed_rt_memo_ctx_insert(ctx_p, &raw const key_buf, s), 1);
            assert_eq!(
                zed_rt_memo_ctx_lookup(
                    ctx_p,
                    2,
                    ten_args.as_ptr(),
                    ten_args.len(),
                    &raw mut key_buf,
                    &raw mut out,
                ),
                MEMO_STATUS_HIT
            );
            let _ = ctx.heap.dec_rc(s);
            let _ = ctx.heap.dec_rc(out);
            for w in ten_args {
                let _ = ctx.heap.dec_rc(w);
            }
            assert_eq!(zed_rt_memo_scope_exit(ctx_p), 1);
            assert_eq!(ctx.heap.live_objects(), 0);

            // Standalone MemoArena: insert, hit, replace, cutoff, closure reject, budget cap, wipe.
            let arena = zed_rt_memo_arena_new(1, 0, 1);
            let r1 = ctx.heap.alloc_rope_str("v1").expect("r1");
            let r2 = ctx.heap.alloc_rope_str("v2").expect("r2");
            let clo = ctx.heap.alloc_closure(0x1000, 1, &[]).expect("clo");
            assert_eq!(
                zed_rt_memo_lookup(ctx_p, arena, 5, &raw const clo, 1, &raw mut out),
                MEMO_STATUS_SKIP
            );
            assert_eq!(out, Word::atom(builtin_atom::TYPE_MISMATCH));
            assert_eq!(
                zed_rt_memo_insert(ctx_p, arena, 5, args.as_ptr(), 2, clo, 1),
                0
            );
            assert_eq!(
                zed_rt_memo_lookup(ctx_p, arena, 5, args.as_ptr(), 2, &raw mut out),
                MEMO_STATUS_MISS
            );
            assert_eq!(
                zed_rt_memo_insert(ctx_p, arena, 5, args.as_ptr(), 2, r1, 1),
                1
            );
            assert_eq!(
                zed_rt_memo_insert(ctx_p, arena, 5, args.as_ptr(), 2, r1, 1),
                1
            );
            // Second distinct key hits max_entries == 1 without leaking r2!
            let args2 = [Word::int(99)];
            assert_eq!(
                zed_rt_memo_insert(ctx_p, arena, 5, args2.as_ptr(), 1, r2, 1),
                0
            );
            assert_eq!(
                zed_rt_memo_lookup(ctx_p, arena, 5, args.as_ptr(), 2, &raw mut out),
                MEMO_STATUS_HIT
            );
            let _ = ctx.heap.dec_rc(out);
            assert_eq!(
                zed_rt_memo_cutoff_update(ctx_p, arena, 5, args.as_ptr(), 2, r1, 2),
                MEMO_CUTOFF_UNCHANGED
            );
            assert_eq!(
                zed_rt_memo_cutoff_update(ctx_p, arena, 5, args.as_ptr(), 2, r2, 3),
                MEMO_CUTOFF_UPDATED
            );
            let (mut e, mut h, mut m) = (0u64, 0u64, 0u64);
            assert_eq!(
                zed_rt_memo_arena_stats(arena, &raw mut e, &raw mut h, &raw mut m),
                1
            );
            assert_eq!((e, h, m), (1, 1, 1));
            let _ = ctx.heap.dec_rc(r1);
            let _ = ctx.heap.dec_rc(r2);
            let _ = ctx.heap.dec_rc(clo);
            assert_eq!(zed_rt_memo_arena_free(ctx_p, arena), 1);
            assert_eq!(ctx.heap.live_objects(), 0);

            // ConcurrentMemoArena C-ABI round-trip + duplicate insert retire + null-ctx free.
            let carena = zed_rt_concurrent_memo_new(16, 65_536, 0);
            let r3 = ctx.heap.alloc_rope_str("shared-val").expect("r3");
            assert_eq!(
                zed_rt_concurrent_memo_lookup(ctx_p, carena, 9, args.as_ptr(), 2, &raw mut out),
                MEMO_STATUS_MISS
            );
            assert_eq!(
                zed_rt_concurrent_memo_insert(ctx_p, carena, 9, args.as_ptr(), 2, r3, 1),
                1
            );
            assert_eq!(
                zed_rt_concurrent_memo_insert(ctx_p, carena, 9, args.as_ptr(), 2, r3, 2),
                1
            );
            assert_eq!(
                zed_rt_concurrent_memo_lookup(ctx_p, carena, 9, args.as_ptr(), 2, &raw mut out),
                MEMO_STATUS_HIT
            );
            let _ = ctx.heap.dec_rc_atomic_inner(r3);
            let _ = ctx.heap.dec_rc_atomic_inner(out);
            assert_eq!(zed_rt_concurrent_memo_free(ctx_p, carena), 1);
            assert_eq!(ctx.heap.live_objects(), 0);

            let empty_a = zed_rt_memo_arena_new(0, 0, 1);
            assert_eq!(zed_rt_memo_arena_free(std::ptr::null_mut(), empty_a), 0);
            let empty_c = zed_rt_concurrent_memo_new(0, 0, 1);
            assert_eq!(
                zed_rt_concurrent_memo_free(std::ptr::null_mut(), empty_c),
                0
            );
        }
    }
}
