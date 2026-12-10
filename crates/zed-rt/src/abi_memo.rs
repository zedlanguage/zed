//! C-ABI (`extern "C"`) runtime entrypoints for `@memoized` and `@memoizationArena`
//! (`MemoArena` and `ConcurrentMemoArena`, `R5-02b/fact-cache`, `design/05-05 §4`).
//!
//! All `unsafe` blocks are strictly confined to validating incoming C-ABI
//! pointers and delegating immediately to 100% safe [`MemoArena`],
//! [`crate::ConcurrentMemoArena`], and [`FactHasher`] operations.

use std::marker::PhantomData;

use crate::abi::{ctx_mut, slice_from_raw};
use crate::heap::RtHeap;
use crate::memo::{
    ArenaPolicy, CutoffResult, FactAddr, FactDomain, FactHasher, MemoArena, MemoError, MemoLimits,
};
use crate::owned::{OwnedWord, WordRef};
use crate::stack::RtContext;
use crate::word::Word;

pub use crate::abi_memo_par::{
    zed_rt_concurrent_memo_free, zed_rt_concurrent_memo_insert, zed_rt_concurrent_memo_lookup,
    zed_rt_concurrent_memo_new,
};

/// Lookup status returned on cache miss (key slot populated for insert).
pub const MEMO_STATUS_MISS: u8 = 0;
/// Lookup status returned on cache hit (`out_val` populated with retained [`Word`]).
pub const MEMO_STATUS_HIT: u8 = 1;
/// Lookup status returned when caching is inactive or arguments are unhashable.
pub const MEMO_STATUS_SKIP: u8 = 2;

/// Cutoff status returned on error.
pub const MEMO_CUTOFF_ERROR: u8 = 0;
/// Cutoff status returned when cached value was inserted or changed.
pub const MEMO_CUTOFF_UPDATED: u8 = 1;
/// Cutoff status returned when recomputed value matched prior cached value.
pub const MEMO_CUTOFF_UNCHANGED: u8 = 2;

const INLINE_ARG_REFS: usize = 8;

pub(crate) fn make_limits(max_entries: usize, max_bytes: usize) -> MemoLimits {
    let mut lim = MemoLimits::unbounded();
    if max_entries > 0 {
        lim = lim.with_max_entries(max_entries);
    }
    if max_bytes > 0 {
        lim = lim.with_max_bytes(max_bytes);
    }
    lim
}

pub(crate) const fn make_policy(crypto_wipe: u8) -> ArenaPolicy {
    if crypto_wipe != 0 {
        ArenaPolicy::CryptoWipeOnDrop
    } else {
        ArenaPolicy::Standard
    }
}

fn word_ref_checked<'a>(heap: &'a RtHeap, word: Word) -> Result<WordRef<'a>, MemoError> {
    if word.is_scalar() {
        return Ok(WordRef {
            word,
            heap_id: 0,
            _heap: PhantomData,
        });
    }
    heap.header_inner(word)?;
    Ok(WordRef {
        word,
        heap_id: heap.heap_id(),
        _heap: PhantomData,
    })
}

/// Computes a framed BLAKE3 [`FactAddr`] for `(fn_id, args)` using zero heap
/// allocation for all scalar arguments and up to [`INLINE_ARG_REFS`] heap args.
pub(crate) fn hash_memo_call_key(
    heap: &RtHeap,
    fn_id: u64,
    args: &[Word],
) -> Result<FactAddr, MemoError> {
    let mut fn_h = FactHasher::new(FactDomain::FactAddr);
    fn_h.write_u64(fn_id);
    let ctx_id = FactHasher::factor_context(heap, fn_h.finish(), &[])?;
    if args.iter().all(|w| w.is_scalar()) {
        return FactHasher::factored_key_scalars(ctx_id, args);
    }
    if args.len() <= INLINE_ARG_REFS {
        let mut refs = [WordRef {
            word: Word::unit(),
            heap_id: 0,
            _heap: PhantomData,
        }; INLINE_ARG_REFS];
        for (slot, &arg) in refs.iter_mut().zip(args.iter()) {
            *slot = word_ref_checked(heap, arg)?;
        }
        return FactHasher::factored_key(heap, ctx_id, &refs[..args.len()]);
    }
    let mut refs = Vec::with_capacity(args.len());
    for &arg in args {
        refs.push(word_ref_checked(heap, arg)?);
    }
    FactHasher::factored_key(heap, ctx_id, &refs)
}

pub(crate) fn retain_raw_to_owned(heap: &mut RtHeap, val: Word) -> Result<OwnedWord, MemoError> {
    if val.is_scalar() {
        return Ok(OwnedWord::from_scalar(val)?);
    }
    heap.inc_rc_inner(val)?;
    #[expect(
        unsafe_code,
        reason = "inc_rc_inner succeeded on a live heap word owned by this RtHeap"
    )]
    // SAFETY: `heap.inc_rc_inner(val)` just verified `val` belongs to `heap` and
    // incremented its refcount by 1 for transfer into `OwnedWord`.
    let res = unsafe { OwnedWord::from_raw_word(heap, val) };
    match res {
        Ok(owned) => Ok(owned),
        Err(err) => {
            let _ = heap.dec_rc_inner(val);
            Err(MemoError::Heap(err))
        }
    }
}

fn arena_lookup_key(
    heap: &mut RtHeap,
    arena: &mut MemoArena,
    key: FactAddr,
    epoch: u64,
) -> Result<Option<Word>, MemoError> {
    Ok(arena
        .get_retained(heap, key, epoch)?
        .map(|(owned, _)| owned.into_raw_word()))
}

fn arena_insert_key(
    heap: &mut RtHeap,
    arena: &mut MemoArena,
    key: FactAddr,
    val: Word,
    epoch: u64,
) -> Result<(), MemoError> {
    let owned = retain_raw_to_owned(heap, val)?;
    match arena.insert(heap, key, owned, epoch) {
        Ok(Some(prev)) => {
            let _ = heap.release(prev);
            Ok(())
        }
        Ok(None) => Ok(()),
        Err((returned, err)) => {
            let _ = heap.release(returned);
            Err(err)
        }
    }
}

/// Opens a `@memoizationArena` scope on `ctx` (no-op if `ctx` is null).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI memo scope enter entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_memo_scope_enter(ctx: *mut RtContext) {
    // SAFETY: Forwarded to `ctx_mut` under caller's exclusive context contract.
    if let Some(c) = unsafe { ctx_mut(ctx) } {
        c.memo.enter_scope();
    }
}

/// Closes one `@memoizationArena` scope on `ctx`, releasing all cached heap
/// values when the outermost scope exits (returns released count or `u64::MAX` on error).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI memo scope exit entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_memo_scope_exit(ctx: *mut RtContext) -> u64 {
    // SAFETY: Forwarded to `ctx_mut` under caller's exclusive context contract.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return 0;
    };
    let RtContext { heap, memo, .. } = c;
    memo.exit_scope(heap)
        .map_or(u64::MAX, |n| u64::try_from(n).unwrap_or(u64::MAX))
}

/// Looks up `(fn_id, args[0..args_len])` in `ctx.memo`, writing the 32-byte
/// BLAKE3 [`FactAddr`] to `out_key` and (on hit) a newly retained [`Word`] to
/// `out_val`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; when `args_len > 0`, `args_ptr`
/// must point to `args_len` live [`Word`]s; `out_key` and `out_val` must be
/// non-null writable pointers when `ctx` is non-null.
#[expect(
    unsafe_code,
    reason = "C-ABI context-scoped @memoized lookup entrypoint"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_memo_ctx_lookup(
    ctx: *mut RtContext,
    fn_id: u64,
    args_ptr: *const Word,
    args_len: usize,
    out_key: *mut [u8; 32],
    out_val: *mut Word,
) -> u8 {
    // SAFETY: Caller guarantees `ctx` is null or exclusively borrowed and valid `args`.
    let (Some(c), Some(args)) = (unsafe { ctx_mut(ctx) }, unsafe {
        slice_from_raw(args_ptr, args_len)
    }) else {
        return MEMO_STATUS_SKIP;
    };
    if out_key.is_null() || out_val.is_null() || !c.memo.is_active() {
        return MEMO_STATUS_SKIP;
    }
    let RtContext { heap, memo, .. } = c;
    let Ok(key) = hash_memo_call_key(heap, fn_id, args) else {
        return MEMO_STATUS_SKIP;
    };
    // SAFETY: `out_key` is non-null and writable for 32 bytes per caller contract.
    unsafe { out_key.write(*key.as_bytes()) };
    let epoch = memo.epoch();
    match arena_lookup_key(heap, memo.arena_mut(), key, epoch) {
        Ok(Some(word)) => {
            // SAFETY: `out_val` is non-null and writable for `Word` per caller contract.
            unsafe { out_val.write(word) };
            MEMO_STATUS_HIT
        }
        Ok(None) => MEMO_STATUS_MISS,
        Err(_) => MEMO_STATUS_SKIP,
    }
}

/// Inserts a retained copy of `val` into `ctx.memo` under the 32-byte key
/// previously written by [`zed_rt_memo_ctx_lookup`]. Returns `1` on success, `0` on skip/error.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `key_ptr` must be null or point
/// to 32 readable bytes; `val` must be a scalar or live heap word on `ctx.heap`.
#[expect(
    unsafe_code,
    reason = "C-ABI context-scoped @memoized insert entrypoint"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_memo_ctx_insert(
    ctx: *mut RtContext,
    key_ptr: *const [u8; 32],
    val: Word,
) -> u8 {
    // SAFETY: Caller guarantees `ctx` is null or exclusively borrowed.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return 0;
    };
    if key_ptr.is_null() || !c.memo.is_active() {
        return 0;
    }
    // SAFETY: `key_ptr` is non-null and points to 32 readable bytes per contract.
    let key = FactAddr::from_bytes(unsafe { key_ptr.read() });
    let RtContext { heap, memo, .. } = c;
    let epoch = memo.epoch();
    u8::from(arena_insert_key(heap, memo.arena_mut(), key, val, epoch).is_ok())
}

/// Allocates a standalone sequential [`MemoArena`] (`0` limit = unbounded;
/// `crypto_wipe != 0` enables [`ArenaPolicy::CryptoWipeOnDrop`]).
#[expect(
    unsafe_code,
    reason = "exporting unmangled C-ABI MemoArena constructor"
)]
#[unsafe(no_mangle)]
pub extern "C" fn zed_rt_memo_arena_new(
    max_entries: usize,
    max_bytes: usize,
    crypto_wipe: u8,
) -> *mut MemoArena {
    let arena = MemoArena::with_config(
        make_limits(max_entries, max_bytes),
        make_policy(crypto_wipe),
    );
    Box::into_raw(Box::new(arena))
}

/// Releases every cached value in `arena` onto `ctx.heap` and frees `arena`
/// (zeroing slabs under `CryptoWipeOnDrop`). Returns released count or `u64::MAX` on error.
///
/// # Safety
/// `arena` must be null or a pointer returned by [`zed_rt_memo_arena_new`] freed
/// at most once; `ctx` must be null or exclusively borrowed.
#[expect(
    unsafe_code,
    reason = "reclaiming heap-allocated MemoArena across C-ABI"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_memo_arena_free(ctx: *mut RtContext, arena: *mut MemoArena) -> u64 {
    if arena.is_null() {
        return 0;
    }
    // SAFETY: `arena` was created by `zed_rt_memo_arena_new` and is freed once.
    let mut boxed = unsafe { Box::from_raw(arena) };
    // SAFETY: Forwarded to `ctx_mut` under caller's exclusive context contract.
    if let Some(c) = unsafe { ctx_mut(ctx) } {
        return boxed
            .release_all(&mut c.heap)
            .map_or(u64::MAX, |n| u64::try_from(n).unwrap_or(u64::MAX));
    }
    0
}

/// Looks up `(fn_id, args[0..args_len])` in a standalone [`MemoArena`].
///
/// # Safety
/// `ctx` and `arena` must be null or exclusively borrowed live pointers;
/// `(args_ptr, args_len)` must be valid; `out_val` must be writable when non-null.
#[expect(unsafe_code, reason = "C-ABI standalone MemoArena lookup entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_memo_lookup(
    ctx: *mut RtContext,
    arena: *mut MemoArena,
    fn_id: u64,
    args_ptr: *const Word,
    args_len: usize,
    out_val: *mut Word,
) -> u8 {
    // SAFETY: Caller guarantees exclusive borrows for `ctx` and `arena`, and valid `args`.
    let (Some(c), Some(a), Some(args)) =
        (unsafe { ctx_mut(ctx) }, unsafe { arena.as_mut() }, unsafe {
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
    match arena_lookup_key(&mut c.heap, a, key, 0) {
        Ok(Some(word)) => {
            // SAFETY: `out_val` is non-null and writable per caller contract.
            unsafe { out_val.write(word) };
            MEMO_STATUS_HIT
        }
        Ok(None) => MEMO_STATUS_MISS,
        Err(err) => {
            // SAFETY: `out_val` is non-null and writable per caller contract.
            unsafe { out_val.write(Word::atom(err.builtin_atom_id())) };
            MEMO_STATUS_SKIP
        }
    }
}

/// Inserts a retained copy of `val` under `(fn_id, args[0..args_len])` into
/// standalone `arena`. Returns `1` on success, `0` on error (zero leaks).
///
/// # Safety
/// `ctx` and `arena` must be null or exclusively borrowed live pointers;
/// `(args_ptr, args_len)` and `val` must be valid live values on `ctx.heap`.
#[expect(unsafe_code, reason = "C-ABI standalone MemoArena insert entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_memo_insert(
    ctx: *mut RtContext,
    arena: *mut MemoArena,
    fn_id: u64,
    args_ptr: *const Word,
    args_len: usize,
    val: Word,
    epoch: u64,
) -> u8 {
    // SAFETY: Caller guarantees exclusive borrows for `ctx` and `arena`, and valid `args`.
    let (Some(c), Some(a), Some(args)) =
        (unsafe { ctx_mut(ctx) }, unsafe { arena.as_mut() }, unsafe {
            slice_from_raw(args_ptr, args_len)
        })
    else {
        return 0;
    };
    let Ok(key) = hash_memo_call_key(&c.heap, fn_id, args) else {
        return 0;
    };
    u8::from(arena_insert_key(&mut c.heap, a, key, val, epoch).is_ok())
}

/// Performs an Adapton/BSalaC [`MemoArena::cutoff_update`] on standalone `arena`.
///
/// # Safety
/// `ctx` and `arena` must be null or exclusively borrowed live pointers;
/// `(args_ptr, args_len)` and `val` must be valid live values on `ctx.heap`.
#[expect(unsafe_code, reason = "C-ABI MemoArena early-cutoff update entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_memo_cutoff_update(
    ctx: *mut RtContext,
    arena: *mut MemoArena,
    fn_id: u64,
    args_ptr: *const Word,
    args_len: usize,
    val: Word,
    epoch: u64,
) -> u8 {
    // SAFETY: Caller guarantees exclusive borrows for `ctx` and `arena`, and valid `args`.
    let (Some(c), Some(a), Some(args)) =
        (unsafe { ctx_mut(ctx) }, unsafe { arena.as_mut() }, unsafe {
            slice_from_raw(args_ptr, args_len)
        })
    else {
        return MEMO_CUTOFF_ERROR;
    };
    let Ok(key) = hash_memo_call_key(&c.heap, fn_id, args) else {
        return MEMO_CUTOFF_ERROR;
    };
    let Ok(owned) = retain_raw_to_owned(&mut c.heap, val) else {
        return MEMO_CUTOFF_ERROR;
    };
    match a.cutoff_update(&mut c.heap, key, owned, epoch) {
        Ok(CutoffResult::Updated { .. }) => MEMO_CUTOFF_UPDATED,
        Ok(CutoffResult::Unchanged { .. }) => MEMO_CUTOFF_UNCHANGED,
        Err((returned, _)) => {
            let _ = c.heap.release(returned);
            MEMO_CUTOFF_ERROR
        }
    }
}

/// Reads `(entries, hits, misses)` counters from a standalone [`MemoArena`].
/// Returns `1` on success or `0` if `arena` is null.
///
/// # Safety
/// `arena` must be null or a valid live [`MemoArena`]; any non-null output
/// pointers must be writable `u64` locations.
#[expect(unsafe_code, reason = "C-ABI MemoArena stats query entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_memo_arena_stats(
    arena: *const MemoArena,
    out_entries: *mut u64,
    out_hits: *mut u64,
    out_misses: *mut u64,
) -> u8 {
    // SAFETY: Caller guarantees `arena` is null or valid and live.
    let Some(a) = (unsafe { arena.as_ref() }) else {
        return 0;
    };
    let st = a.stats();
    if !out_entries.is_null() {
        // SAFETY: `out_entries` is non-null and writable per caller contract.
        unsafe { out_entries.write(st.entries as u64) };
    }
    if !out_hits.is_null() {
        // SAFETY: `out_hits` is non-null and writable per caller contract.
        unsafe { out_hits.write(st.hits) };
    }
    if !out_misses.is_null() {
        // SAFETY: `out_misses` is non-null and writable per caller contract.
        unsafe { out_misses.write(st.misses) };
    }
    1
}
