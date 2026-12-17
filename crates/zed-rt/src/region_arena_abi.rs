//! C-ABI entrypoints for the scoped bump [`super::RegionArena`] runtime (`UMP-3B`).

use crate::abi::{ctx_mut, ctx_ref, error_atom, slice_from_raw};
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

/// C-ABI entrypoint entering a scoped `RegionArena` frame (`0` if `ctx` is null).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI RegionArena frame enter entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_arena_enter(ctx: *mut RtContext) -> u64 {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    unsafe { ctx_mut(ctx) }.map_or(0, |c| c.heap.arena_mut().enter_region_token())
}

/// C-ABI entrypoint leaving a scoped `RegionArena` frame in `O(1)` time.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI RegionArena frame leave entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_arena_leave(ctx: *mut RtContext, mark: u64) {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    if let Some(c) = unsafe { ctx_mut(ctx) }
        && let Some((objs, bytes)) = c
            .heap
            .region_arena
            .as_deref_mut()
            .and_then(|a| a.leave_region_token(mark))
    {
        c.heap.credit_arena_release(objs, bytes);
    }
}

/// C-ABI entrypoint bump-allocating a zero-initialized `FlatI64` array in `RegionArena`.
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI RegionArena FlatI64 allocator entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_arena_alloc_flat_i64(ctx: *mut RtContext, len: usize) -> Word {
    // SAFETY: Forwarded to `ctx_mut` with caller's exclusive context precondition.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    c.heap
        .alloc_arena_flat_i64(len)
        .unwrap_or_else(|ref err| error_atom(err))
}

/// C-ABI entrypoint bump-allocating a `Tuple` of `len` words from `ptr` in `RegionArena`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; when `len > 0`, `ptr` must point to `len`
/// readable aligned [`Word`] values.
#[expect(unsafe_code, reason = "C-ABI RegionArena Tuple allocator entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_arena_alloc_tuple(
    ctx: *mut RtContext,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: `ctx` and `(ptr, len)` satisfy C-ABI caller preconditions.
    let (Some(c), Some(elems)) = (unsafe { ctx_mut(ctx) }, unsafe { slice_from_raw(ptr, len) })
    else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    c.heap
        .alloc_arena_tuple(elems)
        .unwrap_or_else(|ref err| error_atom(err))
}

/// C-ABI query returning currently live `RegionArena` bytes in `ctx` (`0` if null).
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI RegionArena live-bytes query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_arena_live_bytes(ctx: *const RtContext) -> u64 {
    // SAFETY: Forwarded to `ctx_ref` with caller's shared context precondition.
    unsafe { ctx_ref(ctx) }.map_or(0, |c| c.heap.arena_live_bytes())
}

/// C-ABI query returning total `O(1)` `RegionArena` resets performed on `ctx` (`0` if null).
///
/// # Safety
/// `ctx` must be null or a valid live [`RtContext`] pointer.
#[expect(unsafe_code, reason = "C-ABI RegionArena reset-count query")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_arena_reset_count(ctx: *const RtContext) -> u64 {
    // SAFETY: Forwarded to `ctx_ref` with caller's shared context precondition.
    unsafe { ctx_ref(ctx) }.map_or(0, |c| c.heap.arena_reset_count())
}
