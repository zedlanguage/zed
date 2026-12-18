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

impl crate::heap::RtHeap {
    /// Allocates a zero-initialized [`crate::heap::ObjTag::FlatI64`] array of `len` elements in
    /// [`super::RegionArena`].
    ///
    /// # Errors
    /// Returns [`crate::heap::RtError::OutOfMemory`] if `len` overflows or exceeds the heap memory limit.
    pub fn alloc_arena_flat_i64(&mut self, len: usize) -> Result<Word, crate::heap::RtError> {
        let len_u32 = crate::heap_raw::len_to_u32(len)?;
        let layout = crate::heap_raw::object_layout(crate::heap::ObjTag::FlatI64, len_u32)?;
        let ptr = self.alloc_bump_aligned(
            crate::heap::ObjTag::FlatI64,
            len_u32,
            len_u32,
            layout.size(),
        )?;
        if len > 0 {
            #[expect(
                unsafe_code,
                reason = "zero-initializing bump-allocated FlatI64 payload"
            )]
            // SAFETY: `ptr` has `crate::heap_raw::HEADER_SIZE + len * 8` exclusively owned bytes at
            // offset 24.
            unsafe {
                std::ptr::write_bytes(
                    ptr.as_ptr()
                        .cast::<u8>()
                        .add(crate::heap_raw::HEADER_SIZE)
                        .cast::<i64>(),
                    0,
                    len,
                );
            }
        }
        Ok(Self::word_from_ptr(ptr))
    }

    /// Allocates an [`crate::heap::ObjTag::Tuple`] copying `elems` inside [`super::RegionArena`] with
    /// zero RC traffic.
    ///
    /// # Errors
    /// Returns [`crate::heap::RtError::OutOfMemory`] if `elems.len()` overflows or exceeds the
    /// heap memory limit.
    #[inline]
    pub fn alloc_arena_tuple(&mut self, elems: &[Word]) -> Result<Word, crate::heap::RtError> {
        let len_u32 = crate::heap_raw::len_to_u32(elems.len())?;
        let layout = crate::heap_raw::object_layout(crate::heap::ObjTag::Tuple, len_u32)?;
        let ptr =
            self.alloc_bump_aligned(crate::heap::ObjTag::Tuple, len_u32, len_u32, layout.size())?;
        if !elems.is_empty() {
            Self::write_words_at(ptr, elems);
        }
        Ok(Self::word_from_ptr(ptr))
    }
}

#[cfg(test)]
mod tests {
    use std::ptr;

    use super::*;

    #[test]
    fn arena_cabi_entrypoints_cover_null_valid_and_oom() {
        // SAFETY: Test passes null pointers (exercising null-guard branches) and a valid
        // stack-pinned `RtContext` pointer exclusively owned by this test thread.
        #[expect(unsafe_code, reason = "unit testing C-ABI RegionArena entrypoints")]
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

            let mut ctx = RtContext::new(16);
            ctx.heap = crate::heap::RtHeap::with_memory_limit(256);
            let ctx_ptr: *mut RtContext = &raw mut ctx;
            let mark = zed_rt_arena_enter(ctx_ptr);
            assert_ne!(mark, 0);

            let empty_arr = zed_rt_arena_alloc_flat_i64(ctx_ptr, 0);
            assert!(empty_arr.is_heap_ptr());
            let arr = zed_rt_arena_alloc_flat_i64(ctx_ptr, 4);
            assert!(arr.is_heap_ptr());

            let elems = [Word::int(7), Word::int(9)];
            let tup = zed_rt_arena_alloc_tuple(ctx_ptr, elems.as_ptr(), elems.len());
            assert!(tup.is_heap_ptr());
            let empty_tup = zed_rt_arena_alloc_tuple(ctx_ptr, ptr::null(), 0);
            assert!(empty_tup.is_heap_ptr());
            assert!(zed_rt_arena_live_bytes(ctx_ptr.cast_const()) > 0);

            let oom_arr = zed_rt_arena_alloc_flat_i64(ctx_ptr, 128);
            assert_eq!(oom_arr, Word::atom(builtin_atom::OUT_OF_MEMORY));
            let big = [Word::int(1); 64];
            let oom_tup = zed_rt_arena_alloc_tuple(ctx_ptr, big.as_ptr(), big.len());
            assert_eq!(oom_tup, Word::atom(builtin_atom::OUT_OF_MEMORY));

            zed_rt_arena_leave(ctx_ptr, mark);
            assert_eq!(zed_rt_arena_live_bytes(ctx_ptr.cast_const()), 0);
            assert_eq!(zed_rt_arena_reset_count(ctx_ptr.cast_const()), 1);
        }
    }

    #[test]
    fn heap_drop_retire_and_zero_rc_error_coverage() {
        use std::sync::atomic::AtomicU64;

        use crate::heap::{ObjTag, RcHeader, RtHeap};

        let mut h = RtHeap::new();
        let zero_hdr = Box::new(RcHeader {
            refcount: AtomicU64::new(0),
            tag: ObjTag::Tuple,
            aux: 0,
            flags: 0,
            len: 0,
            cap: 0,
            reserved: 0,
        });
        let zero_word = Word::from_addr(std::ptr::from_ref(&*zero_hdr).expose_provenance());
        assert!(h.refcount_inner(zero_word).is_err());
        assert!(h.dec_rc_inner(zero_word).is_err());
        assert!(h.live_ptr_and_header(zero_word).is_err());
        drop(zero_hdr);

        let mut retiring = RtHeap::new();
        retiring.set_retire_quantum(1);
        let Ok(mut cur) = retiring.alloc_tuple_inner(&[Word::int(0), Word::unit()]) else {
            return;
        };
        for i in 1..6 {
            let Ok(next) = retiring.alloc_tuple_inner(&[Word::int(i), cur]) else {
                return;
            };
            let _ = retiring.dec_rc_inner(cur);
            cur = next;
        }
        let _ = retiring.dec_rc_inner(cur);
        assert!(retiring.retire_pending() > 0);
        drop(retiring);
    }
}
