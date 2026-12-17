//! Single-header non-atomic RC fast paths and scalar-leaf recycling (`Wave O32c`).

use std::ptr::NonNull;
use std::sync::atomic::Ordering;

use crate::RcHeader;
use crate::flat_vec::flat_slab::FlatSlab;
use crate::heap::region_arena::{RC_REGION_ARENA, REGION_ARENA_FLAG};
use crate::heap_atomic::{RC_COUNT_MASK, RC_FRAME_IMMORTAL, rc_is_atomic};
use crate::heap_raw::object_layout;
use crate::{ObjTag, RtError};

/// Outcome of [`try_inc_rc_fast`].
pub(crate) enum FastInc {
    Done,
    Arena,
    Slow(u64),
}

/// Outcome of [`try_dec_rc_fast`].
pub(crate) enum FastDec {
    Done,
    FreedLeaf(u64),
    Arena,
    Slow,
}

#[inline]
pub(crate) const fn is_scalar_leaf_tag(tag: ObjTag) -> bool {
    matches!(
        tag,
        ObjTag::FlatI64 | ObjTag::FlatF64 | ObjTag::BytesBuf | ObjTag::RopeLeaf
    )
}

#[inline]
pub(crate) fn try_inc_rc_fast(ptr: NonNull<RcHeader>) -> FastInc {
    #[expect(
        unsafe_code,
        reason = "fast non-atomic RC increment on live RtHeap header"
    )]
    // SAFETY: Caller holds `&mut RtHeap`, granting exclusive access to `ptr`.
    unsafe {
        let hdr = ptr.as_ref();
        let raw = hdr.refcount.load(Ordering::Relaxed);
        if (hdr.flags & REGION_ARENA_FLAG) != 0 || raw == RC_REGION_ARENA {
            return FastInc::Arena;
        }
        if raw.wrapping_sub(1) < RC_COUNT_MASK - 2 {
            hdr.refcount.store(raw + 1, Ordering::Relaxed);
            return FastInc::Done;
        }
        FastInc::Slow(raw)
    }
}

#[inline]
pub(crate) fn try_dec_rc_fast(
    flat_slab: &mut FlatSlab,
    ptr: NonNull<RcHeader>,
) -> Result<FastDec, RtError> {
    #[expect(
        unsafe_code,
        reason = "fast non-atomic RC decrement and leaf recycle on RtHeap"
    )]
    // SAFETY: Caller holds `&mut RtHeap`, granting exclusive access to `ptr`.
    let leaf = unsafe {
        let hdr = ptr.as_ref();
        let raw = hdr.refcount.load(Ordering::Relaxed);
        if (hdr.flags & REGION_ARENA_FLAG) != 0 || raw == RC_REGION_ARENA {
            return Ok(FastDec::Arena);
        }
        if raw > 1 && raw < RC_COUNT_MASK {
            hdr.refcount.store(raw - 1, Ordering::Relaxed);
            return Ok(FastDec::Done);
        }
        if raw == 1 && is_scalar_leaf_tag(hdr.tag) {
            hdr.refcount.store(0, Ordering::Relaxed);
            Some((hdr.tag, hdr.cap))
        } else {
            None
        }
    };
    let Some((tag, cap)) = leaf else {
        return Ok(FastDec::Slow);
    };
    let layout = object_layout(tag, cap)?;
    if !flat_slab.try_recycle(ptr, tag, layout.size()) {
        crate::iter_drop_raw::dealloc_dead_node(ptr, layout);
    }
    Ok(FastDec::FreedLeaf(layout.size() as u64))
}

/// Fast-path decrement for `dec_rc_atomic`: handles immortal and live shared
/// non-atomic headers (`rc > 1`, non-arena) in a single header read without
/// entering the iterative drop engine.
#[inline]
pub(crate) fn try_dec_rc_atomic_fast(ptr: NonNull<RcHeader>) -> bool {
    #[expect(
        unsafe_code,
        reason = "fast immortal/non-atomic RC decrement on live RtHeap header"
    )]
    // SAFETY: Caller transferred one live reference to `ptr`; `!rc_is_atomic(raw)`
    // guarantees thread-local exclusive access to `ptr`.
    unsafe {
        let hdr = ptr.as_ref();
        let raw = hdr.refcount.load(Ordering::Relaxed);
        if raw == RC_FRAME_IMMORTAL {
            return true;
        }
        if !rc_is_atomic(raw)
            && raw > 1
            && (hdr.flags & REGION_ARENA_FLAG) == 0
            && raw != RC_REGION_ARENA
        {
            hdr.refcount.store(raw - 1, Ordering::Relaxed);
            return true;
        }
        false
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::RtHeap;
    use crate::heap_atomic::RC_ATOMIC_BIT;

    #[test]
    fn scalar_leaf_tag_classification() {
        assert!(is_scalar_leaf_tag(ObjTag::FlatI64));
        assert!(is_scalar_leaf_tag(ObjTag::FlatF64));
        assert!(is_scalar_leaf_tag(ObjTag::BytesBuf));
        assert!(is_scalar_leaf_tag(ObjTag::RopeLeaf));
        assert!(!is_scalar_leaf_tag(ObjTag::Tuple));
        assert!(!is_scalar_leaf_tag(ObjTag::PVecRoot));
    }

    #[test]
    fn fast_inc_and_dec_cover_normal_leaf_immortal_atomic_and_arena() {
        let mut heap = RtHeap::new();
        let w = heap.alloc_flat_i64(&[1, 2, 3, 4], 4).expect("alloc flat");
        let ptr = RtHeap::ptr_of(w).expect("ptr");
        assert!(matches!(try_inc_rc_fast(ptr), FastInc::Done));
        assert!(matches!(
            try_dec_rc_fast(&mut heap.flat_slab, ptr).expect("dec"),
            FastDec::Done
        ));
        // Second fast dec frees the scalar leaf directly into FlatSlab.
        assert!(matches!(
            try_dec_rc_fast(&mut heap.flat_slab, ptr).expect("dec leaf"),
            FastDec::FreedLeaf(_)
        ));
        // Release accounting via fresh object to test atomic-fast & slow branches.
        let tup = heap
            .alloc_tuple_inner(&[crate::Word::int(7), crate::Word::int(9)])
            .expect("alloc tuple");
        let tptr = RtHeap::ptr_of(tup).expect("tptr");
        assert!(matches!(try_inc_rc_fast(tptr), FastInc::Done));
        assert!(try_dec_rc_atomic_fast(tptr));
        // Now rc == 1 on non-leaf Tuple: fast dec returns Slow, atomic fast returns false.
        assert!(!try_dec_rc_atomic_fast(tptr));
        assert!(matches!(
            try_dec_rc_fast(&mut heap.flat_slab, tptr).expect("slow"),
            FastDec::Slow
        ));
        // Immortal header returns Slow on inc, Done on atomic fast dec.
        #[expect(unsafe_code, reason = "unit test header rc mutation")]
        // SAFETY: `tptr` is an exclusively owned live heap header in this test.
        unsafe {
            tptr.as_ref()
                .refcount
                .store(RC_FRAME_IMMORTAL, Ordering::Relaxed);
        }
        assert!(matches!(
            try_inc_rc_fast(tptr),
            FastInc::Slow(RC_FRAME_IMMORTAL)
        ));
        assert!(try_dec_rc_atomic_fast(tptr));
        // Arena sentinel returns Arena on both inc and dec.
        #[expect(unsafe_code, reason = "unit test arena sentinel mutation")]
        // SAFETY: `tptr` is an exclusively owned live heap header in this test.
        unsafe {
            tptr.as_ref()
                .refcount
                .store(RC_REGION_ARENA, Ordering::Relaxed);
        }
        assert!(matches!(try_inc_rc_fast(tptr), FastInc::Arena));
        assert!(matches!(
            try_dec_rc_fast(&mut heap.flat_slab, tptr).expect("arena"),
            FastDec::Arena
        ));
        assert!(!try_dec_rc_atomic_fast(tptr));
        // Atomic bit returns false on atomic fast dec and Slow on fast inc.
        #[expect(unsafe_code, reason = "unit test atomic rc mutation")]
        // SAFETY: `tptr` is an exclusively owned live heap header in this test.
        unsafe {
            tptr.as_ref()
                .refcount
                .store(RC_ATOMIC_BIT | 2, Ordering::Relaxed);
        }
        assert!(matches!(try_inc_rc_fast(tptr), FastInc::Slow(_)));
        assert!(!try_dec_rc_atomic_fast(tptr));
        // Restore rc=1 and drop cleanly via heap.
        #[expect(unsafe_code, reason = "unit test cleanup restore")]
        // SAFETY: `tptr` is an exclusively owned live heap header in this test.
        unsafe {
            tptr.as_ref().refcount.store(1, Ordering::Relaxed);
        }
        heap.dec_rc_inner(tup).expect("cleanup tuple");
    }
}
