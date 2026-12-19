//! Single-header non-atomic RC fast paths and scalar-leaf recycling (`Wave O32c`).

use std::ptr::NonNull;
use std::sync::atomic::Ordering;

use crate::RcHeader;
use crate::flat_vec::flat_slab::FlatSlab;
use crate::heap::region_arena::{RC_REGION_ARENA, REGION_ARENA_FLAG};
use crate::heap_atomic::{RC_FRAME_IMMORTAL, rc_is_atomic};
use crate::heap_raw::{HEADER_SIZE, object_layout};
use crate::pair_slab::TUPLE2_SLAB_FLAG;
use crate::{ObjTag, RtError, Word};

/// Flag bit stored in [`RcHeader::flags`] while a dead node sits inside [`FlatSlab`].
pub(crate) const DEAD_SLAB_FLAG: u16 = 0x2000;

#[cfg(target_pointer_width = "64")]
const DEAD_SLAB_LINK_BIT: usize = 1usize << 62;
#[cfg(target_pointer_width = "64")]
const DEAD_SLAB_NONE_RAW: usize = (1usize << 62) | 4;

/// Marks `ptr` as dead-in-`FlatSlab` and links `prev_head` into offset 0 with bit 62 set
/// on 64-bit targets so even inline Cranelift `emit_inline_rc_step` (`rc - 2 < 1<<62`)
/// immediately falls through to the slow path and trips [`DEAD_SLAB_FLAG`] on any UAF/double-free.
#[inline(always)]
pub(crate) fn slab_push_dead(
    head: &mut Option<NonNull<RcHeader>>,
    len: &mut usize,
    ptr: NonNull<RcHeader>,
) {
    #[expect(
        unsafe_code,
        reason = "marking dead RcHeader with DEAD_SLAB_FLAG and tagged intrusive next pointer"
    )]
    // SAFETY: Caller holds exclusive `&mut RtHeap` and `ptr` just transitioned to `rc == 0`.
    unsafe {
        (*ptr.as_ptr()).flags |= DEAD_SLAB_FLAG;
        #[cfg(target_pointer_width = "64")]
        {
            let encoded = match *head {
                Some(p) => p.map_addr(|a| {
                    std::num::NonZeroUsize::new(a.get() | DEAD_SLAB_LINK_BIT).unwrap_or(a)
                }),
                None => NonNull::without_provenance(std::num::NonZeroUsize::new_unchecked(
                    DEAD_SLAB_NONE_RAW,
                )),
            };
            ptr.as_ptr().cast::<NonNull<RcHeader>>().write(encoded);
        }
        #[cfg(not(target_pointer_width = "64"))]
        {
            ptr.as_ptr()
                .cast::<Option<NonNull<RcHeader>>>()
                .write(*head);
        }
    }
    *head = Some(ptr);
    *len += 1;
}

/// Unlinks and returns the head dead node from a `FlatSlab` bucket, restoring the untagged `next`.
#[inline(always)]
pub(crate) fn slab_pop_dead(
    head: &mut Option<NonNull<RcHeader>>,
    len: &mut usize,
) -> Option<NonNull<RcHeader>> {
    let ptr = (*head)?;
    #[expect(
        unsafe_code,
        reason = "unlinking tagged intrusive next pointer from dead FlatSlab RcHeader"
    )]
    // SAFETY: `ptr` was linked by `slab_push_dead` and has exclusive `&mut RtHeap` ownership.
    let next = unsafe {
        #[cfg(target_pointer_width = "64")]
        {
            let raw = ptr.as_ptr().cast::<NonNull<RcHeader>>().read();
            let addr = raw.addr().get();
            if addr == DEAD_SLAB_NONE_RAW {
                None
            } else {
                let unmasked = addr & !DEAD_SLAB_LINK_BIT;
                std::num::NonZeroUsize::new(unmasked).map(|nz| raw.with_addr(nz))
            }
        }
        #[cfg(not(target_pointer_width = "64"))]
        {
            ptr.as_ptr().cast::<Option<NonNull<RcHeader>>>().read()
        }
    };
    *head = next;
    *len -= 1;
    Some(ptr)
}

#[cold]
pub(crate) const fn dead_slab_uaf_err() -> RtError {
    RtError::RefCount {
        reason: "double free detected (FlatSlab dead node)",
    }
}

/// Outcome of [`try_inc_rc_fast`].
pub(crate) enum FastInc {
    Done,
    Arena,
    DeadSlab,
    Slow(u64),
}

/// Outcome of [`try_dec_rc_fast`].
pub(crate) enum FastDec {
    Done,
    FreedLeaf(u64),
    RecycleTuple2,
    Arena,
    DeadSlab,
    Slow,
}

#[inline]
pub(crate) const fn is_scalar_leaf_tag(tag: ObjTag) -> bool {
    matches!(
        tag,
        ObjTag::FlatI64 | ObjTag::FlatF64 | ObjTag::BytesBuf | ObjTag::RopeLeaf
    )
}

#[inline(always)]
pub(crate) fn try_inc_rc_fast(ptr: NonNull<RcHeader>) -> FastInc {
    #[expect(
        unsafe_code,
        reason = "fast non-atomic RC increment on live RtHeap header"
    )]
    // SAFETY: Caller holds `&mut RtHeap`, granting exclusive access to `ptr`.
    unsafe {
        let hdr = ptr.as_ref();
        let raw = hdr.refcount.load(Ordering::Relaxed);
        const FAST_RC_CEIL: u64 = 1u64 << 62;
        const SPECIAL_FLAGS: u16 = REGION_ARENA_FLAG | DEAD_SLAB_FLAG;
        if (hdr.flags & SPECIAL_FLAGS) == 0 && raw.wrapping_sub(1) < FAST_RC_CEIL - 1 {
            hdr.refcount.store(raw + 1, Ordering::Relaxed);
            return FastInc::Done;
        }
        if (hdr.flags & DEAD_SLAB_FLAG) != 0 {
            return FastInc::DeadSlab;
        }
        if (hdr.flags & REGION_ARENA_FLAG) != 0 || raw == RC_REGION_ARENA {
            return FastInc::Arena;
        }
        FastInc::Slow(raw)
    }
}

#[cold]
#[inline(never)]
fn dec_rc_leaf_slow(
    flat_slab: &mut FlatSlab,
    ptr: NonNull<RcHeader>,
    tag: ObjTag,
    cap: u32,
) -> FastDec {
    let Ok(layout) = object_layout(tag, cap) else {
        return FastDec::Slow;
    };
    if !flat_slab.try_recycle(ptr, tag, layout.size()) {
        crate::iter_drop_raw::dealloc_dead_node(ptr, layout);
    }
    FastDec::FreedLeaf(layout.size() as u64)
}

#[inline(always)]
pub(crate) fn try_dec_rc_fast(flat_slab: &mut FlatSlab, ptr: NonNull<RcHeader>) -> FastDec {
    #[expect(
        unsafe_code,
        reason = "fast non-atomic RC decrement and leaf/tuple2 recycle on RtHeap"
    )]
    // SAFETY: Caller holds `&mut RtHeap`, granting exclusive access to `ptr`.
    let (tag, cap) = unsafe {
        let hdr = ptr.as_ref();
        let raw = hdr.refcount.load(Ordering::Relaxed);
        let flags = hdr.flags;
        const FAST_RC_CEIL: u64 = 1u64 << 62;
        const SPECIAL_FLAGS: u16 = REGION_ARENA_FLAG | DEAD_SLAB_FLAG;
        if (flags & SPECIAL_FLAGS) == 0 && raw.wrapping_sub(2) < FAST_RC_CEIL - 2 {
            hdr.refcount.store(raw - 1, Ordering::Relaxed);
            return FastDec::Done;
        }
        if (flags & DEAD_SLAB_FLAG) != 0 {
            return FastDec::DeadSlab;
        }
        if (flags & REGION_ARENA_FLAG) != 0 || raw == RC_REGION_ARENA {
            return FastDec::Arena;
        }
        if raw != 1 {
            return FastDec::Slow;
        }
        let tag = hdr.tag;
        if matches!(tag, ObjTag::FlatI64 | ObjTag::FlatF64) {
            let cap = hdr.cap;
            hdr.refcount.store(0, Ordering::Relaxed);
            if flat_slab.try_recycle_flat_cap(ptr, cap) {
                return FastDec::FreedLeaf((HEADER_SIZE + (cap as usize) * 8) as u64);
            }
            return dec_rc_leaf_slow(flat_slab, ptr, tag, cap);
        }
        if flags == TUPLE2_SLAB_FLAG && tag == ObjTag::Tuple {
            let words = ptr.as_ptr().cast::<u8>().add(HEADER_SIZE).cast::<Word>();
            if (*words).is_scalar() && (*words.add(1)).is_scalar() {
                hdr.refcount.store(0, Ordering::Relaxed);
                return FastDec::RecycleTuple2;
            }
            return FastDec::Slow;
        }
        if is_scalar_leaf_tag(tag) {
            let cap = hdr.cap;
            hdr.refcount.store(0, Ordering::Relaxed);
            (tag, cap)
        } else {
            return FastDec::Slow;
        }
    };
    dec_rc_leaf_slow(flat_slab, ptr, tag, cap)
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
            && (hdr.flags & (REGION_ARENA_FLAG | DEAD_SLAB_FLAG)) == 0
            && raw != RC_REGION_ARENA
        {
            hdr.refcount.store(raw - 1, Ordering::Relaxed);
            return true;
        }
        false
    }
}

impl crate::heap::RtHeap {
    #[cold]
    #[inline(never)]
    pub(crate) fn alloc_global_slow(
        &mut self,
        layout: std::alloc::Layout,
    ) -> Result<std::ptr::NonNull<crate::heap::RcHeader>, RtError> {
        #[expect(
            unsafe_code,
            reason = "allocating a single contiguous [RcHeader | payload] block from global allocator"
        )]
        // SAFETY: `layout` has non-zero size (`>= 24`) and valid power-of-two alignment `8`.
        let raw = unsafe { std::alloc::alloc(layout) };
        let Some(nn_u8) = std::ptr::NonNull::new(raw) else {
            if let Some(sb) = &self.shared_budget {
                sb.credit(layout.size() as u64);
            }
            return Err(RtError::OutOfMemory {
                bytes: layout.size(),
            });
        };
        Ok(nn_u8.cast::<crate::heap::RcHeader>())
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
            try_dec_rc_fast(&mut heap.flat_slab, ptr),
            FastDec::Done
        ));
        // Second fast dec frees the scalar leaf directly into FlatSlab.
        assert!(matches!(
            try_dec_rc_fast(&mut heap.flat_slab, ptr),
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
            try_dec_rc_fast(&mut heap.flat_slab, tptr),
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
            try_dec_rc_fast(&mut heap.flat_slab, tptr),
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

    #[test]
    fn dead_slab_flag_fails_closed_on_uaf_and_double_free() {
        let mut heap = RtHeap::new();
        let w = heap.alloc_flat_i64(&[1, 2, 3, 4], 4).expect("alloc flat");
        heap.dec_rc_inner(w).expect("first free into FlatSlab");
        assert!(matches!(
            heap.inc_rc_inner(w),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap.dec_rc_inner(w),
            Err(RtError::RefCount { .. })
        ));
        assert!(matches!(
            heap.drop_unique_inner(w),
            Err(RtError::RefCount { .. })
        ));
        assert_eq!(heap.unique_poison_trips(), 3);
    }
}
