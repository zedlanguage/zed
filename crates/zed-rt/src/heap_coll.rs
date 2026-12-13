//! Contiguous `[RcHeader | payload]` body structs, audited raw accessors, and
//! iterative child-worklist pushing for all [`RtHeap`] object tags (`R1`–`R3`).

use std::ptr::NonNull;

use crate::heap::{ObjTag, RcHeader, RtHeap};
use crate::heap_raw::HEADER_SIZE;
use crate::interval_set::RtInterval;
use crate::word::Word;

/// Fixed 48-byte payload for [`ObjTag::PVecRoot`].
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PVecRootBody {
    /// Total logical element count stored in this persistent vector.
    pub len: u64,
    /// Trie root (`ObjTag::PVecNode`), or `Word::unit()` when `len <= 32`.
    pub root: Word,
    /// Trailing leaf buffer (`ObjTag::PVecNode`, `1..=32` elements), or `Word::unit()` when empty.
    pub tail: Word,
    /// Bit shift at `root` (`0`, `5`, `10`, ..., `5 * depth`).
    pub shift: u32,
    /// Explicit zero padding for 8-byte alignment.
    pub pad: u32,
}

/// Fixed 80-byte payload for [`ObjTag::PMapNode`] (shared by [`ObjTag::PMap`] and [`ObjTag::PSet`]).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PMapNodeBody {
    /// Entry key [`Word`] ordered under [`RtHeap::cmp_words`].
    pub key: Word,
    /// Entry value [`Word`] (`Word::unit()` when owned by [`ObjTag::PSet`]).
    pub val: Word,
    /// Left AVL subtree (`ObjTag::PMapNode`), or `Word::unit()` when empty.
    pub left: Word,
    /// Right AVL subtree (`ObjTag::PMapNode`), or `Word::unit()` when empty.
    pub right: Word,
    /// Exact element count of this subtree (`1 + left.size + right.size`).
    pub size: u64,
    /// AVL height (`1` for a leaf node).
    pub height: u32,
    /// Explicit zero padding for 8-byte alignment.
    pub pad: u32,
}

/// Fixed 32-byte payload for [`ObjTag::BytesSlice`].
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BytesSliceBody {
    /// Backing immutable [`ObjTag::BytesBuf`] word, or `Word::unit()` when empty.
    pub buf: Word,
    /// Starting byte offset within `buf`.
    pub offset: u64,
    /// Byte length of this zero-copy slice view.
    pub len: u64,
}

/// Fixed 32-byte payload for [`ObjTag::Range`].
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RangeBody {
    /// Inclusive starting integer of the range.
    pub start: i64,
    /// Ending integer bound (ignored when [`RANGE_FLAG_OPEN`] is set).
    pub end: i64,
    /// Non-zero stride (positive for ascending, negative for descending).
    pub step: i64,
    /// Bitmask of [`RANGE_FLAG_INCLUSIVE`] and [`RANGE_FLAG_OPEN`].
    pub flags: u64,
}

/// Fixed 72-byte payload for [`ObjTag::PamSeqNode`].
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PamSeqNodeBody {
    /// Stored element [`Word`].
    pub val: Word,
    /// Left `WB(3, 2)` subtree (`ObjTag::PamSeqNode`), or `Word::unit()`.
    pub left: Word,
    /// Right `WB(3, 2)` subtree (`ObjTag::PamSeqNode`), or `Word::unit()`.
    pub right: Word,
    /// Exact subtree element count (`1 + left.size + right.size`).
    pub size: u64,
    /// Associative `i64` range-sum summary when `has_i64 != 0`.
    pub sum_i64: i64,
    /// `1` iff every element in this subtree is an inline `i64` with non-overflowing sum.
    pub has_i64: u8,
    /// Bitmask of non-atom value carriers present in this subtree:
    /// bit 0 (`1`) = `Int`/`BigInt`, bit 1 (`2`) = `F64`,
    /// bit 2 (`4`) = internal tagged payload (e.g. `Rat`), bit 3 (`8`) = other non-atom.
    /// User atoms (`tag::ATOM` or user `ObjTag::AtomPayload`) contribute `0`.
    pub carrier_mask: u8,
    /// Explicit zero padding for 8-byte alignment.
    pub pad: [u8; 6],
}

/// Flag indicating an inclusive upper/lower bound (`start..=end`).
pub const RANGE_FLAG_INCLUSIVE: u64 = 1;
/// Flag indicating an unbounded open-ended range (`start..`).
pub const RANGE_FLAG_OPEN: u64 = 2;

const _: () = {
    assert!(std::mem::size_of::<PVecRootBody>() == 48);
    assert!(std::mem::align_of::<PVecRootBody>() == 8);
    assert!(std::mem::size_of::<PMapNodeBody>() == 80);
    assert!(std::mem::align_of::<PMapNodeBody>() == 8);
    assert!(std::mem::size_of::<BytesSliceBody>() == 32);
    assert!(std::mem::align_of::<BytesSliceBody>() == 8);
    assert!(std::mem::size_of::<RangeBody>() == 32);
    assert!(std::mem::align_of::<RangeBody>() == 8);
    assert!(std::mem::size_of::<PamSeqNodeBody>() == 72);
    assert!(std::mem::align_of::<PamSeqNodeBody>() == 8);
};

impl RtHeap {
    /// Extracts a non-null header pointer if `word` is a heap pointer (`None` for scalars/unit).
    #[inline]
    pub(crate) fn opt_ptr(word: Word) -> Option<NonNull<RcHeader>> {
        let addr = word.heap_addr()?;
        NonNull::new(std::ptr::with_exposed_provenance_mut(addr))
    }

    /// Borrows the immutable [`RcHeader`] of an already-validated live heap pointer.
    #[inline]
    pub(crate) fn header_ref(&self, ptr: NonNull<RcHeader>) -> &RcHeader {
        #[expect(
            unsafe_code,
            reason = "reading immutable header metadata from a validated live RtHeap pointer"
        )]
        // SAFETY: `ptr` is a live `RtHeap` allocation owned by `&self`.
        unsafe {
            ptr.as_ref()
        }
    }

    /// Returns `true` iff the validated live heap allocation at `ptr` has `refcount == 1`.
    #[inline]
    pub(crate) fn is_unique_ptr(&self, ptr: NonNull<RcHeader>) -> bool {
        self.header_ref(ptr)
            .refcount
            .load(std::sync::atomic::Ordering::Relaxed)
            == 1
    }

    /// Borrows the initialized [`Word`] slice of a validated [`ObjTag::PVecNode`].
    #[inline]
    pub(crate) fn pvec_node_words(&self, ptr: NonNull<RcHeader>) -> &[Word] {
        let len = self.header_ref(ptr).len as usize;
        self.words_slice_raw(ptr, len)
    }

    /// Borrows the initialized [`Word`] slice of a [`ObjTag::PVecNode`] or `&[]` for `Word::unit()`.
    #[inline]
    pub(crate) fn pvec_node_words_opt(&self, node: Word) -> &[Word] {
        match Self::opt_ptr(node) {
            Some(ptr) => self.pvec_node_words(ptr),
            None => &[],
        }
    }

    /// Updates `hdr.len` in place on a uniquely owned [`ObjTag::PVecNode`] during
    /// Perceus in-place `push`/`pop` reuse (`new_len <= hdr.cap`).
    pub(crate) fn set_header_len(&mut self, mut ptr: NonNull<RcHeader>, new_len: u32) {
        #[expect(
            unsafe_code,
            reason = "updating logical length field of uniquely owned PVecNode under &mut self"
        )]
        // SAFETY: `&mut self` grants exclusive access and caller verified `refcount == 1`
        // and `new_len <= hdr.cap` with all `[0..new_len)` slots initialized.
        unsafe {
            ptr.as_mut().len = new_len;
        }
    }

    /// Initializes [`PVecRootBody`] at 8-byte aligned offset 24 in a fresh allocation.
    pub(crate) fn write_pvec_root_at(ptr: NonNull<RcHeader>, body: PVecRootBody) {
        #[expect(
            unsafe_code,
            reason = "initializing PVecRootBody at 8-byte aligned offset 24"
        )]
        // SAFETY: `PVecRoot` layout reserves `size_of::<PVecRootBody>()` bytes at offset 24.
        unsafe {
            ptr.as_ptr()
                .cast::<u8>()
                .add(HEADER_SIZE)
                .cast::<PVecRootBody>()
                .write(body);
        }
    }

    /// Borrows [`PVecRootBody`] from a live [`ObjTag::PVecRoot`] allocation.
    #[inline]
    pub(crate) fn pvec_root_ref(&self, ptr: NonNull<RcHeader>) -> &PVecRootBody {
        #[expect(
            unsafe_code,
            reason = "borrowing initialized PVecRootBody from live PVecRoot allocation"
        )]
        // SAFETY: `ptr` is a live `ObjTag::PVecRoot` initialized at offset 24 (align 8).
        unsafe {
            &*ptr
                .as_ptr()
                .cast::<u8>()
                .add(HEADER_SIZE)
                .cast::<PVecRootBody>()
        }
    }

    /// Mutably borrows [`PVecRootBody`] from a uniquely owned [`ObjTag::PVecRoot`].
    #[inline]
    pub(crate) fn pvec_root_mut(&mut self, ptr: NonNull<RcHeader>) -> &mut PVecRootBody {
        #[expect(
            unsafe_code,
            reason = "mutably borrowing uniquely owned PVecRootBody under &mut self"
        )]
        // SAFETY: `&mut self` grants exclusive access to live `PVecRoot` initialized at offset 24.
        unsafe {
            &mut *ptr
                .as_ptr()
                .cast::<u8>()
                .add(HEADER_SIZE)
                .cast::<PVecRootBody>()
        }
    }

    /// Initializes [`PMapNodeBody`] at 8-byte aligned offset 24 in a fresh allocation.
    pub(crate) fn write_pmap_node_at(ptr: NonNull<RcHeader>, body: PMapNodeBody) {
        #[expect(
            unsafe_code,
            reason = "initializing PMapNodeBody at 8-byte aligned offset 24"
        )]
        // SAFETY: `PMapNode` layout reserves `size_of::<PMapNodeBody>()` bytes at offset 24.
        unsafe {
            ptr.as_ptr()
                .cast::<u8>()
                .add(HEADER_SIZE)
                .cast::<PMapNodeBody>()
                .write(body);
        }
    }

    /// Borrows [`PMapNodeBody`] from a live [`ObjTag::PMapNode`] allocation.
    #[inline]
    pub(crate) fn pmap_node_ref(&self, ptr: NonNull<RcHeader>) -> &PMapNodeBody {
        #[expect(
            unsafe_code,
            reason = "borrowing initialized PMapNodeBody from live PMapNode allocation"
        )]
        // SAFETY: `ptr` is a live `ObjTag::PMapNode` initialized at offset 24 (align 8).
        unsafe {
            &*ptr
                .as_ptr()
                .cast::<u8>()
                .add(HEADER_SIZE)
                .cast::<PMapNodeBody>()
        }
    }

    /// Mutably borrows [`PMapNodeBody`] from a uniquely owned [`ObjTag::PMapNode`].
    #[inline]
    pub(crate) fn pmap_node_mut(&mut self, ptr: NonNull<RcHeader>) -> &mut PMapNodeBody {
        #[expect(
            unsafe_code,
            reason = "mutably borrowing uniquely owned PMapNodeBody under &mut self"
        )]
        // SAFETY: `&mut self` grants exclusive access to live `PMapNode` initialized at offset 24.
        unsafe {
            &mut *ptr
                .as_ptr()
                .cast::<u8>()
                .add(HEADER_SIZE)
                .cast::<PMapNodeBody>()
        }
    }

    /// Initializes [`BytesSliceBody`] at 8-byte aligned offset 24 in a fresh allocation.
    pub(crate) fn write_bytes_slice_body_at(ptr: NonNull<RcHeader>, body: BytesSliceBody) {
        #[expect(
            unsafe_code,
            reason = "initializing BytesSliceBody at 8-byte aligned offset 24"
        )]
        // SAFETY: `BytesSlice` layout reserves `size_of::<BytesSliceBody>()` bytes at offset 24.
        unsafe {
            ptr.as_ptr()
                .cast::<u8>()
                .add(HEADER_SIZE)
                .cast::<BytesSliceBody>()
                .write(body);
        }
    }

    /// Borrows [`BytesSliceBody`] from a live [`ObjTag::BytesSlice`] allocation.
    #[inline]
    pub(crate) fn bytes_slice_body_ref(&self, ptr: NonNull<RcHeader>) -> &BytesSliceBody {
        #[expect(
            unsafe_code,
            reason = "borrowing initialized BytesSliceBody from live BytesSlice allocation"
        )]
        // SAFETY: `ptr` is a live `ObjTag::BytesSlice` initialized at offset 24 (align 8).
        unsafe {
            &*ptr
                .as_ptr()
                .cast::<u8>()
                .add(HEADER_SIZE)
                .cast::<BytesSliceBody>()
        }
    }

    /// Mutably borrows [`BytesSliceBody`] from a uniquely owned [`ObjTag::BytesSlice`].
    #[inline]
    pub(crate) fn bytes_slice_body_mut(&mut self, ptr: NonNull<RcHeader>) -> &mut BytesSliceBody {
        #[expect(
            unsafe_code,
            reason = "mutably borrowing uniquely owned BytesSliceBody under &mut self"
        )]
        // SAFETY: `&mut self` grants exclusive access to live `BytesSlice` initialized at offset 24.
        unsafe {
            &mut *ptr
                .as_ptr()
                .cast::<u8>()
                .add(HEADER_SIZE)
                .cast::<BytesSliceBody>()
        }
    }

    /// Initializes [`RangeBody`] at 8-byte aligned offset 24 in a fresh allocation.
    pub(crate) fn write_range_body_at(ptr: NonNull<RcHeader>, body: RangeBody) {
        #[expect(unsafe_code, reason = "initializing RangeBody at aligned offset 24")]
        // SAFETY: `Range` layout reserves `size_of::<RangeBody>()` bytes at offset 24.
        unsafe {
            Self::payload_ptr::<RangeBody>(ptr).write(body)
        };
    }

    /// Borrows [`RangeBody`] from a live [`ObjTag::Range`] allocation.
    #[inline]
    pub(crate) fn range_body_ref(&self, ptr: NonNull<RcHeader>) -> &RangeBody {
        #[expect(unsafe_code, reason = "borrowing live RangeBody at aligned offset 24")]
        // SAFETY: `ptr` is a live `ObjTag::Range` initialized at offset 24 (align 8).
        unsafe {
            &*Self::payload_ptr::<RangeBody>(ptr)
        }
    }

    /// Initializes [`PamSeqNodeBody`] immediately following [`RcHeader`].
    #[inline]
    pub(crate) fn write_pam_seq_node_at(ptr: NonNull<RcHeader>, body: PamSeqNodeBody) {
        #[expect(unsafe_code, reason = "writing PamSeqNodeBody into fresh PamSeqNode")]
        // SAFETY: `ptr` reserves `PamSeqNodeBody` at aligned offset 24.
        unsafe {
            Self::payload_ptr::<PamSeqNodeBody>(ptr).write(body)
        };
    }

    /// Borrows [`PamSeqNodeBody`] from a live [`ObjTag::PamSeqNode`] allocation.
    #[inline]
    pub(crate) fn pam_seq_node_ref(&self, ptr: NonNull<RcHeader>) -> &PamSeqNodeBody {
        #[expect(
            unsafe_code,
            reason = "borrowing live PamSeqNodeBody at aligned offset 24"
        )]
        // SAFETY: `ptr` is a live `ObjTag::PamSeqNode` initialized at offset 24 (align 8).
        unsafe {
            &*Self::payload_ptr::<PamSeqNodeBody>(ptr)
        }
    }

    #[inline]
    #[expect(
        unsafe_code,
        reason = "computing aligned payload pointer at HEADER_SIZE"
    )]
    unsafe fn payload_ptr<T>(ptr: NonNull<RcHeader>) -> *mut T {
        // SAFETY: Caller guarantees `ptr` points to a live allocation whose payload begins at `HEADER_SIZE`.
        unsafe { ptr.as_ptr().cast::<u8>().add(HEADER_SIZE).cast::<T>() }
    }

    /// Initializes trailing [`RtInterval`] slots at 8-byte aligned offset 24.
    pub(crate) fn write_interval_set_at(ptr: NonNull<RcHeader>, ivs: &[RtInterval]) {
        if ivs.is_empty() {
            return;
        }
        #[expect(
            unsafe_code,
            reason = "copying RtInterval slice into fresh IntervalSet"
        )]
        // SAFETY: `ptr` reserves `ivs.len()` `RtInterval` slots at offset 24.
        unsafe {
            std::ptr::copy_nonoverlapping(ivs.as_ptr(), Self::payload_ptr(ptr), ivs.len());
        }
    }

    /// Borrows the trailing [`RtInterval`] slice of a live [`ObjTag::IntervalSet`].
    #[inline]
    pub(crate) fn interval_set_slice_raw(
        &self,
        ptr: NonNull<RcHeader>,
        len: usize,
    ) -> &[RtInterval] {
        if len == 0 {
            return &[];
        }
        #[expect(unsafe_code, reason = "borrowing live trailing RtInterval slice")]
        // SAFETY: `ptr` is a live `ObjTag::IntervalSet` with `len` initialized entries at offset 24.
        unsafe {
            std::slice::from_raw_parts(Self::payload_ptr(ptr), len)
        }
    }

    /// Pushes all owned child heap pointers of `ptr` into `out` without aliasing `refcount`.
    pub(crate) fn push_children_into(
        &self,
        ptr: NonNull<RcHeader>,
        tag: ObjTag,
        out: &mut Vec<NonNull<RcHeader>>,
    ) {
        let push = |w: Word, dst: &mut Vec<NonNull<RcHeader>>| {
            if let Ok(child) = Self::ptr_of(w) {
                dst.push(child);
            }
        };
        match tag {
            ObjTag::BigInt
            | ObjTag::RopeLeaf
            | ObjTag::BytesBuf
            | ObjTag::Range
            | ObjTag::IntervalSet
            | ObjTag::FlatI64
            | ObjTag::FlatF64 => {}
            ObjTag::RopeConcat => {
                let body = self.concat_body_raw(ptr);
                push(body.left, out);
                push(body.right, out);
            }
            ObjTag::Tuple | ObjTag::Array | ObjTag::PVecNode => {
                let len = Self::header_len_raw(ptr) as usize;
                for &w in self.words_slice_raw(ptr, len) {
                    push(w, out);
                }
            }
            ObjTag::AtomPayload | ObjTag::PMap | ObjTag::PSet | ObjTag::PamSeq => {
                push(self.words_slice_raw(ptr, 1)[0], out);
            }
            ObjTag::Closure => {
                let len = Self::header_len_raw(ptr) as usize;
                for &w in self.closure_raw(ptr, len).1 {
                    push(w, out);
                }
            }
            ObjTag::Record => {
                let len = Self::header_len_raw(ptr) as usize;
                for f in self.record_slice_raw(ptr, len) {
                    push(f.value, out);
                }
            }
            ObjTag::PVecRoot => {
                let body = *self.pvec_root_ref(ptr);
                push(body.root, out);
                push(body.tail, out);
            }
            ObjTag::PMapNode => {
                let body = *self.pmap_node_ref(ptr);
                push(body.key, out);
                push(body.val, out);
                push(body.left, out);
                push(body.right, out);
            }
            ObjTag::PamSeqNode => {
                let body = *self.pam_seq_node_ref(ptr);
                push(body.val, out);
                push(body.left, out);
                push(body.right, out);
            }
            ObjTag::BytesSlice => {
                push(self.bytes_slice_body_ref(ptr).buf, out);
            }
            ObjTag::FlatMap => {
                let cap = Self::header_cap_raw(ptr) as usize;
                for slot in self.flat_map_slots_raw(ptr, cap) {
                    if slot.hash != 0 {
                        push(slot.key, out);
                        push(slot.val, out);
                    }
                }
            }
        }
    }
}
