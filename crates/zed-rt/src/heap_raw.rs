//! Contiguous `[RcHeader | payload]` layout calculation and raw payload accessors
//! shared by [`crate::heap::RtHeap`].

use std::alloc::Layout;
use std::ptr::NonNull;

use thiserror::Error;

use crate::heap::{ObjTag, RcHeader, RopeConcatBody, RtHeap};
use crate::heap_coll::{BytesSliceBody, PMapNodeBody, PVecRootBody, PamSeqNodeBody, RangeBody};
use crate::record::RecordField;
use crate::word::Word;

/// Runtime error returned by checked heap, rope, and object operations.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum RtError {
    /// Expected a heap pointer word, received a scalar or null pointer.
    #[error("expected heap pointer word, got tag {tag}")]
    NotHeapPtr {
        /// Tag observed on the input [`Word`].
        tag: u64,
    },
    /// Heap object had a different [`ObjTag`] than required by the operation.
    #[error("object tag mismatch: expected {expected:?}, got {actual:?}")]
    TagMismatch {
        /// Expected object tag.
        expected: ObjTag,
        /// Actual object tag found in the header.
        actual: ObjTag,
    },
    /// Reference count reached zero or overflowed `u64::MAX`.
    #[error("invalid reference count state: {reason}")]
    RefCount {
        /// Description of the invalid reference-count transition.
        reason: &'static str,
    },
    /// Index was out of bounds for the container or string.
    #[error("index {index} out of bounds for length {len}")]
    OutOfBounds {
        /// Requested index.
        index: usize,
        /// Actual container/string length.
        len: usize,
    },
    /// Byte slice was not valid UTF-8 or split index was not a char boundary.
    #[error("invalid UTF-8 boundary or encoding at byte offset {offset}")]
    InvalidUtf8 {
        /// Offending byte offset.
        offset: usize,
    },
    /// Memory budget exceeded, layout overflowed, or system allocation returned null.
    #[error("allocation failed for {bytes} bytes")]
    OutOfMemory {
        /// Requested allocation size in bytes.
        bytes: usize,
    },
    /// Invalid range specification (e.g., zero step or unbounded length query).
    #[error("invalid range operation: {reason}")]
    InvalidRange {
        /// Description of the invalid range condition.
        reason: &'static str,
    },
}

pub(crate) const HEADER_SIZE: usize = std::mem::size_of::<RcHeader>();
pub(crate) const HEADER_ALIGN: usize = std::mem::align_of::<RcHeader>();
pub(crate) const CLOSURE_WORDS_OFFSET: usize = HEADER_SIZE + std::mem::size_of::<u64>();

const _: () = {
    assert!(HEADER_SIZE == 24);
    assert!(HEADER_ALIGN == 8);
    assert!(std::mem::size_of::<RopeConcatBody>() == 64);
    assert!(std::mem::align_of::<RopeConcatBody>() == 8);
    assert!(std::mem::size_of::<RecordField>() == 24);
    assert!(std::mem::align_of::<RecordField>() == 8);
    assert!(CLOSURE_WORDS_OFFSET == 32);
};

/// Converts a host `usize` element/byte count to `u32`, returning [`RtError::OutOfMemory`]
/// on overflow.
pub(crate) fn len_to_u32(len: usize) -> Result<u32, RtError> {
    match u32::try_from(len) {
        Ok(n) => Ok(n),
        Err(_) => Err(RtError::OutOfMemory { bytes: len }),
    }
}

/// Computes the exact contiguous [`Layout`] for an object with `(tag, cap)`.
pub fn object_layout(tag: ObjTag, cap: u32) -> Result<Layout, RtError> {
    let cap_usize = cap as usize;
    let payload_bytes = match tag {
        ObjTag::BigInt | ObjTag::FlatI64 | ObjTag::FlatF64 => {
            cap_usize.checked_mul(std::mem::size_of::<u64>())
        }
        ObjTag::RopeLeaf | ObjTag::BytesBuf => Some(cap_usize),
        ObjTag::RopeConcat => Some(std::mem::size_of::<RopeConcatBody>()),
        ObjTag::Tuple | ObjTag::Array | ObjTag::PVecNode => {
            cap_usize.checked_mul(std::mem::size_of::<Word>())
        }
        ObjTag::AtomPayload | ObjTag::PMap | ObjTag::PSet | ObjTag::PamSeq => {
            Some(std::mem::size_of::<Word>())
        }
        ObjTag::Closure => cap_usize
            .checked_mul(std::mem::size_of::<Word>())
            .and_then(|n| n.checked_add(std::mem::size_of::<u64>())),
        ObjTag::Record => cap_usize.checked_mul(std::mem::size_of::<RecordField>()),
        ObjTag::PVecRoot => Some(std::mem::size_of::<PVecRootBody>()),
        ObjTag::PMapNode => Some(std::mem::size_of::<PMapNodeBody>()),
        ObjTag::PamSeqNode => Some(std::mem::size_of::<PamSeqNodeBody>()),
        ObjTag::BytesSlice => Some(std::mem::size_of::<BytesSliceBody>()),
        ObjTag::Range => Some(std::mem::size_of::<RangeBody>()),
        ObjTag::IntervalSet => {
            cap_usize.checked_mul(std::mem::size_of::<crate::interval_set::RtInterval>())
        }
        ObjTag::FlatMap => {
            cap_usize.checked_mul(std::mem::size_of::<crate::map_fast::FlatMapSlot>())
        }
    }
    .ok_or(RtError::OutOfMemory { bytes: usize::MAX })?;
    let total = HEADER_SIZE
        .checked_add(payload_bytes)
        .ok_or(RtError::OutOfMemory { bytes: usize::MAX })?;
    match Layout::from_size_align(total, HEADER_ALIGN) {
        Ok(layout) => Ok(layout),
        Err(_) => Err(RtError::OutOfMemory { bytes: total }),
    }
}

impl RtHeap {
    /// Reads the trailing `[Word; len]` payload of a `Tuple`, `Array`, or `AtomPayload`.
    pub(crate) fn words_slice_raw(&self, ptr: NonNull<RcHeader>, len: usize) -> &[Word] {
        #[expect(
            unsafe_code,
            reason = "borrowing aligned trailing [Word; len] payload after RcHeader"
        )]
        // SAFETY: Payload starts at byte offset 24 (align 8) and `len <= cap` was
        // allocated and initialized at construction.
        unsafe {
            let base = ptr.as_ptr().cast::<u8>().add(HEADER_SIZE).cast::<Word>();
            std::slice::from_raw_parts(base, len)
        }
    }

    /// Mutably borrows trailing `[Word; len]` of an already-initialized live object
    /// during unique Perceus in-place reuse.
    pub(crate) fn words_slice_mut_raw(
        &mut self,
        ptr: NonNull<RcHeader>,
        len: usize,
    ) -> &mut [Word] {
        #[expect(
            unsafe_code,
            reason = "mutably borrowing initialized trailing [Word; len] under &mut self"
        )]
        // SAFETY: `&mut self` guarantees exclusive access, offset 24 is 8-byte aligned,
        // and all `len` trailing `Word` slots were already initialized at construction.
        unsafe {
            let base = ptr.as_ptr().cast::<u8>().add(HEADER_SIZE).cast::<Word>();
            std::slice::from_raw_parts_mut(base, len)
        }
    }

    /// Initializes trailing `Word` slot `idx` in a freshly allocated `Tuple`/`Array`
    /// without forming `&mut [Word]` over uninitialized memory.
    pub(crate) fn write_word_at(ptr: NonNull<RcHeader>, idx: usize, word: Word) {
        #[expect(
            unsafe_code,
            reason = "initializing one trailing Word slot via raw pointer write on fresh allocation"
        )]
        // SAFETY: Caller allocated capacity > `idx` starting at 8-byte aligned offset 24.
        unsafe {
            let base = ptr.as_ptr().cast::<u8>().add(HEADER_SIZE).cast::<Word>();
            base.add(idx).write(word);
        }
    }

    /// Writes trailing `[Word]` slice into a fresh `Tuple`/`Array`/`AtomPayload` allocation.
    pub(crate) fn write_words_at(ptr: NonNull<RcHeader>, items: &[Word]) {
        #[expect(
            unsafe_code,
            reason = "initializing trailing [Word] payload immediately after fresh RcHeader allocation"
        )]
        // SAFETY: Caller allocated capacity >= `items.len()` starting at offset 24 (align 8).
        unsafe {
            let base = ptr.as_ptr().cast::<u8>().add(HEADER_SIZE).cast::<Word>();
            std::ptr::copy_nonoverlapping(items.as_ptr(), base, items.len());
        }
    }

    /// Writes trailing bytes at byte `offset` inside a fresh `RopeLeaf` or `BytesBuf` allocation.
    pub(crate) fn write_bytes_at_offset(ptr: NonNull<RcHeader>, offset: usize, bytes: &[u8]) {
        #[expect(
            unsafe_code,
            reason = "initializing trailing byte slice at caller-validated offset in fresh allocation"
        )]
        // SAFETY: Caller allocated capacity >= `offset + bytes.len()` starting at offset 24.
        unsafe {
            let base = ptr.as_ptr().cast::<u8>().add(HEADER_SIZE + offset);
            std::ptr::copy_nonoverlapping(bytes.as_ptr(), base, bytes.len());
        }
    }

    /// Writes trailing UTF-8 bytes into a fresh `RopeLeaf` allocation.
    pub(crate) fn write_bytes_at(ptr: NonNull<RcHeader>, bytes: &[u8]) {
        Self::write_bytes_at_offset(ptr, 0, bytes);
    }

    /// Reads trailing UTF-8 bytes of a live `RopeLeaf` object.
    #[inline]
    pub(crate) fn bytes_slice_raw(&self, ptr: NonNull<RcHeader>, len: usize) -> &[u8] {
        #[expect(
            unsafe_code,
            reason = "borrowing immutable UTF-8 bytes from a live RopeLeaf allocation"
        )]
        // SAFETY: `len <= cap` bytes were initialized in `RopeLeaf` at offset 24.
        unsafe {
            let base = ptr.as_ptr().cast::<u8>().add(HEADER_SIZE);
            std::slice::from_raw_parts(base, len)
        }
    }

    /// Writes [`RopeConcatBody`] into a fresh `RopeConcat` allocation.
    pub(crate) fn write_concat_at(ptr: NonNull<RcHeader>, body: RopeConcatBody) {
        #[expect(
            unsafe_code,
            reason = "initializing RopeConcatBody at 8-byte aligned offset 24"
        )]
        // SAFETY: `RopeConcat` layout reserves `size_of::<RopeConcatBody>()` bytes at offset 24.
        unsafe {
            let dst = ptr
                .as_ptr()
                .cast::<u8>()
                .add(HEADER_SIZE)
                .cast::<RopeConcatBody>();
            dst.write(body);
        }
    }

    /// Borrows [`RopeConcatBody`] by reference from a live `RopeConcat` allocation
    /// (zero 64-byte copy on hot indexing/traversal paths).
    #[inline]
    pub(crate) fn concat_body_ref(&self, ptr: NonNull<RcHeader>) -> &RopeConcatBody {
        #[expect(
            unsafe_code,
            reason = "borrowing immutable initialized RopeConcatBody from live RopeConcat allocation"
        )]
        // SAFETY: `ptr` is a live `ObjTag::RopeConcat` whose body was initialized at offset 24
        // (8-byte aligned) and remains immutable for the lifetime of `&self`.
        unsafe {
            let src = ptr
                .as_ptr()
                .cast::<u8>()
                .add(HEADER_SIZE)
                .cast::<RopeConcatBody>();
            &*src
        }
    }

    /// Reads [`RopeConcatBody`] by value from a live `RopeConcat` allocation.
    #[inline]
    pub(crate) fn concat_body_raw(&self, ptr: NonNull<RcHeader>) -> RopeConcatBody {
        *self.concat_body_ref(ptr)
    }

    /// Writes `BigInt` limbs into a fresh `BigInt` allocation.
    pub(crate) fn write_limbs_at(ptr: NonNull<RcHeader>, limbs: &[u64]) {
        #[expect(
            unsafe_code,
            reason = "initializing BigInt u64 limbs at 8-byte aligned offset 24"
        )]
        // SAFETY: Caller allocated `cap >= limbs.len()` u64 limbs starting at offset 24.
        unsafe {
            let base = ptr.as_ptr().cast::<u8>().add(HEADER_SIZE).cast::<u64>();
            std::ptr::copy_nonoverlapping(limbs.as_ptr(), base, limbs.len());
        }
    }

    /// Reads `BigInt` limbs from a live `BigInt` allocation.
    pub(crate) fn limbs_slice_raw(&self, ptr: NonNull<RcHeader>, len: usize) -> &[u64] {
        #[expect(
            unsafe_code,
            reason = "borrowing immutable u64 limbs from live BigInt allocation"
        )]
        // SAFETY: `len <= cap` u64 limbs were initialized starting at offset 24.
        unsafe {
            let base = ptr.as_ptr().cast::<u8>().add(HEADER_SIZE).cast::<u64>();
            std::slice::from_raw_parts(base, len)
        }
    }

    /// Writes closure `fn_ptr` and captures into a fresh `Closure` allocation.
    pub(crate) fn write_closure_at(ptr: NonNull<RcHeader>, fn_ptr: usize, captures: &[Word]) {
        #[expect(
            unsafe_code,
            reason = "initializing closure fn_ptr (offset 24) and captures (offset 32)"
        )]
        // SAFETY: `Closure` layout allocates 8 bytes at offset 24 plus `cap` Words at offset 32.
        unsafe {
            let raw = ptr.as_ptr().cast::<u8>();
            raw.add(HEADER_SIZE).cast::<u64>().write(fn_ptr as u64);
            let caps = raw.add(CLOSURE_WORDS_OFFSET).cast::<Word>();
            std::ptr::copy_nonoverlapping(captures.as_ptr(), caps, captures.len());
        }
    }

    /// Reads `(fn_ptr, captures)` from a live `Closure` allocation.
    pub(crate) fn closure_raw(&self, ptr: NonNull<RcHeader>, len: usize) -> (usize, &[Word]) {
        #[expect(
            unsafe_code,
            reason = "reading closure fn_ptr and immutable captures from live Closure allocation"
        )]
        // SAFETY: `ptr` is a live `Closure` initialized with `fn_ptr` and `len` capture Words.
        unsafe {
            let raw = ptr.as_ptr().cast::<u8>();
            let fn_ptr = raw.add(HEADER_SIZE).cast::<u64>().read() as usize;
            let caps =
                std::slice::from_raw_parts(raw.add(CLOSURE_WORDS_OFFSET).cast::<Word>(), len);
            (fn_ptr, caps)
        }
    }

    /// Reads the trailing `[RecordField; len]` slice of a live `Record` allocation.
    pub(crate) fn record_slice_raw(&self, ptr: NonNull<RcHeader>, len: usize) -> &[RecordField] {
        #[expect(
            unsafe_code,
            reason = "borrowing aligned trailing [RecordField; len] payload after RcHeader"
        )]
        // SAFETY: Payload starts at 8-byte aligned offset 24 and `len <= cap` entries
        // were initialized at construction.
        unsafe {
            let base = ptr
                .as_ptr()
                .cast::<u8>()
                .add(HEADER_SIZE)
                .cast::<RecordField>();
            std::slice::from_raw_parts(base, len)
        }
    }

    /// Mutably borrows trailing `[RecordField; len]` of a uniquely-owned live `Record`.
    pub(crate) fn record_slice_mut_raw(
        &mut self,
        ptr: NonNull<RcHeader>,
        len: usize,
    ) -> &mut [RecordField] {
        #[expect(
            unsafe_code,
            reason = "mutably borrowing initialized trailing [RecordField; len] under &mut self"
        )]
        // SAFETY: `&mut self` grants exclusive access, offset 24 is 8-byte aligned,
        // and all `len` trailing `RecordField` entries were initialized at construction.
        unsafe {
            let base = ptr
                .as_ptr()
                .cast::<u8>()
                .add(HEADER_SIZE)
                .cast::<RecordField>();
            std::slice::from_raw_parts_mut(base, len)
        }
    }

    /// Initializes trailing `[RecordField]` payload in a freshly allocated `Record`.
    pub(crate) fn write_record_fields_at(ptr: NonNull<RcHeader>, fields: &[RecordField]) {
        #[expect(
            unsafe_code,
            reason = "initializing trailing [RecordField] payload immediately after fresh RcHeader"
        )]
        // SAFETY: Caller allocated capacity >= `fields.len()` starting at 8-byte aligned offset 24.
        unsafe {
            let base = ptr
                .as_ptr()
                .cast::<u8>()
                .add(HEADER_SIZE)
                .cast::<RecordField>();
            std::ptr::copy_nonoverlapping(fields.as_ptr(), base, fields.len());
        }
    }

    /// Initializes one trailing `RecordField` slot at `idx` in a freshly allocated `Record`.
    pub(crate) fn write_record_field_at(ptr: NonNull<RcHeader>, idx: usize, field: RecordField) {
        #[expect(
            unsafe_code,
            reason = "initializing one trailing RecordField slot via raw write on fresh allocation"
        )]
        // SAFETY: Caller allocated capacity > `idx` starting at 8-byte aligned offset 24.
        unsafe {
            let base = ptr
                .as_ptr()
                .cast::<u8>()
                .add(HEADER_SIZE)
                .cast::<RecordField>();
            base.add(idx).write(field);
        }
    }

    /// Reads the [`RcHeader`] of a live heap object (unsafe-contract counterpart for FFI callers).
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, its payload must point to a live [`RcHeader`] allocated by `self`.
    #[expect(unsafe_code, reason = "unsafe-contract FFI raw heap header accessor")]
    pub unsafe fn header_raw(&self, word: Word) -> Result<&RcHeader, RtError> {
        self.header_inner(word)
    }

    /// Increments the reference count of `word` (unsafe-contract counterpart for FFI callers).
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, its payload must point to a live [`RcHeader`] allocated by `self`.
    #[expect(
        unsafe_code,
        reason = "unsafe-contract FFI raw heap refcount increment"
    )]
    pub unsafe fn inc_rc_raw(&mut self, word: Word) -> Result<(), RtError> {
        self.inc_rc_inner(word)
    }

    /// Decrements the reference count of `word` (unsafe-contract counterpart for FFI callers).
    ///
    /// # Safety
    /// If `word.is_heap_ptr()`, its payload must point to a live [`RcHeader`] owned by the caller.
    #[expect(
        unsafe_code,
        reason = "unsafe-contract FFI raw heap refcount decrement"
    )]
    pub unsafe fn dec_rc_raw(&mut self, word: Word) -> Result<(), RtError> {
        self.dec_rc_inner(word)
    }

    /// Updates one [`Word`] slot of a `Tuple` or `Array` in place when unique (`O(1)`),
    /// or allocates a shallow copy when shared (`refcount > 1`).
    pub(crate) fn set_word_slot_or_reuse(
        &mut self,
        old: Word,
        expected: ObjTag,
        idx: usize,
        new_val: Word,
    ) -> Result<Word, RtError> {
        let (ptr, len_u32) = {
            let (ptr, hdr) = self.live_ptr_and_header(old)?;
            if hdr.tag != expected {
                return Err(RtError::TagMismatch {
                    expected,
                    actual: hdr.tag,
                });
            }
            (ptr, hdr.len)
        };
        let len = len_u32 as usize;
        if idx >= len {
            return Err(RtError::OutOfBounds { index: idx, len });
        }
        // Increment `new_val` BEFORE inspecting uniqueness so self-set (`new_val == old`)
        // sees `refcount == 2` and clones instead of building an uncollectable RC cycle.
        self.inc_rc_inner(new_val)?;
        if self.is_unique_inner(old) {
            let prev = {
                let slice = self.words_slice_mut_raw(ptr, len);
                let prev = slice[idx];
                slice[idx] = new_val;
                prev
            };
            self.bump_reuse_count();
            self.release_live(prev);
            return Ok(old);
        }
        let fresh = match self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: expected,
            aux: 0,
            flags: 0,
            len: len_u32,
            cap: len_u32,
            reserved: 0,
        }) {
            Ok(f) => f,
            Err(err) => {
                self.release_live(new_val);
                return Err(err);
            }
        };
        for i in 0..len {
            let item = if i == idx {
                new_val
            } else {
                let existing = self.words_slice_raw(ptr, len)[i];
                self.retain_live(existing);
                existing
            };
            Self::write_word_at(fresh, i, item);
        }
        self.release_live(old);
        Ok(Self::word_from_ptr(fresh))
    }
}
