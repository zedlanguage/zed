//! Flat unboxed `i64` / `f64` arrays ([`ObjTag::FlatI64`], [`ObjTag::FlatF64`]).
//!
//! # Layout
//! `[RcHeader (24 B) | [u64; cap]]`: the inline 8-byte-aligned scalar payload starts at
//! [`FLAT_PAYLOAD_OFFSET`] (`+24`) immediately after the header, with `len <= cap`
//! initialized elements and zero double-pointer indirection. Elements are raw scalars
//! (two's-complement `i64` bits or canonical-NaN IEEE-754 `f64` bits), so a flat array
//! owns no child [`Word`]s and is dropped in `O(1)`.
//!
//! # Value semantics
//! A flat array is observationally identical to an [`ObjTag::Array`] / persistent
//! vector holding the same `Word::int` / `Word::f64` elements: equality, ordering,
//! hashing, formatting, and indexing all go through the element [`Word`] view. Storing
//! a non-matching element (a `BigInt`, an `f64` into a `FlatI64`, a heap object, ...)
//! transparently promotes the array to a persistent vector (see [`RtHeap::flat_set`] /
//! [`RtHeap::flat_push`]).

#[path = "flat_slab.rs"]
pub(crate) mod flat_slab;

use std::ptr::NonNull;
use std::sync::atomic::AtomicU64;

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_raw::{HEADER_SIZE, len_to_u32};
use crate::word::{CANON_NAN_BITS, Word, tag};

/// Preallocation kind tag for unboxed [`ObjTag::FlatI64`] arrays (`8 B/elem`).
pub const ARRAY_PREALLOC_FLAT_I64: u8 = 0;

/// Preallocation kind tag for unboxed [`ObjTag::FlatF64`] arrays (`8 B/elem`).
pub const ARRAY_PREALLOC_FLAT_F64: u8 = 1;

/// Preallocation kind tag for boxed [`ObjTag::Array`] buffers (`16 B/elem`).
pub const ARRAY_PREALLOC_BOXED: u8 = 2;

/// Hard element-count ceiling for speculative loop-entry capacity preallocation (`4 Mi` elems).
pub const MAX_PREALLOC_CAP: usize = 1 << 22;

/// Byte offset of element `0` of a flat array (immediately after the 24-byte [`RcHeader`]).
pub const FLAT_PAYLOAD_OFFSET: usize = HEADER_SIZE;

/// Byte offset of the `u8` [`ObjTag`] discriminant inside [`RcHeader`].
pub const HEADER_TAG_OFFSET: usize = 8;

/// Byte offset of the `u32` logical length inside [`RcHeader`].
pub const HEADER_LEN_OFFSET: usize = 12;

/// Byte offset of the `u32` allocated capacity inside [`RcHeader`].
pub const HEADER_CAP_OFFSET: usize = 16;

const _: () = {
    assert!(FLAT_PAYLOAD_OFFSET == 24);
    assert!(std::mem::offset_of!(RcHeader, tag) == HEADER_TAG_OFFSET);
    assert!(std::mem::offset_of!(RcHeader, len) == HEADER_LEN_OFFSET);
    assert!(std::mem::offset_of!(RcHeader, cap) == HEADER_CAP_OFFSET);
    assert!(ObjTag::FlatI64 as u8 == 20);
    assert!(ObjTag::FlatF64 as u8 == 21);
};

/// Element kind of a flat unboxed array.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FlatKind {
    /// Inline two's-complement `i64` elements ([`ObjTag::FlatI64`]).
    I64,
    /// Inline canonical-NaN IEEE-754 `f64` elements ([`ObjTag::FlatF64`]).
    F64,
}

impl FlatKind {
    /// Returns the heap object tag storing elements of this kind.
    #[must_use]
    pub const fn obj_tag(self) -> ObjTag {
        match self {
            Self::I64 => ObjTag::FlatI64,
            Self::F64 => ObjTag::FlatF64,
        }
    }

    /// Classifies a heap object tag as a flat array kind.
    #[must_use]
    pub const fn of_tag(t: ObjTag) -> Option<Self> {
        match t {
            ObjTag::FlatI64 => Some(Self::I64),
            ObjTag::FlatF64 => Some(Self::F64),
            _ => None,
        }
    }

    /// Classifies an element word: inline `int` -> [`Self::I64`], `f64` -> [`Self::F64`].
    #[must_use]
    pub const fn of_word(w: Word) -> Option<Self> {
        match w.tag {
            tag::INT => Some(Self::I64),
            tag::F64 => Some(Self::F64),
            _ => None,
        }
    }

    /// Returns the raw payload bits of `w` when it is an element of this kind.
    #[must_use]
    pub const fn bits_of(self, w: Word) -> Option<u64> {
        match (self, w.tag) {
            (Self::I64, tag::INT) => Some(w.payload),
            (Self::F64, tag::F64) => Some(canon_f64_bits(w.payload)),
            _ => None,
        }
    }

    /// Reconstructs the element [`Word`] for raw payload `bits`.
    #[must_use]
    pub const fn word_of(self, bits: u64) -> Word {
        match self {
            Self::I64 => Word::int(bits.cast_signed()),
            Self::F64 => Word {
                tag: tag::F64,
                payload: canon_f64_bits(bits),
            },
        }
    }
}

/// Canonicalizes every IEEE-754 NaN bit pattern to [`CANON_NAN_BITS`].
#[must_use]
pub const fn canon_f64_bits(bits: u64) -> u64 {
    if f64::from_bits(bits).is_nan() {
        CANON_NAN_BITS
    } else {
        bits
    }
}

/// Borrowed metadata of a live flat array: `(kind, header ptr, len, cap)`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct FlatView {
    pub(crate) kind: FlatKind,
    pub(crate) ptr: NonNull<RcHeader>,
    pub(crate) len: usize,
    pub(crate) cap: usize,
}

/// Capacity after one amortized `2x` growth step from `len` (at least `4`, at least `len + 1`).
pub(crate) const fn grown_cap(len: usize) -> usize {
    let doubled = len.saturating_mul(2);
    let at_least = if doubled > len { doubled } else { len + 1 };
    if at_least < 4 { 4 } else { at_least }
}

impl RtHeap {
    /// Allocates a fresh flat array of `kind` with `cap >= bits.len()` and copies `bits`.
    pub(crate) fn flat_alloc_bits(
        &mut self,
        kind: FlatKind,
        bits: &[u64],
        cap: usize,
    ) -> Result<NonNull<RcHeader>, RtError> {
        let cap_u32 = len_to_u32(cap.max(bits.len()))?;
        let ptr = self.alloc_raw(RcHeader {
            refcount: AtomicU64::new(1),
            tag: kind.obj_tag(),
            aux: 0,
            flags: 0,
            len: len_to_u32(bits.len())?,
            cap: cap_u32,
            reserved: 0,
        })?;
        Self::flat_write_bits_at(ptr, 0, bits);
        Ok(ptr)
    }

    /// Copies `bits` into slots `start..start + bits.len()` of a flat allocation.
    pub(crate) fn flat_write_bits_at(ptr: NonNull<RcHeader>, start: usize, bits: &[u64]) {
        if bits.is_empty() {
            return;
        }
        #[expect(
            unsafe_code,
            reason = "initializing trailing u64 flat payload slots of an exclusively owned allocation"
        )]
        // SAFETY: The caller owns `ptr` exclusively (fresh allocation or `rc == 1` under
        // `&mut RtHeap`) with `cap >= start + bits.len()` u64 slots at 8-aligned offset 24.
        unsafe {
            let base = ptr
                .as_ptr()
                .cast::<u8>()
                .add(FLAT_PAYLOAD_OFFSET)
                .cast::<u64>();
            std::ptr::copy_nonoverlapping(bits.as_ptr(), base.add(start), bits.len());
        }
    }

    /// Overwrites the logical `len` header field of an exclusively owned flat array.
    pub(crate) fn flat_store_len_raw(ptr: NonNull<RcHeader>, len: u32) {
        #[expect(
            unsafe_code,
            reason = "writing the u32 len field of an exclusively owned flat array header"
        )]
        // SAFETY: The caller holds the only reference (`rc == 1`) under `&mut RtHeap`, so no
        // shared `&RcHeader` aliases the non-atomic `len` field at offset 12.
        unsafe {
            std::ptr::addr_of_mut!((*ptr.as_ptr()).len).write(len);
        }
    }

    /// Resolves `word` into a [`FlatView`], or [`RtError::TagMismatch`] if not flat.
    pub(crate) fn flat_view(&self, word: Word) -> Result<FlatView, RtError> {
        let (ptr, hdr) = self.live_ptr_and_header(word)?;
        let Some(kind) = FlatKind::of_tag(hdr.tag) else {
            return Err(RtError::TagMismatch {
                expected: ObjTag::FlatI64,
                actual: hdr.tag,
            });
        };
        Ok(FlatView {
            kind,
            ptr,
            len: hdr.len as usize,
            cap: hdr.cap as usize,
        })
    }

    /// Returns the flat element kind of `word`, or `None` for scalars and non-flat objects.
    #[must_use]
    pub(crate) fn flat_kind_inner(&self, word: Word) -> Option<FlatKind> {
        if word.is_scalar() {
            return None;
        }
        self.flat_view(word).ok().map(|v| v.kind)
    }

    /// Borrows the raw `u64` element bits of a live flat array (zero copy).
    pub(crate) fn flat_bits_raw(&self, ptr: NonNull<RcHeader>, len: usize) -> &[u64] {
        if len == 0 {
            return &[];
        }
        #[expect(
            unsafe_code,
            reason = "borrowing initialized trailing u64 flat payload of a live allocation"
        )]
        // SAFETY: `ptr` is a live flat array with `len <= cap` initialized u64 slots at
        // 8-aligned offset 24 that stay immutable while `&self` is borrowed.
        unsafe {
            let base = ptr
                .as_ptr()
                .cast::<u8>()
                .add(FLAT_PAYLOAD_OFFSET)
                .cast::<u64>();
            std::slice::from_raw_parts(base, len)
        }
    }

    /// Mutably borrows the initialized `u64` element bits of a uniquely owned flat array.
    pub(crate) fn flat_bits_mut_raw(&mut self, ptr: NonNull<RcHeader>, len: usize) -> &mut [u64] {
        #[expect(
            unsafe_code,
            reason = "mutably borrowing initialized trailing u64 flat payload under &mut self"
        )]
        // SAFETY: `&mut self` plus caller-verified `rc == 1` grants exclusive access to the
        // `len` initialized u64 slots at 8-aligned offset 24.
        unsafe {
            let base = ptr
                .as_ptr()
                .cast::<u8>()
                .add(FLAT_PAYLOAD_OFFSET)
                .cast::<u64>();
            std::slice::from_raw_parts_mut(base, len)
        }
    }

    /// Returns `(kind, element bits)` of a live flat array (zero copy).
    pub(crate) fn flat_bits_inner(&self, word: Word) -> Result<(FlatKind, &[u64]), RtError> {
        let v = self.flat_view(word)?;
        Ok((v.kind, self.flat_bits_raw(v.ptr, v.len)))
    }

    /// Borrows the elements of a live [`ObjTag::FlatI64`] as a zero-copy `&[i64]`.
    pub(crate) fn flat_i64_slice_inner(&self, word: Word) -> Result<&[i64], RtError> {
        let v = self.expect_flat(word, FlatKind::I64)?;
        if v.len == 0 {
            return Ok(&[]);
        }
        #[expect(
            unsafe_code,
            reason = "reinterpreting initialized u64 flat payload as same-layout i64 slice"
        )]
        // SAFETY: `i64` and `u64` share size and alignment; the `len` slots are initialized.
        Ok(unsafe {
            let base = v
                .ptr
                .as_ptr()
                .cast::<u8>()
                .add(FLAT_PAYLOAD_OFFSET)
                .cast::<i64>();
            std::slice::from_raw_parts(base, v.len)
        })
    }

    /// Borrows the elements of a live [`ObjTag::FlatF64`] as a zero-copy `&[f64]`.
    pub(crate) fn flat_f64_slice_inner(&self, word: Word) -> Result<&[f64], RtError> {
        let v = self.expect_flat(word, FlatKind::F64)?;
        if v.len == 0 {
            return Ok(&[]);
        }
        #[expect(
            unsafe_code,
            reason = "reinterpreting initialized u64 flat payload as same-layout f64 slice"
        )]
        // SAFETY: `f64` and `u64` share size and alignment; the `len` slots are initialized.
        Ok(unsafe {
            let base = v
                .ptr
                .as_ptr()
                .cast::<u8>()
                .add(FLAT_PAYLOAD_OFFSET)
                .cast::<f64>();
            std::slice::from_raw_parts(base, v.len)
        })
    }

    fn expect_flat(&self, word: Word, kind: FlatKind) -> Result<FlatView, RtError> {
        let v = self.flat_view(word)?;
        if v.kind != kind {
            return Err(RtError::TagMismatch {
                expected: kind.obj_tag(),
                actual: v.kind.obj_tag(),
            });
        }
        Ok(v)
    }

    /// Returns the logical element count of a live flat array.
    pub(crate) fn flat_len_inner(&self, word: Word) -> Result<u64, RtError> {
        Ok(self.flat_view(word)?.len as u64)
    }

    /// Reads element `idx` of a live flat array as an (unretained, scalar) [`Word`].
    pub(crate) fn flat_get_inner(&self, word: Word, idx: u64) -> Result<Word, RtError> {
        let v = self.flat_view(word)?;
        let i = usize::try_from(idx).unwrap_or(usize::MAX);
        self.flat_bits_raw(v.ptr, v.len)
            .get(i)
            .map(|&b| v.kind.word_of(b))
            .ok_or(RtError::OutOfBounds {
                index: i,
                len: v.len,
            })
    }

    /// Reads element `idx` of an already-validated flat array header pointer.
    pub(crate) fn flat_get_ptr(&self, ptr: NonNull<RcHeader>, idx: usize) -> Word {
        let hdr = self.header_ref(ptr);
        let kind = FlatKind::of_tag(hdr.tag).unwrap_or(FlatKind::I64);
        self.flat_bits_raw(ptr, hdr.len as usize)
            .get(idx)
            .map_or_else(Word::unit, |&b| kind.word_of(b))
    }

    /// Materializes every element of a live flat array as scalar [`Word`]s.
    pub(crate) fn flat_to_words_inner(&self, word: Word) -> Result<Vec<Word>, RtError> {
        let (kind, bits) = self.flat_bits_inner(word)?;
        Ok(bits.iter().map(|&b| kind.word_of(b)).collect())
    }

    /// Allocates a flat array from `items` when it is non-empty and every element is an
    /// inline `int` (-> [`ObjTag::FlatI64`]) or every element is an `f64`
    /// (-> [`ObjTag::FlatF64`]); returns `Ok(None)` otherwise (mixed, empty, or heap).
    pub(crate) fn alloc_flat_from_words_inner(
        &mut self,
        items: &[Word],
    ) -> Result<Option<Word>, RtError> {
        let Some(kind) = items.first().and_then(|&w| FlatKind::of_word(w)) else {
            return Ok(None);
        };
        if items.len() <= flat_slab::FLAT_SLAB_MAX_CAP as usize {
            let mut stack = [0u64; flat_slab::FLAT_SLAB_MAX_CAP as usize];
            for (dst, &w) in stack.iter_mut().zip(items.iter()) {
                let Some(b) = kind.bits_of(w) else {
                    return Ok(None);
                };
                *dst = b;
            }
            let ptr = self.flat_alloc_bits(kind, &stack[..items.len()], items.len())?;
            return Ok(Some(Self::word_from_ptr(ptr)));
        }
        let mut bits = Vec::with_capacity(items.len());
        for &w in items {
            let Some(b) = kind.bits_of(w) else {
                return Ok(None);
            };
            bits.push(b);
        }
        let ptr = self.flat_alloc_bits(kind, &bits, bits.len())?;
        Ok(Some(Self::word_from_ptr(ptr)))
    }

    /// Allocates a [`ObjTag::FlatI64`] holding `items` with capacity `max(cap, items.len())`.
    pub fn alloc_flat_i64(&mut self, items: &[i64], cap: usize) -> Result<Word, RtError> {
        let bits: Vec<u64> = items.iter().map(|&x| x.cast_unsigned()).collect();
        let ptr = self.flat_alloc_bits(FlatKind::I64, &bits, cap)?;
        Ok(Self::word_from_ptr(ptr))
    }

    /// Allocates a [`ObjTag::FlatF64`] holding `items` (NaNs canonicalized) with capacity
    /// `max(cap, items.len())`.
    pub fn alloc_flat_f64(&mut self, items: &[f64], cap: usize) -> Result<Word, RtError> {
        let bits: Vec<u64> = items.iter().map(|&x| canon_f64_bits(x.to_bits())).collect();
        let ptr = self.flat_alloc_bits(FlatKind::F64, &bits, cap)?;
        Ok(Self::word_from_ptr(ptr))
    }

    /// `array_make(len, init)`: allocates a flat array of `len` copies of `init` when `init`
    /// is an inline `int` or `f64`; returns `Ok(None)` for any other `init`.
    pub fn alloc_flat_filled(&mut self, len: usize, init: Word) -> Result<Option<Word>, RtError> {
        let Some(kind) = FlatKind::of_word(init) else {
            return Ok(None);
        };
        let b = match kind {
            FlatKind::I64 => init.payload,
            FlatKind::F64 => canon_f64_bits(init.payload),
        };
        let len_u32 = len_to_u32(len)?;
        let ptr = self.flat_alloc_bits(kind, &[], len)?;
        Self::flat_fill_raw(ptr, len, b);
        Self::flat_store_len_raw(ptr, len_u32);
        Ok(Some(Self::word_from_ptr(ptr)))
    }

    /// Writes `bits` into slots `0..len` of a fresh flat allocation with `cap >= len`.
    fn flat_fill_raw(ptr: NonNull<RcHeader>, len: usize, bits: u64) {
        #[expect(
            unsafe_code,
            reason = "initializing trailing u64 flat payload slots of a fresh allocation"
        )]
        // SAFETY: `ptr` is a fresh exclusively owned allocation with `cap >= len` u64 slots
        // starting at 8-aligned offset 24.
        unsafe {
            let base = ptr
                .as_ptr()
                .cast::<u8>()
                .add(FLAT_PAYLOAD_OFFSET)
                .cast::<u64>();
            for i in 0..len {
                base.add(i).write(bits);
            }
        }
    }

    /// Clamps a speculative preallocation capacity `requested` to `MAX_PREALLOC_CAP` and at most
    /// half of the remaining heap memory budget so adversarial huge trip counts never trigger
    /// false OOM on loop entry.
    #[must_use]
    pub(crate) fn clamped_prealloc_cap(&self, elem_bytes: usize, requested: usize) -> usize {
        if requested == 0 {
            return 0;
        }
        let mut cap = requested.min(MAX_PREALLOC_CAP);
        if let Some(rem) = self.remaining_budget() {
            let Some(usable) = rem.checked_sub(HEADER_SIZE) else {
                return 0;
            };
            let denom = elem_bytes.saturating_mul(2).max(1);
            cap = cap.min(usable / denom);
        }
        cap
    }

    /// Allocates an empty (`len = 0`) array of `kind` (`0` = `FlatI64`, `1` = `FlatF64`,
    /// `2` = boxed `Array`) with budget-clamped capacity `cap` for loop-builder preallocation.
    pub(crate) fn alloc_array_with_capacity_inner(
        &mut self,
        kind: u8,
        requested_cap: usize,
    ) -> Result<Word, RtError> {
        let (tag, elem_bytes) = match kind {
            ARRAY_PREALLOC_FLAT_I64 => (ObjTag::FlatI64, std::mem::size_of::<u64>()),
            ARRAY_PREALLOC_FLAT_F64 => (ObjTag::FlatF64, std::mem::size_of::<u64>()),
            _ => (ObjTag::Array, std::mem::size_of::<Word>()),
        };
        let cap = self.clamped_prealloc_cap(elem_bytes, requested_cap);
        let cap_u32 = len_to_u32(cap)?;
        let ptr = self.alloc_raw(RcHeader {
            refcount: AtomicU64::new(1),
            tag,
            aux: 0,
            flags: 0,
            len: 0,
            cap: cap_u32,
            reserved: 0,
        })?;
        Ok(Self::word_from_ptr(ptr))
    }
}
