//! Heap-allocated compound runtime objects: tuples, arrays, boxed arbitrary-precision
//! integers, tagged failure atom payloads, and closures.
//!
//! All functions in this module are 100% safe Rust layered over [`RtHeap`]'s audited
//! contiguous RC primitives.

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_raw::len_to_u32;
use crate::word::Word;

impl RtHeap {
    fn validate_words(&self, items: &[Word]) -> Result<(), RtError> {
        for &w in items {
            if !w.is_scalar() {
                self.header_inner(w)?;
            }
        }
        Ok(())
    }

    fn retain_all(&mut self, items: &[Word]) {
        for &w in items {
            self.retain_live(w);
        }
    }

    /// Allocates an immutable [`ObjTag::Tuple`] copying `items` and retaining every
    /// heap child reference.
    pub(crate) fn alloc_tuple_inner(&mut self, items: &[Word]) -> Result<Word, RtError> {
        self.alloc_word_seq(ObjTag::Tuple, items)
    }

    /// Allocates an immutable [`ObjTag::Tuple`] taking direct ownership of already-owned
    /// `items` without an `inc_rc` + `dec_rc` round-trip (releasing `items` on error).
    pub(crate) fn alloc_tuple_moving_inner(&mut self, items: &[Word]) -> Result<Word, RtError> {
        let res = (|| {
            self.validate_words(items)?;
            let len_u32 = len_to_u32(items.len())?;
            let ptr = self.alloc_raw(RcHeader {
                refcount: std::sync::atomic::AtomicU64::new(1),
                tag: ObjTag::Tuple,
                aux: 0,
                flags: 0,
                len: len_u32,
                cap: len_u32,
                reserved: 0,
            })?;
            Self::write_words_at(ptr, items);
            Ok(Self::word_from_ptr(ptr))
        })();
        if res.is_err() {
            for &w in items {
                self.release_live(w);
            }
        }
        res
    }

    /// Allocates a flat [`ObjTag::Array`] copying `items` and retaining every
    /// heap child reference.
    pub(crate) fn alloc_array_inner(&mut self, items: &[Word]) -> Result<Word, RtError> {
        self.alloc_word_seq(ObjTag::Array, items)
    }

    fn alloc_word_seq(&mut self, tag: ObjTag, items: &[Word]) -> Result<Word, RtError> {
        self.validate_words(items)?;
        let len_u32 = len_to_u32(items.len())?;
        let ptr = self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag,
            aux: 0,
            flags: 0,
            len: len_u32,
            cap: len_u32,
            reserved: 0,
        })?;
        self.retain_all(items);
        Self::write_words_at(ptr, items);
        Ok(Self::word_from_ptr(ptr))
    }

    /// Returns the elements of a live [`ObjTag::Tuple`].
    pub(crate) fn tuple_items_inner(&self, word: Word) -> Result<&[Word], RtError> {
        self.word_seq_items(word, ObjTag::Tuple)
    }

    /// Returns the elements of a live [`ObjTag::Array`].
    pub(crate) fn array_items_inner(&self, word: Word) -> Result<&[Word], RtError> {
        self.word_seq_items(word, ObjTag::Array)
    }

    fn word_seq_items(&self, word: Word, expected: ObjTag) -> Result<&[Word], RtError> {
        let ptr = Self::ptr_of(word)?;
        let hdr = self.header_inner(word)?;
        if hdr.tag != expected {
            return Err(RtError::TagMismatch {
                expected,
                actual: hdr.tag,
            });
        }
        Ok(self.words_slice_raw(ptr, hdr.len as usize))
    }

    /// Reads element `idx` of a live [`ObjTag::Tuple`] in `O(1)`.
    pub(crate) fn tuple_get_inner(&self, word: Word, idx: usize) -> Result<Word, RtError> {
        let items = self.tuple_items_inner(word)?;
        items.get(idx).copied().ok_or(RtError::OutOfBounds {
            index: idx,
            len: items.len(),
        })
    }

    /// Reads element `idx` of a live [`ObjTag::Array`] in `O(1)`.
    pub(crate) fn array_get_inner(&self, word: Word, idx: usize) -> Result<Word, RtError> {
        let items = self.array_items_inner(word)?;
        items.get(idx).copied().ok_or(RtError::OutOfBounds {
            index: idx,
            len: items.len(),
        })
    }

    /// Updates element `idx` of a [`ObjTag::Tuple`], reusing the allocation in-place
    /// via Perceus when `old` is uniquely owned (`refcount == 1`).
    ///
    /// Consumes one ownership reference to `old` and retains `new_val`.
    pub(crate) fn tuple_set_or_reuse_inner(
        &mut self,
        old: Word,
        idx: usize,
        new_val: Word,
    ) -> Result<Word, RtError> {
        self.set_word_slot_or_reuse(old, ObjTag::Tuple, idx, new_val)
    }

    /// Updates element `idx` of an [`ObjTag::Array`], reusing the allocation in-place
    /// via Perceus when `old` is uniquely owned (`refcount == 1`).
    ///
    /// Consumes one ownership reference to `old` and retains `new_val`.
    pub(crate) fn array_set_or_reuse_inner(
        &mut self,
        old: Word,
        idx: usize,
        new_val: Word,
    ) -> Result<Word, RtError> {
        self.set_word_slot_or_reuse(old, ObjTag::Array, idx, new_val)
    }

    /// Allocates a new array containing `arr[start..end]`, retaining sliced children.
    pub(crate) fn array_slice_inner(
        &mut self,
        arr: Word,
        start: usize,
        end: usize,
    ) -> Result<Word, RtError> {
        let len = self.array_items_inner(arr)?.len();
        if start > end || end > len {
            return Err(RtError::OutOfBounds {
                index: end.max(start),
                len,
            });
        }
        let slice_len = end - start;
        let len_u32 = len_to_u32(slice_len)?;
        let src_ptr = Self::ptr_of(arr)?;
        let fresh = self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::Array,
            aux: 0,
            flags: 0,
            len: len_u32,
            cap: len_u32,
            reserved: 0,
        })?;
        for i in 0..slice_len {
            let item = self.words_slice_raw(src_ptr, len)[start + i];
            self.retain_live(item);
            Self::write_word_at(fresh, i, item);
        }
        Ok(Self::word_from_ptr(fresh))
    }

    /// Allocates a tagged failure/variant atom carrying one payload [`Word`].
    pub(crate) fn alloc_atom_payload_inner(
        &mut self,
        atom_id: u32,
        payload: Word,
    ) -> Result<Word, RtError> {
        self.validate_words(&[payload])?;
        let ptr = self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::AtomPayload,
            aux: 0,
            flags: 0,
            len: atom_id,
            cap: 1,
            reserved: 0,
        })?;
        self.retain_live(payload);
        Self::write_words_at(ptr, &[payload]);
        Ok(Self::word_from_ptr(ptr))
    }

    /// Returns `(atom_id, payload)` for a live [`ObjTag::AtomPayload`].
    pub(crate) fn atom_payload_parts_inner(&self, word: Word) -> Result<(u32, Word), RtError> {
        let ptr = Self::ptr_of(word)?;
        let hdr = self.header_inner(word)?;
        if hdr.tag != ObjTag::AtomPayload {
            return Err(RtError::TagMismatch {
                expected: ObjTag::AtomPayload,
                actual: hdr.tag,
            });
        }
        Ok((hdr.len, self.words_slice_raw(ptr, 1)[0]))
    }

    /// Reuses a uniquely-owned layout-compatible allocation (such as an existing
    /// `AtomPayload` or 1-element `Tuple`/`Array`) in place for a new `AtomPayload`.
    ///
    /// Consumes one ownership reference to `old` and retains `payload`.
    pub(crate) fn atom_payload_or_reuse_inner(
        &mut self,
        old: Word,
        atom_id: u32,
        payload: Word,
    ) -> Result<Word, RtError> {
        self.inc_rc_inner(payload)?;
        let res = self.try_reuse_or_alloc(
            old,
            RcHeader {
                refcount: std::sync::atomic::AtomicU64::new(1),
                tag: ObjTag::AtomPayload,
                aux: 0,
                flags: 0,
                len: atom_id,
                cap: 1,
                reserved: 0,
            },
            |ptr| Self::write_words_at(ptr, &[payload]),
        );
        if res.is_err() {
            let _ = self.dec_rc_inner(payload);
        }
        res
    }

    /// Allocates a [`ObjTag::Closure`] storing `fn_ptr`, `arity`, and captured [`Word`]s.
    pub(crate) fn alloc_closure_inner(
        &mut self,
        fn_ptr: usize,
        arity: u16,
        captures: &[Word],
    ) -> Result<Word, RtError> {
        self.validate_words(captures)?;
        let len_u32 = len_to_u32(captures.len())?;
        let ptr = self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::Closure,
            aux: 0,
            flags: arity,
            len: len_u32,
            cap: len_u32,
            reserved: 0,
        })?;
        self.retain_all(captures);
        Self::write_closure_at(ptr, fn_ptr, captures);
        Ok(Self::word_from_ptr(ptr))
    }

    /// Returns `(fn_ptr, arity, captures)` for a live [`ObjTag::Closure`].
    pub(crate) fn closure_info_inner(&self, word: Word) -> Result<(usize, u16, &[Word]), RtError> {
        let ptr = Self::ptr_of(word)?;
        let hdr = self.header_inner(word)?;
        if hdr.tag != ObjTag::Closure {
            return Err(RtError::TagMismatch {
                expected: ObjTag::Closure,
                actual: hdr.tag,
            });
        }
        let (fn_ptr, captures) = self.closure_raw(ptr, hdr.len as usize);
        Ok((fn_ptr, hdr.flags, captures))
    }

    /// Allocates a boxed arbitrary-precision integer (`sign`: `-1`, `0`, or `1`;
    /// `limbs`: little-endian `u64` magnitude words, trimmed of trailing zero limbs).
    pub fn alloc_bigint(&mut self, sign: i8, limbs: &[u64]) -> Result<Word, RtError> {
        let mut trimmed_len = limbs.len();
        while trimmed_len > 0 && limbs[trimmed_len - 1] == 0 {
            trimmed_len -= 1;
        }
        let sign_code: u8 = if trimmed_len == 0 || sign == 0 {
            trimmed_len = 0;
            0
        } else if sign > 0 {
            1
        } else {
            2
        };
        let len_u32 = len_to_u32(trimmed_len)?;
        let ptr = self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::BigInt,
            aux: sign_code,
            flags: 0,
            len: len_u32,
            cap: len_u32,
            reserved: 0,
        })?;
        Self::write_limbs_at(ptr, &limbs[..trimmed_len]);
        Ok(Self::word_from_ptr(ptr))
    }

    /// Returns `(sign, limbs)` for a live [`ObjTag::BigInt`] (`sign` is `-1`, `0`, or `1`).
    pub(crate) fn bigint_parts_inner(&self, word: Word) -> Result<(i8, &[u64]), RtError> {
        let ptr = Self::ptr_of(word)?;
        let hdr = self.header_inner(word)?;
        if hdr.tag != ObjTag::BigInt {
            return Err(RtError::TagMismatch {
                expected: ObjTag::BigInt,
                actual: hdr.tag,
            });
        }
        let sign = match hdr.aux {
            0 => 0,
            1 => 1,
            _ => -1,
        };
        Ok((sign, self.limbs_slice_raw(ptr, hdr.len as usize)))
    }
}
