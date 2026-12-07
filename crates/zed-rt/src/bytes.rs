//! Zero-copy reference-counted byte slices (`ObjTag::BytesBuf` + `ObjTag::BytesSlice`).
//!
//! Provides `O(1)` length and byte indexing, `O(1)` zero-copy sub-slicing sharing
//! the underlying immutable buffer (with zero allocation when uniquely reused via
//! Perceus), `O(N)` concatenation, and exact lexicographic byte ordering.

use std::cmp::Ordering;
use std::ptr::NonNull;

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_coll::BytesSliceBody;
use crate::heap_raw::len_to_u32;
use crate::word::Word;

impl RtHeap {
    /// Allocates an immutable [`ObjTag::BytesSlice`] backed by an [`ObjTag::BytesBuf`].
    ///
    /// Empty slices allocate only the 32-byte slice descriptor with `buf = Word::unit()`.
    pub fn alloc_bytes(&mut self, data: &[u8]) -> Result<Word, RtError> {
        if data.is_empty() {
            return self.alloc_bytes_slice_raw(BytesSliceBody {
                buf: Word::unit(),
                offset: 0,
                len: 0,
            });
        }
        let buf = self.alloc_bytes_buf(data)?;
        match self.alloc_bytes_slice_raw(BytesSliceBody {
            buf,
            offset: 0,
            len: data.len() as u64,
        }) {
            Ok(w) => Ok(w),
            Err(err) => {
                self.release_live(buf);
                Err(err)
            }
        }
    }

    fn alloc_bytes_buf(&mut self, data: &[u8]) -> Result<Word, RtError> {
        let len_u32 = len_to_u32(data.len())?;
        let ptr = self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::BytesBuf,
            aux: 0,
            flags: 0,
            len: len_u32,
            cap: len_u32,
            reserved: 0,
        })?;
        Self::write_bytes_at(ptr, data);
        Ok(Self::word_from_ptr(ptr))
    }

    fn alloc_bytes_slice_raw(&mut self, body: BytesSliceBody) -> Result<Word, RtError> {
        let ptr = self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::BytesSlice,
            aux: 0,
            flags: 0,
            len: 0,
            cap: 0,
            reserved: 0,
        })?;
        Self::write_bytes_slice_body_at(ptr, body);
        Ok(Self::word_from_ptr(ptr))
    }

    fn bytes_slice_body(&self, word: Word) -> Result<(NonNull<RcHeader>, BytesSliceBody), RtError> {
        let ptr = Self::ptr_of(word)?;
        let hdr = self.header_inner(word)?;
        if hdr.tag != ObjTag::BytesSlice {
            return Err(RtError::TagMismatch {
                expected: ObjTag::BytesSlice,
                actual: hdr.tag,
            });
        }
        Ok((ptr, *self.bytes_slice_body_ref(ptr)))
    }

    /// Borrows the exact byte slice of an already-validated [`ObjTag::BytesSlice`]
    /// or [`ObjTag::BytesBuf`] pointer.
    #[inline]
    pub(crate) fn bytes_slice_from_ptr(&self, ptr: NonNull<RcHeader>) -> &[u8] {
        let hdr = self.header_ref(ptr);
        if hdr.tag == ObjTag::BytesBuf {
            return self.bytes_slice_raw(ptr, hdr.len as usize);
        }
        let body = *self.bytes_slice_body_ref(ptr);
        let Some(buf_ptr) = Self::opt_ptr(body.buf) else {
            return &[];
        };
        let buf_len = self.header_ref(buf_ptr).len as usize;
        let full = self.bytes_slice_raw(buf_ptr, buf_len);
        let start = body.offset as usize;
        let end = start.saturating_add(body.len as usize).min(full.len());
        full.get(start..end).unwrap_or(&[])
    }

    /// Returns the byte length of a [`ObjTag::BytesSlice`] in `O(1)`.
    pub(crate) fn bytes_len_inner(&self, word: Word) -> Result<usize, RtError> {
        Ok(self.bytes_slice_body(word)?.1.len as usize)
    }

    /// Borrows the exact underlying byte slice `[offset..offset + len]` in `O(1)`.
    pub(crate) fn bytes_as_slice_inner(&self, word: Word) -> Result<&[u8], RtError> {
        let (ptr, _) = self.bytes_slice_body(word)?;
        Ok(self.bytes_slice_from_ptr(ptr))
    }

    /// Reads byte `idx` of a [`ObjTag::BytesSlice`] in `O(1)`.
    pub(crate) fn bytes_get_inner(&self, word: Word, idx: usize) -> Result<u8, RtError> {
        let slice = self.bytes_as_slice_inner(word)?;
        slice.get(idx).copied().ok_or(RtError::OutOfBounds {
            index: idx,
            len: slice.len(),
        })
    }

    /// Creates a zero-copy sub-slice `word[start..end]` sharing `word`'s backing buffer
    /// in `O(1)` time (borrows `word`, returns an owned [`ObjTag::BytesSlice`]).
    pub(crate) fn bytes_slice_inner(
        &mut self,
        word: Word,
        start: usize,
        end: usize,
    ) -> Result<Word, RtError> {
        let (_, body) = self.bytes_slice_body(word)?;
        let len = body.len as usize;
        if start > end || end > len {
            return Err(RtError::OutOfBounds {
                index: end.max(start),
                len,
            });
        }
        let new_len = (end - start) as u64;
        if new_len == 0 {
            return self.alloc_bytes_slice_raw(BytesSliceBody {
                buf: Word::unit(),
                offset: 0,
                len: 0,
            });
        }
        let new_offset = body.offset + start as u64;
        let out = self.alloc_bytes_slice_raw(BytesSliceBody {
            buf: body.buf,
            offset: new_offset,
            len: new_len,
        })?;
        self.retain_live(body.buf);
        Ok(out)
    }

    /// Sub-slices `old[start..end]` in `O(1)`, reusing the [`ObjTag::BytesSlice`]
    /// descriptor in place with zero allocation when `old` is uniquely owned (`refcount == 1`).
    ///
    /// Consumes one ownership reference to `old` on `Ok`.
    pub(crate) fn bytes_slice_or_reuse_inner(
        &mut self,
        old: Word,
        start: usize,
        end: usize,
    ) -> Result<Word, RtError> {
        let (ptr, body) = self.bytes_slice_body(old)?;
        let len = body.len as usize;
        if start > end || end > len {
            return Err(RtError::OutOfBounds {
                index: end.max(start),
                len,
            });
        }
        if self.is_unique_ptr(ptr) {
            let new_len = (end - start) as u64;
            if new_len == 0 {
                let prev_buf = body.buf;
                *self.bytes_slice_body_mut(ptr) = BytesSliceBody {
                    buf: Word::unit(),
                    offset: 0,
                    len: 0,
                };
                self.bump_reuse_count();
                self.release_live(prev_buf);
            } else {
                let dst = self.bytes_slice_body_mut(ptr);
                dst.offset = body.offset + start as u64;
                dst.len = new_len;
                self.bump_reuse_count();
            }
            return Ok(old);
        }
        let sliced = self.bytes_slice_inner(old, start, end)?;
        self.release_live(old);
        Ok(sliced)
    }

    /// Concatenates two borrowed [`ObjTag::BytesSlice`] values into a new slice.
    ///
    /// Returns a zero-copy retained handle in `O(1)` when either operand is empty,
    /// and allocates directly on [`RtHeap`] without an intermediate host `Vec`.
    pub(crate) fn bytes_concat_inner(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        let len_a = self.bytes_as_slice_inner(a)?.len();
        let len_b = self.bytes_as_slice_inner(b)?.len();
        if len_a == 0 {
            self.retain_live(b);
            return Ok(b);
        }
        if len_b == 0 {
            self.retain_live(a);
            return Ok(a);
        }
        let total = len_a
            .checked_add(len_b)
            .ok_or(RtError::OutOfMemory { bytes: usize::MAX })?;
        let len_u32 = len_to_u32(total)?;
        let dst = self.alloc_raw(RcHeader {
            refcount: std::sync::atomic::AtomicU64::new(1),
            tag: ObjTag::BytesBuf,
            aux: 0,
            flags: 0,
            len: len_u32,
            cap: len_u32,
            reserved: 0,
        })?;
        {
            let sa = self.bytes_as_slice_inner(a)?;
            Self::write_bytes_at_offset(dst, 0, sa);
            let sb = self.bytes_as_slice_inner(b)?;
            Self::write_bytes_at_offset(dst, len_a, sb);
        }
        let buf = Self::word_from_ptr(dst);
        match self.alloc_bytes_slice_raw(BytesSliceBody {
            buf,
            offset: 0,
            len: total as u64,
        }) {
            Ok(w) => Ok(w),
            Err(err) => {
                self.release_live(buf);
                Err(err)
            }
        }
    }

    /// Compares two [`ObjTag::BytesSlice`] values lexicographically by unsigned byte order.
    pub(crate) fn bytes_cmp_inner(&self, a: Word, b: Word) -> Result<Ordering, RtError> {
        Ok(self
            .bytes_as_slice_inner(a)?
            .cmp(self.bytes_as_slice_inner(b)?))
    }

    /// Returns `true` iff two [`ObjTag::BytesSlice`] values hold identical byte sequences.
    pub(crate) fn bytes_eq_inner(&self, a: Word, b: Word) -> Result<bool, RtError> {
        Ok(self.bytes_as_slice_inner(a)? == self.bytes_as_slice_inner(b)?)
    }

    /// Returns the raw backing [`ObjTag::BytesBuf`] handle (for zero-copy sharing checks).
    pub(crate) fn bytes_backing_word_inner(&self, word: Word) -> Result<Word, RtError> {
        Ok(self.bytes_slice_body(word)?.1.buf)
    }
}
