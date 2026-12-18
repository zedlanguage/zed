//! Zero-copy reference-counted byte slices (`ObjTag::BytesBuf` + `ObjTag::BytesSlice`)
//! with inline [`crate::tag::SMALL_BYTES`] (`0..=14` bytes packed directly into 16-byte [`Word`]).
//!
//! Provides `O(1)` length and byte indexing, zero-allocation inline representation for
//! `0..=14`-byte values (including slices shrinking into inline capacity), `O(1)` zero-copy
//! sub-slicing sharing the underlying immutable buffer for larger buffers, `O(N)`
//! concatenation, and exact lexicographic byte ordering.

use std::cmp::Ordering;
use std::ops::Deref;
use std::ptr::NonNull;

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_coll::BytesSliceBody;
use crate::heap_raw::len_to_u32;
use crate::word::{SMALL_INLINE_CAP, Word};

/// Zero-allocation byte view over either a heap [`ObjTag::BytesSlice`]/[`ObjTag::BytesBuf`]
/// or an inline 16-byte [`Word`] (`SmallBytes`, `0..=14` bytes).
#[derive(Clone, Copy, Debug)]
pub enum BytesView<'a> {
    /// Zero-copy borrow of a heap-backed byte buffer.
    Borrowed(&'a [u8]),
    /// Inline byte payload extracted directly from a scalar [`Word`].
    Inline {
        /// Zero-padded inline bytes.
        buf: [u8; SMALL_INLINE_CAP],
        /// Active byte length (`0..=14`).
        len: u8,
    },
}

impl BytesView<'_> {
    /// Returns the active byte slice of this view.
    #[inline(always)]
    #[must_use]
    pub fn as_slice(&self) -> &[u8] {
        match self {
            Self::Borrowed(s) => s,
            Self::Inline { buf, len } => &buf[..usize::from(*len)],
        }
    }
}

impl Deref for BytesView<'_> {
    type Target = [u8];

    #[inline]
    fn deref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl AsRef<[u8]> for BytesView<'_> {
    #[inline]
    fn as_ref(&self) -> &[u8] {
        self.as_slice()
    }
}

impl PartialEq for BytesView<'_> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for BytesView<'_> {}

impl PartialOrd for BytesView<'_> {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for BytesView<'_> {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.as_slice().cmp(other.as_slice())
    }
}

impl PartialEq<[u8]> for BytesView<'_> {
    #[inline]
    fn eq(&self, other: &[u8]) -> bool {
        self.as_slice() == other
    }
}

impl PartialEq<&[u8]> for BytesView<'_> {
    #[inline]
    fn eq(&self, other: &&[u8]) -> bool {
        self.as_slice() == *other
    }
}

impl<const N: usize> PartialEq<[u8; N]> for BytesView<'_> {
    #[inline]
    fn eq(&self, other: &[u8; N]) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<const N: usize> PartialEq<&[u8; N]> for BytesView<'_> {
    #[inline]
    fn eq(&self, other: &&[u8; N]) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl PartialEq<Vec<u8>> for BytesView<'_> {
    #[inline]
    fn eq(&self, other: &Vec<u8>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl RtHeap {
    /// Allocates an immutable byte sequence: inline `SmallBytes` (`0 B` heap) when
    /// `data.len() <= SMALL_INLINE_CAP` (`14`), or [`ObjTag::BytesSlice`] backed by
    /// [`ObjTag::BytesBuf`] for longer buffers.
    pub fn alloc_bytes(&mut self, data: &[u8]) -> Result<Word, RtError> {
        if let Some(small) = Word::small_bytes(data) {
            return Ok(small);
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

    pub(crate) fn alloc_bytes_slice_raw(&mut self, body: BytesSliceBody) -> Result<Word, RtError> {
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

    /// Returns the byte length of a `SmallBytes` or [`ObjTag::BytesSlice`] in `O(1)`.
    #[inline]
    pub(crate) fn bytes_len_inner(&self, word: Word) -> Result<usize, RtError> {
        if word.is_small_bytes() {
            return Ok(word.small_len());
        }
        Ok(self.bytes_slice_body(word)?.1.len as usize)
    }

    /// Borrows or unpacks the exact byte slice `[offset..offset + len]` in `O(1)`.
    #[inline]
    pub(crate) fn bytes_as_slice_inner(&self, word: Word) -> Result<BytesView<'_>, RtError> {
        if word.is_small_bytes() {
            let (buf, len) = word.unpack_small_bytes();
            return Ok(BytesView::Inline {
                buf,
                len: len as u8,
            });
        }
        let (ptr, _) = self.bytes_slice_body(word)?;
        Ok(BytesView::Borrowed(self.bytes_slice_from_ptr(ptr)))
    }

    /// Reads byte `idx` of a `SmallBytes` or [`ObjTag::BytesSlice`] in `O(1)`.
    pub(crate) fn bytes_get_inner(&self, word: Word, idx: usize) -> Result<u8, RtError> {
        if word.is_small_bytes() {
            return word.small_byte_at(idx).ok_or_else(|| RtError::OutOfBounds {
                index: idx,
                len: word.small_len(),
            });
        }
        let view = self.bytes_as_slice_inner(word)?;
        view.get(idx).copied().ok_or(RtError::OutOfBounds {
            index: idx,
            len: view.len(),
        })
    }

    /// Creates a sub-slice `word[start..end]`: returns inline `SmallBytes` (`0 B` heap)
    /// when `end - start <= SMALL_INLINE_CAP`, else shares `word`'s backing buffer in `O(1)`.
    pub(crate) fn bytes_slice_inner(
        &mut self,
        word: Word,
        start: usize,
        end: usize,
    ) -> Result<Word, RtError> {
        if word.is_small_bytes() {
            let (buf, len) = word.unpack_small_bytes();
            if start > end || end > len {
                return Err(RtError::OutOfBounds {
                    index: end.max(start),
                    len,
                });
            }
            return Ok(Word::small_bytes(&buf[start..end]).unwrap_or_else(Word::unit));
        }
        let (ptr, body) = self.bytes_slice_body(word)?;
        let len = body.len as usize;
        if start > end || end > len {
            return Err(RtError::OutOfBounds {
                index: end.max(start),
                len,
            });
        }
        let new_len = end - start;
        if start == 0 && new_len == len {
            self.retain_live(word);
            return Ok(word);
        }
        if new_len <= SMALL_INLINE_CAP {
            let sub = &self.bytes_slice_from_ptr(ptr)[start..end];
            return Ok(Word::small_bytes(sub).unwrap_or_else(Word::unit));
        }
        let new_offset = body.offset + start as u64;
        let out = self.alloc_bytes_slice_raw(BytesSliceBody {
            buf: body.buf,
            offset: new_offset,
            len: new_len as u64,
        })?;
        self.retain_live(body.buf);
        Ok(out)
    }

    /// Sub-slices `old[start..end]` in `O(1)`, demoting to zero-alloc inline `SmallBytes`
    /// when `end - start <= SMALL_INLINE_CAP`, or reusing the [`ObjTag::BytesSlice`]
    /// descriptor in place when uniquely owned (`refcount == 1`).
    ///
    /// Consumes one ownership reference to `old` on `Ok`.
    pub(crate) fn bytes_slice_or_reuse_inner(
        &mut self,
        old: Word,
        start: usize,
        end: usize,
    ) -> Result<Word, RtError> {
        if old.is_small_bytes() {
            return self.bytes_slice_inner(old, start, end);
        }
        let (ptr, body) = self.bytes_slice_body(old)?;
        let len = body.len as usize;
        if start > end || end > len {
            return Err(RtError::OutOfBounds {
                index: end.max(start),
                len,
            });
        }
        let new_len = end - start;
        if start == 0 && new_len == len {
            return Ok(old);
        }
        if new_len <= SMALL_INLINE_CAP {
            let inline = Word::small_bytes(&self.bytes_slice_from_ptr(ptr)[start..end])
                .unwrap_or_else(Word::unit);
            self.release_live(old);
            return Ok(inline);
        }
        if self.is_unique_ptr(ptr) {
            let dst = self.bytes_slice_body_mut(ptr);
            dst.offset = body.offset + start as u64;
            dst.len = new_len as u64;
            self.bump_reuse_count();
            return Ok(old);
        }
        let sliced = self.bytes_slice_inner(old, start, end)?;
        self.release_live(old);
        Ok(sliced)
    }

    /// Concatenates two borrowed `Bytes` values (`SmallBytes` or [`ObjTag::BytesSlice`]).
    ///
    /// Returns inline `SmallBytes` (`0 B` heap) when `len_a + len_b <= SMALL_INLINE_CAP`,
    /// retains in `O(1)` when either side is empty, and promotes directly to [`ObjTag::BytesBuf`]
    /// when overflowing inline capacity.
    pub(crate) fn bytes_concat_inner(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        let (len_a, len_b, small_out) = {
            let sa = self.bytes_as_slice_inner(a)?;
            let sb = self.bytes_as_slice_inner(b)?;
            let (la, lb) = (sa.len(), sb.len());
            if la > 0 && lb > 0 && la.saturating_add(lb) <= SMALL_INLINE_CAP {
                let mut buf = [0u8; SMALL_INLINE_CAP];
                buf[..la].copy_from_slice(&sa);
                buf[la..la + lb].copy_from_slice(&sb);
                (la, lb, Word::small_bytes(&buf[..la + lb]))
            } else {
                (la, lb, None)
            }
        };
        if let Some(small) = small_out {
            return Ok(small);
        }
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
            Self::write_bytes_at_offset(dst, 0, &sa);
            let sb = self.bytes_as_slice_inner(b)?;
            Self::write_bytes_at_offset(dst, len_a, &sb);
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

    /// Compares two `Bytes` values lexicographically by unsigned byte order.
    pub(crate) fn bytes_cmp_inner(&self, a: Word, b: Word) -> Result<Ordering, RtError> {
        Ok(self
            .bytes_as_slice_inner(a)?
            .cmp(&self.bytes_as_slice_inner(b)?))
    }

    /// Returns `true` iff two `Bytes` values hold identical byte sequences.
    pub(crate) fn bytes_eq_inner(&self, a: Word, b: Word) -> Result<bool, RtError> {
        Ok(self.bytes_as_slice_inner(a)? == self.bytes_as_slice_inner(b)?)
    }

    /// Returns the raw backing [`ObjTag::BytesBuf`] handle (`Word::unit()` for inline `SmallBytes`).
    pub(crate) fn bytes_backing_word_inner(&self, word: Word) -> Result<Word, RtError> {
        if word.is_small_bytes() {
            return Ok(Word::unit());
        }
        Ok(self.bytes_slice_body(word)?.1.buf)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bytes_view_traits_and_full_range_slice_fastpaths() {
        let mut heap = RtHeap::new();
        let sm = heap.alloc_bytes(b"hello").unwrap_or(Word::unit());
        let v1 = heap.bytes_as_slice_inner(sm).unwrap_or(BytesView::Inline {
            buf: [0; 14],
            len: 0,
        });
        assert_eq!(v1.as_ref(), b"hello");
        assert!(v1 == b"hello"[..]);
        assert!(v1 == *b"hello");
        assert!(v1 == b"hello".to_vec());
        assert_eq!(v1.partial_cmp(&v1), Some(Ordering::Equal));
        assert!(heap.bytes_slice_inner(sm, 4, 2).is_err());
        assert!(heap.bytes_as_slice_inner(Word::int(1)).is_err());
        assert_eq!(heap.bytes_backing_word_inner(sm), Ok(Word::unit()));
        let sm_reuse = heap
            .bytes_slice_or_reuse_inner(sm, 1, 4)
            .unwrap_or(Word::unit());
        assert_eq!(heap.bytes_len_inner(sm_reuse), Ok(3));

        let big = heap.alloc_bytes(&[0x42u8; 64]).unwrap_or(Word::unit());
        let full = heap.bytes_slice_inner(big, 0, 64).unwrap_or(Word::unit());
        assert_eq!(full, big);
        let _ = heap.dec_rc_inner(full);
        let kept = heap
            .bytes_slice_or_reuse_inner(big, 0, 64)
            .unwrap_or(Word::unit());
        assert_eq!(kept, big);
        if let Ok((_, body)) = heap.bytes_slice_body(kept)
            && let Ok(buf_ptr) = RtHeap::ptr_of(body.buf)
        {
            assert_eq!(heap.bytes_slice_from_ptr(buf_ptr).len(), 64);
        }
        let rope = heap
            .alloc_rope_str("0123456789abcdef0123456789abcdef")
            .unwrap_or(Word::unit());
        if let Ok(rp) = RtHeap::ptr_of(rope) {
            assert!(heap.bytes_slice_from_ptr(rp).is_empty());
        }
        let _ = heap.dec_rc_inner(rope);
        let _ = heap.dec_rc_inner(kept);
        assert_eq!(heap.live_objects(), 0);
    }
}
