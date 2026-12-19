//! Zero-copy RC byte slices (`BytesBuf` + `BytesSlice`) with inline `SmallBytes` (`0..=14 B`).
//! Supports Perceus `rc == 1` amortized `2x` growth, `O(1)` slicing, and LE multi-byte codecs.

use std::cmp::Ordering;
use std::ptr::NonNull;

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_coll::BytesSliceBody;
use crate::heap_raw::len_to_u32;
use crate::owned::OwnedWord;
use crate::word::{SMALL_INLINE_CAP, Word};

#[path = "bytes_view.rs"]
mod bytes_view;

pub use bytes_view::BytesView;
#[inline]
fn bytes_hdr(tag: ObjTag, len: u32, cap: u32) -> RcHeader {
    RcHeader {
        refcount: std::sync::atomic::AtomicU64::new(1),
        tag,
        aux: 0,
        flags: 0,
        len,
        cap,
        reserved: 0,
    }
}
#[inline]
fn check_slice_bounds(start: usize, end: usize, len: usize) -> Result<usize, RtError> {
    if start > end || end > len {
        return Err(RtError::OutOfBounds {
            index: end.max(start),
            len,
        });
    }
    Ok(end - start)
}
#[inline]
fn next_bytes_cap(total: usize) -> Result<u32, RtError> {
    let len_u32 = len_to_u32(total)?;
    Ok(total
        .checked_next_power_of_two()
        .and_then(|c| u32::try_from(c).ok())
        .unwrap_or(len_u32))
}
impl RtHeap {
    /// Allocates an immutable byte sequence: inline `SmallBytes` (`0 B` heap) when
    /// `data.len() <= SMALL_INLINE_CAP` (`14`), or [`ObjTag::BytesSlice`] backed by
    /// [`ObjTag::BytesBuf`] for longer buffers.
    pub fn alloc_bytes(&mut self, data: &[u8]) -> Result<Word, RtError> {
        if let Some(small) = Word::small_bytes(data) {
            return Ok(small);
        }
        let len_u32 = len_to_u32(data.len())?;
        let dst = self.alloc_bytes_buf_with_cap(data.len(), len_u32)?;
        Self::write_bytes_at(dst, data);
        self.wrap_bytes_buf(dst, data.len())
    }
    /// Allocates an empty byte sequence with pre-reserved capacity `cap` (or inline
    /// empty `SmallBytes` with `0 B` heap when `cap <= SMALL_INLINE_CAP`).
    pub fn bytes_with_cap(&mut self, cap: usize) -> Result<Word, RtError> {
        if cap <= SMALL_INLINE_CAP {
            return Ok(Word::small_bytes(&[]).unwrap_or_else(Word::unit));
        }
        let cap_u32 = len_to_u32(cap)?;
        let dst = self.alloc_bytes_buf_with_cap(0, cap_u32)?;
        self.wrap_bytes_buf(dst, 0)
    }
    fn alloc_bytes_buf_with_cap(
        &mut self,
        len: usize,
        cap: u32,
    ) -> Result<NonNull<RcHeader>, RtError> {
        self.alloc_raw(bytes_hdr(ObjTag::BytesBuf, len_to_u32(len)?, cap))
    }
    fn wrap_bytes_buf(&mut self, dst: NonNull<RcHeader>, len: usize) -> Result<Word, RtError> {
        let buf = Self::word_from_ptr(dst);
        self.alloc_bytes_slice_raw(BytesSliceBody {
            buf,
            offset: 0,
            len: len as u64,
        })
        .inspect_err(|_| self.release_live(buf))
    }
    pub(crate) fn alloc_bytes_slice_raw(&mut self, body: BytesSliceBody) -> Result<Word, RtError> {
        let ptr = self.alloc_raw(bytes_hdr(ObjTag::BytesSlice, 0, 0))?;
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
            check_slice_bounds(start, end, len)?;
            return Ok(Word::small_bytes(&buf[start..end]).unwrap_or_else(Word::unit));
        }
        let (ptr, body) = self.bytes_slice_body(word)?;
        let len = body.len as usize;
        let new_len = check_slice_bounds(start, end, len)?;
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
    /// Sub-slices `old[start..end]` in `O(1)`, reusing descriptor when unique (consumes `old` on `Ok`).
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
        let new_len = check_slice_bounds(start, end, len)?;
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
    fn try_append_unique_buf_ptr(
        &self,
        body: BytesSliceBody,
        extra_len: usize,
    ) -> Option<(NonNull<RcHeader>, usize)> {
        let buf_ptr = Self::opt_ptr(body.buf)?;
        if !self.is_unique_ptr(buf_ptr) {
            return None;
        }
        let hdr = self.header_ref(buf_ptr);
        if body.offset.checked_add(body.len) != Some(u64::from(hdr.len)) {
            return None;
        }
        let end = hdr.len as usize;
        (end.checked_add(extra_len)? <= hdr.cap as usize).then_some((buf_ptr, end))
    }
    /// Concatenates two borrowed `Bytes` values (`SmallBytes` or [`ObjTag::BytesSlice`]).
    /// Appends in-place into uniquely owned (`rc == 1`) [`ObjTag::BytesBuf`] slack and
    /// grows geometrically (`2x` amortized capacity) on reallocation while preserving
    /// copy-on-write persistence when `rc >= 2` and zero-alloc `SmallBytes <= 14 B`.
    pub(crate) fn bytes_concat_inner(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        let len_a = self.bytes_len_inner(a)?;
        let len_b = self.bytes_len_inner(b)?;
        if len_b == 0 {
            self.retain_live(a);
            return Ok(a);
        }
        if len_a == 0 && a.is_small_bytes() {
            self.retain_live(b);
            return Ok(b);
        }
        let total = len_a
            .checked_add(len_b)
            .ok_or(RtError::OutOfMemory { bytes: usize::MAX })?;
        if !a.is_small_bytes() {
            let (_, body_a) = self.bytes_slice_body(a)?;
            if let Some((buf_ptr, end_a)) = self.try_append_unique_buf_ptr(body_a, len_b) {
                let sb = self.bytes_as_slice_inner(b)?;
                Self::write_bytes_at_offset(buf_ptr, end_a, &sb);
                self.set_header_len(buf_ptr, (end_a + len_b) as u32);
                let body = BytesSliceBody {
                    buf: body_a.buf,
                    offset: body_a.offset,
                    len: total as u64,
                };
                let out = self
                    .alloc_bytes_slice_raw(body)
                    .inspect_err(|_| self.set_header_len(buf_ptr, end_a as u32))?;
                self.retain_live(body_a.buf);
                self.bump_reuse_count();
                return Ok(out);
            }
        }
        if total <= SMALL_INLINE_CAP {
            let mut buf = [0u8; SMALL_INLINE_CAP];
            buf[..len_a].copy_from_slice(&self.bytes_as_slice_inner(a)?);
            buf[len_a..total].copy_from_slice(&self.bytes_as_slice_inner(b)?);
            return Ok(Word::small_bytes(&buf[..total]).unwrap_or_else(Word::unit));
        }
        let dst = self.alloc_bytes_buf_with_cap(total, next_bytes_cap(total)?)?;
        Self::write_bytes_at_offset(dst, 0, &self.bytes_as_slice_inner(a)?);
        Self::write_bytes_at_offset(dst, len_a, &self.bytes_as_slice_inner(b)?);
        self.wrap_bytes_buf(dst, total)
    }
    fn bytes_push_bytes_owned_inner(&mut self, old: Word, extra: &[u8]) -> Result<Word, RtError> {
        if old.is_small_bytes() {
            let (mut buf, len) = old.unpack_small_bytes();
            let total = len + extra.len();
            if total <= SMALL_INLINE_CAP {
                buf[len..total].copy_from_slice(extra);
                return Ok(Word::small_bytes(&buf[..total]).unwrap_or_else(Word::unit));
            }
            let dst = self.alloc_bytes_buf_with_cap(total, next_bytes_cap(total)?)?;
            Self::write_bytes_at_offset(dst, 0, &buf[..len]);
            Self::write_bytes_at_offset(dst, len, extra);
            return self.wrap_bytes_buf(dst, total);
        }
        let (ptr, body) = self.bytes_slice_body(old)?;
        let total = (body.len as usize)
            .checked_add(extra.len())
            .ok_or(RtError::OutOfMemory { bytes: usize::MAX })?;
        if self.is_unique_ptr(ptr) {
            if let Some((buf_ptr, end)) = self.try_append_unique_buf_ptr(body, extra.len()) {
                Self::write_bytes_at_offset(buf_ptr, end, extra);
                self.set_header_len(buf_ptr, (end + extra.len()) as u32);
                self.bytes_slice_body_mut(ptr).len = total as u64;
                self.bump_reuse_count();
                return Ok(old);
            }
            let dst = self.alloc_bytes_buf_with_cap(total, next_bytes_cap(total)?)?;
            Self::write_bytes_at_offset(dst, 0, self.bytes_slice_from_ptr(ptr));
            Self::write_bytes_at_offset(dst, body.len as usize, extra);
            let dst_body = self.bytes_slice_body_mut(ptr);
            (dst_body.buf, dst_body.offset, dst_body.len) =
                (Self::word_from_ptr(dst), 0, total as u64);
            self.release_live(body.buf);
            self.bump_reuse_count();
            return Ok(old);
        }
        let dst = self.alloc_bytes_buf_with_cap(total, next_bytes_cap(total)?)?;
        Self::write_bytes_at_offset(dst, 0, self.bytes_slice_from_ptr(ptr));
        Self::write_bytes_at_offset(dst, body.len as usize, extra);
        let out = self.wrap_bytes_buf(dst, total)?;
        self.release_live(old);
        Ok(out)
    }
    /// Appends one byte to owned `old`, reusing unique capacity in place (`0 B` alloc).
    pub(crate) fn bytes_push_byte_inner(&mut self, old: Word, byte: u8) -> Result<Word, RtError> {
        self.bytes_push_bytes_owned_inner(old, &[byte])
    }
    /// Appends little-endian `u32` to owned `old`, reusing unique capacity in place.
    pub(crate) fn bytes_push_u32_le_inner(&mut self, old: Word, val: u32) -> Result<Word, RtError> {
        self.bytes_push_bytes_owned_inner(old, &val.to_le_bytes())
    }
    /// Appends little-endian `u64` to owned `old`, reusing unique capacity in place.
    pub(crate) fn bytes_push_u64_le_inner(&mut self, old: Word, val: u64) -> Result<Word, RtError> {
        self.bytes_push_bytes_owned_inner(old, &val.to_le_bytes())
    }
    fn bytes_get_array<const N: usize>(
        &self,
        word: Word,
        offset: usize,
    ) -> Result<[u8; N], RtError> {
        let view = self.bytes_as_slice_inner(word)?;
        let slice = offset
            .checked_add(N)
            .and_then(|end| view.get(offset..end))
            .ok_or(RtError::OutOfBounds {
                index: offset,
                len: view.len(),
            })?;
        let mut arr = [0u8; N];
        arr.copy_from_slice(slice);
        Ok(arr)
    }
    /// Reads a little-endian `u32` at byte `offset` in `O(1)`.
    pub(crate) fn bytes_get_u32_le_inner(&self, word: Word, offset: usize) -> Result<u32, RtError> {
        Ok(u32::from_le_bytes(self.bytes_get_array(word, offset)?))
    }
    /// Reads a little-endian `u64` at byte `offset` in `O(1)`.
    pub(crate) fn bytes_get_u64_le_inner(&self, word: Word, offset: usize) -> Result<u64, RtError> {
        Ok(u64::from_le_bytes(self.bytes_get_array(word, offset)?))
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
    /// Safely pre-allocates an empty `Bytes` buffer with capacity `cap`.
    pub fn bytes_with_cap_owned(&mut self, cap: usize) -> Result<OwnedWord, RtError> {
        let w = self.bytes_with_cap(cap)?;
        Ok(self.wrap_allocated(w))
    }
    /// Safely concatenates two `OwnedWord` `Bytes` values.
    pub fn bytes_concat_owned(
        &mut self,
        a: &OwnedWord,
        b: &OwnedWord,
    ) -> Result<OwnedWord, RtError> {
        let (wa, wb) = (self.check_owned(a)?, self.check_owned(b)?);
        let w = self.bytes_concat_inner(wa, wb)?;
        Ok(self.wrap_allocated(w))
    }
    fn bytes_push_owned(&mut self, old: OwnedWord, extra: &[u8]) -> Result<OwnedWord, RtError> {
        let w = self.check_owned(&old)?;
        let out = self.bytes_push_bytes_owned_inner(w, extra)?;
        Ok(self.wrap_allocated(out))
    }
    /// Safely appends one byte to owned `old`, reusing unique capacity in place.
    pub fn bytes_push_byte_owned(
        &mut self,
        old: OwnedWord,
        byte: u8,
    ) -> Result<OwnedWord, RtError> {
        self.bytes_push_owned(old, &[byte])
    }
    /// Safely appends LE `u32` to owned `old`, reusing unique capacity in place.
    pub fn bytes_push_u32_le_owned(
        &mut self,
        old: OwnedWord,
        val: u32,
    ) -> Result<OwnedWord, RtError> {
        self.bytes_push_owned(old, &val.to_le_bytes())
    }
    /// Safely appends LE `u64` to owned `old`, reusing unique capacity in place.
    pub fn bytes_push_u64_le_owned(
        &mut self,
        old: OwnedWord,
        val: u64,
    ) -> Result<OwnedWord, RtError> {
        self.bytes_push_owned(old, &val.to_le_bytes())
    }
    /// Safely reads LE `u32` at byte `offset` in `O(1)`.
    pub fn bytes_get_u32_le_owned(&self, word: &OwnedWord, offset: usize) -> Result<u32, RtError> {
        self.bytes_get_u32_le_inner(self.check_owned(word)?, offset)
    }
    /// Safely reads LE `u64` at byte `offset` in `O(1)`.
    pub fn bytes_get_u64_le_owned(&self, word: &OwnedWord, offset: usize) -> Result<u64, RtError> {
        self.bytes_get_u64_le_inner(self.check_owned(word)?, offset)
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
