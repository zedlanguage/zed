//! Extended Unicode scalar, codepoint-indexed slicing, and `Bytes` conversion
//! operations over AVL-balanced immutable UTF-8 ropes (`R9-04/string-char-primitives`).

#![forbid(unsafe_code)]

use crate::heap::{ObjTag, RcHeader, RtError, RtHeap};
use crate::heap_coll::BytesSliceBody;
use crate::heap_raw::len_to_u32;
use crate::rope::{RopeMeta, RopeNode};
use crate::word::{SMALL_INLINE_CAP, Word};

impl RtHeap {
    /// Materializes an inline `SmallString` into a heap [`crate::ObjTag::RopeLeaf`]
    /// when it must be stored as a child inside a [`crate::ObjTag::RopeConcat`] node.
    pub(crate) fn materialize_small_str_leaf(&mut self, word: Word) -> Result<Word, RtError> {
        let (buf, len) = word.unpack_small_bytes();
        let text = std::str::from_utf8(&buf[..len]).unwrap_or("");
        self.alloc_rope_leaf_str(text)
    }

    /// Demotes a heap rope of `<= SMALL_INLINE_CAP` bytes into an inline `SmallString`,
    /// releasing the temporary heap rope.
    pub(crate) fn demote_small_rope(&mut self, word: Word) -> Word {
        let Ok(len) = self.rope_byte_len_inner(word) else {
            return word;
        };
        if word.is_small_str() || len > SMALL_INLINE_CAP as u64 {
            return word;
        }
        let mut buf = [0u8; SMALL_INLINE_CAP];
        let mut pos = 0usize;
        let _ = self.rope_for_each_chunk_inner(word, |chunk| {
            let bs = chunk.as_bytes();
            let take = bs.len().min(SMALL_INLINE_CAP.saturating_sub(pos));
            buf[pos..pos + take].copy_from_slice(&bs[..take]);
            pos += take;
        });
        if let Some(small) = Word::small_str_from_utf8(&buf[..pos]) {
            self.release_live(word);
            return small;
        }
        word
    }

    /// Extracts the sub-string `word[start..end]` in `O(log N)` time, returning
    /// inline `SmallString` with **zero heap allocation** whenever `end - start <= 14`.
    pub(crate) fn rope_slice_bytes_inner(
        &mut self,
        word: Word,
        start: u64,
        end: u64,
    ) -> Result<Word, RtError> {
        let total = self.rope_byte_len_inner(word)?;
        if start > end || end > total {
            return Err(RtError::OutOfBounds {
                index: usize::try_from(end.max(start)).unwrap_or(usize::MAX),
                len: usize::try_from(total).unwrap_or(usize::MAX),
            });
        }
        let span = end - start;
        if span <= SMALL_INLINE_CAP as u64 {
            if start < total && (self.rope_byte_at_inner(word, start)? & 0xC0) == 0x80 {
                return Err(RtError::InvalidUtf8 {
                    offset: start as usize,
                });
            }
            if end < total && (self.rope_byte_at_inner(word, end)? & 0xC0) == 0x80 {
                return Err(RtError::InvalidUtf8 {
                    offset: end as usize,
                });
            }
            let len = span as usize;
            let mut buf = [0u8; SMALL_INLINE_CAP];
            for (i, slot) in buf.iter_mut().take(len).enumerate() {
                *slot = self.rope_byte_at_inner(word, start + i as u64)?;
            }
            return Word::small_str_from_utf8(&buf[..len]).ok_or(RtError::InvalidUtf8 {
                offset: start as usize,
            });
        }
        let (prefix, rest) = self.rope_split_byte_inner(word, start)?;
        self.release_live(prefix);
        let split = self.rope_split_byte_inner(rest, span);
        self.release_live(rest);
        let (mid, suffix) = split?;
        self.release_live(suffix);
        Ok(mid)
    }

    /// Allocates a single-codepoint immutable UTF-8 rope leaf in `O(1)` time.
    pub fn alloc_rope_from_codepoint(&mut self, cp: u32) -> Result<Word, RtError> {
        let ch = char::from_u32(cp).ok_or(RtError::InvalidUtf8 { offset: 0 })?;
        let mut buf = [0u8; 4];
        let text = ch.encode_utf8(&mut buf);
        self.alloc_rope_str(text)
    }

    /// Maps a Unicode scalar (`char`) offset `char_idx` (clamped at `char_len`)
    /// to its exact UTF-8 byte offset inside `word` in `O(log N)` time.
    pub(crate) fn rope_char_to_byte_offset_inner(
        &self,
        word: Word,
        char_idx: u64,
    ) -> Result<u64, RtError> {
        let meta = self.rope_meta(word)?;
        Ok(self.rope_char_to_byte_offset_known(word, meta, char_idx))
    }

    fn rope_char_to_byte_offset_known(&self, mut word: Word, meta: RopeMeta, char_idx: u64) -> u64 {
        if char_idx >= meta.chars {
            return meta.bytes;
        }
        if meta.bytes == meta.chars {
            return char_idx;
        }
        if word.is_small_str() {
            let (buf, len) = word.unpack_small_bytes();
            let target = usize::try_from(char_idx).unwrap_or(usize::MAX);
            let mut seen = 0usize;
            let mut pos = 0usize;
            while seen < target && pos < len {
                pos += utf8_char_width(buf[pos]);
                seen += 1;
            }
            return pos as u64;
        }
        let mut rem = char_idx;
        let mut byte_acc = 0u64;
        loop {
            match self.rope_node(word) {
                RopeNode::Leaf { bytes, chars } => {
                    if bytes.len() == chars {
                        return byte_acc + rem;
                    }
                    let target = usize::try_from(rem).unwrap_or(usize::MAX);
                    let mut seen = 0usize;
                    let mut pos = 0usize;
                    while seen < target && pos < bytes.len() {
                        pos += utf8_char_width(bytes[pos]);
                        seen += 1;
                    }
                    return byte_acc + pos as u64;
                }
                RopeNode::Concat(body) => {
                    if rem < body.left_chars {
                        word = body.left;
                    } else {
                        byte_acc += body.left_bytes;
                        rem -= body.left_chars;
                        word = body.right;
                    }
                }
            }
        }
    }

    /// Extracts the codepoint-indexed clamped sub-rope `word[start_char..end_char)`
    /// in `O(log N)` time via two `O(log N)` char-to-byte descents and tree splits.
    pub(crate) fn rope_slice_chars_inner(
        &mut self,
        word: Word,
        start_char: u64,
        end_char: u64,
    ) -> Result<Word, RtError> {
        let meta = self.rope_meta(word)?;
        let total = meta.chars;
        let lo = start_char.min(total);
        let hi = end_char.min(total).max(lo);
        if lo == hi {
            return self.alloc_rope_str("");
        }
        if lo == 0 && hi == total {
            self.retain_live(word);
            return Ok(word);
        }
        let b_start = self.rope_char_to_byte_offset_known(word, meta, lo);
        let b_end = self.rope_char_to_byte_offset_known(word, meta, hi);
        self.rope_slice_bytes_inner(word, b_start, b_end)
    }

    /// Materializes the UTF-8 bytes of a string (`SmallString` or rope) into an immutable `Bytes` value
    /// in a single direct pass without an intermediate `String` allocation.
    pub(crate) fn rope_to_bytes_inner(&mut self, word: Word) -> Result<Word, RtError> {
        if word.is_small_str() {
            let (buf, len) = word.unpack_small_bytes();
            return Ok(Word::small_bytes(&buf[..len]).unwrap_or_else(Word::unit));
        }
        let meta = self.rope_meta(word)?;
        let total =
            usize::try_from(meta.bytes).map_err(|_| RtError::OutOfMemory { bytes: usize::MAX })?;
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
        let mut off = 0usize;
        self.rope_for_each_chunk_inner(word, |chunk| {
            let b = chunk.as_bytes();
            Self::write_bytes_at_offset(dst, off, b);
            off += b.len();
        })?;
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

    /// Validates a `Bytes` value as strict UTF-8 and constructs an inline `SmallString`
    /// (`0 B` heap) or balanced rope in `O(N)`.
    pub(crate) fn bytes_to_rope_inner(&mut self, word: Word) -> Result<Word, RtError> {
        let raw = self.bytes_as_slice_inner(word)?;
        let text = std::str::from_utf8(&raw).map_err(|err| RtError::InvalidUtf8 {
            offset: err.valid_up_to(),
        })?;
        if let Some(small) = Word::small_str(text) {
            return Ok(small);
        }
        let owned = text.to_owned();
        self.alloc_rope_str(&owned)
    }
}

const ASCII_HI_MASK: u64 = 0x8080_8080_8080_8080;

#[inline]
pub(crate) fn is_ascii_swar(bytes: &[u8]) -> bool {
    let (chunks, rem) = bytes.as_chunks::<8>();
    for &chunk in chunks {
        if (u64::from_ne_bytes(chunk) & ASCII_HI_MASK) != 0 {
            return false;
        }
    }
    rem.iter().all(|&b| b < 0x80)
}

#[inline]
pub(crate) fn count_utf8_chars(bytes: &[u8]) -> usize {
    let mut count = 0usize;
    let (chunks, rem) = bytes.as_chunks::<8>();
    for &chunk in chunks {
        let w = u64::from_ne_bytes(chunk);
        if (w & ASCII_HI_MASK) == 0 {
            count += 8;
        } else {
            let non_cont = ((!w) | (w << 1)) & ASCII_HI_MASK;
            count += non_cont.count_ones() as usize;
        }
    }
    for &b in rem {
        count += usize::from((b & 0xC0) != 0x80);
    }
    count
}

#[inline]
pub(crate) const fn utf8_char_width(lead: u8) -> usize {
    if lead < 0x80 {
        1
    } else if lead < 0xE0 {
        2
    } else if lead < 0xF0 {
        3
    } else {
        4
    }
}

pub(crate) fn nth_utf8_char(bytes: &[u8], target: usize) -> Option<char> {
    let mut seen = 0usize;
    let mut pos = 0usize;
    while target.saturating_sub(seen) >= 8 && pos + 8 <= bytes.len() {
        let w = u64::from_ne_bytes([
            bytes[pos],
            bytes[pos + 1],
            bytes[pos + 2],
            bytes[pos + 3],
            bytes[pos + 4],
            bytes[pos + 5],
            bytes[pos + 6],
            bytes[pos + 7],
        ]);
        if (w & ASCII_HI_MASK) != 0 {
            break;
        }
        seen += 8;
        pos += 8;
    }
    while pos < bytes.len() {
        let width = utf8_char_width(bytes[pos]);
        if seen == target {
            let end = (pos + width).min(bytes.len());
            return std::str::from_utf8(&bytes[pos..end]).ok()?.chars().next();
        }
        seen += 1;
        pos += width;
    }
    None
}

pub(crate) fn split_small_str_byte(word: Word, byte_idx: u64) -> Result<(Word, Word), RtError> {
    let (buf, len) = word.unpack_small_bytes();
    let split_at = usize::try_from(byte_idx).unwrap_or(usize::MAX);
    if split_at > len {
        return Err(RtError::OutOfBounds {
            index: split_at,
            len,
        });
    }
    if split_at < len && (buf[split_at] & 0xC0) == 0x80 {
        return Err(RtError::InvalidUtf8 { offset: split_at });
    }
    let l = Word::small_str_from_utf8(&buf[..split_at]).unwrap_or_else(Word::unit);
    let r = Word::small_str_from_utf8(&buf[split_at..len]).unwrap_or_else(Word::unit);
    Ok((l, r))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rope_char_offset_and_error_paths() {
        let mut heap = RtHeap::new();
        let bad = Word::int(42);
        assert!(heap.rope_char_to_byte_offset_inner(bad, 0).is_err());
        assert!(heap.rope_slice_chars_inner(bad, 0, 1).is_err());
        assert!(heap.rope_to_bytes_inner(bad).is_err());
        assert!(heap.bytes_to_rope_inner(bad).is_err());
        assert_eq!(
            heap.alloc_rope_from_codepoint(0xD800),
            Err(RtError::InvalidUtf8 { offset: 0 })
        );
        assert_eq!(
            heap.alloc_rope_from_codepoint(0x11_0000),
            Err(RtError::InvalidUtf8 { offset: 0 })
        );

        let big_text = "aé中🚀".repeat(1024);
        if let Ok(rope) = heap.alloc_rope_str(&big_text) {
            assert_eq!(heap.rope_char_len_inner(rope), Ok(4096));
            assert_eq!(heap.rope_char_to_byte_offset_inner(rope, 0), Ok(0));
            assert_eq!(heap.rope_char_to_byte_offset_inner(rope, 50), Ok(123));
            assert_eq!(
                heap.rope_char_to_byte_offset_inner(rope, 4096),
                Ok(big_text.len() as u64)
            );
            assert_eq!(
                heap.rope_char_to_byte_offset_inner(rope, 9999),
                Ok(big_text.len() as u64)
            );
            assert_eq!(heap.dec_rc_inner(rope), Ok(()));
        }
        assert_eq!(heap.live_objects(), 0);
    }

    #[test]
    fn swar_utf8_ascii_fastpaths_and_direct_rope_to_bytes() {
        assert!(is_ascii_swar(b"0123456789abcdefXYZ"));
        assert!(!is_ascii_swar("abcdé1234567".as_bytes()));
        assert!(!is_ascii_swar("01234567é".as_bytes()));
        assert!(!is_ascii_swar("0123456789abcdefé".as_bytes()));
        assert_eq!(count_utf8_chars(b"0123456789abcdef"), 16);
        assert_eq!(count_utf8_chars("01234567日本語🚀a".as_bytes()), 13);
        assert_eq!(nth_utf8_char("0123456789abcdefé".as_bytes(), 16), Some('é'));
        assert_eq!(nth_utf8_char("01234567é01234567".as_bytes(), 8), Some('é'));
        assert_eq!(nth_utf8_char("abc".as_bytes(), 9), None);

        let mut heap = RtHeap::new();
        // Pure-ASCII heap rope: O(1) char_to_byte + O(1) char_at + direct rope_to_bytes.
        let ascii = heap
            .alloc_rope_str("0123456789abcdef0123456789abcdef")
            .unwrap_or(Word::unit());
        assert_eq!(heap.rope_char_to_byte_offset_inner(ascii, 20), Ok(20));
        assert_eq!(heap.rope_char_at_inner(ascii, 20), Ok('4'));
        let b = heap.rope_to_bytes_inner(ascii).unwrap_or(Word::unit());
        assert_eq!(heap.bytes_len_inner(b), Ok(32));
        let _ = heap.dec_rc_inner(b);

        // Mixed rope (ASCII leaf + UTF-8 leaf): exercises Leaf ASCII fast path & non-ASCII scan.
        let utf8 = heap
            .alloc_rope_str("日本語🚀日本語🚀日本語🚀")
            .unwrap_or(Word::unit());
        let joined = heap.rope_concat_inner(ascii, utf8).unwrap_or(Word::unit());
        assert_eq!(heap.rope_char_to_byte_offset_inner(joined, 10), Ok(10));
        assert_eq!(heap.rope_char_to_byte_offset_inner(joined, 33), Ok(35));
        assert!(matches!(
            heap.rope_node(Word::unit()),
            RopeNode::Leaf {
                bytes: &[],
                chars: 0
            }
        ));
        let jb = heap.rope_to_bytes_inner(joined).unwrap_or(Word::unit());
        assert_eq!(
            heap.bytes_len_inner(jb),
            Ok(32 + "日本語🚀日本語🚀日本語🚀".len())
        );
        let back = heap.bytes_to_rope_inner(jb).unwrap_or(Word::unit());
        assert_eq!(
            heap.rope_meta(back).map(|m| m.bytes),
            Ok(32 + "日本語🚀日本語🚀日本語🚀".len() as u64)
        );
        let _ = heap.dec_rc_inner(back);
        let _ = heap.dec_rc_inner(jb);
        let big_a = heap
            .alloc_rope_str(&"a".repeat(600))
            .unwrap_or(Word::unit());
        let big_u = heap
            .alloc_rope_str(&"日".repeat(200))
            .unwrap_or(Word::unit());
        let big_j = heap.rope_concat_inner(big_a, big_u).unwrap_or(Word::unit());
        assert_eq!(heap.rope_char_to_byte_offset_inner(big_j, 10), Ok(10));
        let _ = heap.dec_rc_inner(big_j);
        let _ = heap.dec_rc_inner(big_u);
        let _ = heap.dec_rc_inner(big_a);
        let _ = heap.dec_rc_inner(joined);
        let _ = heap.dec_rc_inner(utf8);
        let _ = heap.dec_rc_inner(ascii);

        // split_small_str_byte valid, OOB, and mid-UTF8 error paths.
        let sm = Word::small_str("aé").unwrap_or_else(Word::unit);
        assert!(split_small_str_byte(sm, 1).is_ok());
        assert!(split_small_str_byte(sm, 2).is_err());
        assert!(split_small_str_byte(sm, 9).is_err());
        assert_eq!(heap.live_objects(), 0);
    }
}
