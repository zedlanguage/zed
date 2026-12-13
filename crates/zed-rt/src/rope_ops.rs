//! Extended Unicode scalar, codepoint-indexed slicing, and `Bytes` conversion
//! operations over AVL-balanced immutable UTF-8 ropes (`R9-04/string-char-primitives`).

#![forbid(unsafe_code)]

use crate::heap::{RtError, RtHeap};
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
                RopeNode::Leaf { bytes, .. } => {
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

    /// Materializes the UTF-8 bytes of a string (`SmallString` or rope) into an immutable `Bytes` value.
    pub(crate) fn rope_to_bytes_inner(&mut self, word: Word) -> Result<Word, RtError> {
        if word.is_small_str() {
            let (buf, len) = word.unpack_small_bytes();
            return Ok(Word::small_bytes(&buf[..len]).unwrap_or_else(Word::unit));
        }
        let text = self.rope_to_string_inner(word)?;
        self.alloc_bytes(text.as_bytes())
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

#[inline]
pub(crate) fn count_utf8_chars(bytes: &[u8]) -> usize {
    bytes.iter().filter(|&&b| (b & 0xC0) != 0x80).count()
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
}
