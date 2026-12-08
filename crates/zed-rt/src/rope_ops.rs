//! Extended Unicode scalar, codepoint-indexed slicing, and `Bytes` conversion
//! operations over AVL-balanced immutable UTF-8 ropes (`R9-04/string-char-primitives`).

#![forbid(unsafe_code)]

use crate::heap::{RtError, RtHeap};
use crate::rope::{RopeMeta, RopeNode, utf8_char_width};
use crate::word::Word;

impl RtHeap {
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

    /// Materializes the UTF-8 bytes of a rope into an immutable `BytesSlice` in `O(N)`.
    pub(crate) fn rope_to_bytes_inner(&mut self, word: Word) -> Result<Word, RtError> {
        let text = self.rope_to_string_inner(word)?;
        self.alloc_bytes(text.as_bytes())
    }

    /// Validates a `BytesSlice` as strict UTF-8 and constructs a balanced rope in `O(N)`.
    pub(crate) fn bytes_to_rope_inner(&mut self, word: Word) -> Result<Word, RtError> {
        let raw = self.bytes_as_slice_inner(word)?;
        let text = std::str::from_utf8(raw)
            .map_err(|err| RtError::InvalidUtf8 {
                offset: err.valid_up_to(),
            })?
            .to_owned();
        self.alloc_rope_str(&text)
    }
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
