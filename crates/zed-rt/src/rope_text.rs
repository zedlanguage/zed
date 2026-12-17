//! Runtime string view (`::codepoints`) and text methods (`.split`, `.lower`,
//! `.upper`, `.trim`) over AVL-balanced immutable UTF-8 ropes (`R9-04c/A4`).

#![forbid(unsafe_code)]

use crate::ObjTag;
use crate::heap::{RtError, RtHeap};
use crate::word::{SMALL_INLINE_CAP, Word};

impl RtHeap {
    /// Materializes the Unicode scalar codepoints (`int`) of a UTF-8 rope into a
    /// persistent `PVec` in `O(N)` time.
    pub(crate) fn rope_codepoints_inner(&mut self, word: Word) -> Result<Word, RtError> {
        let text = self.rope_to_string_inner(word)?;
        let items: Vec<Word> = text
            .chars()
            .map(|ch| Word::int(i64::from(ch as u32)))
            .collect();
        self.alloc_pvec_inner(&items)
    }

    /// Splits a UTF-8 rope `word` by separator rope `sep_word` into a persistent
    /// `PVec` of `Utf8String` ropes in `O(|s| + |sep|)` time.
    ///
    /// When `sep` is empty, splits `word` into individual 1-codepoint strings
    /// (yielding an empty `PVec` for an empty input string).
    pub(crate) fn rope_split_inner(&mut self, word: Word, sep_word: Word) -> Result<Word, RtError> {
        let text = self.rope_to_string_inner(word)?;
        let sep = self.rope_to_string_inner(sep_word)?;
        let mut parts: Vec<Word> = Vec::new();
        let alloc_res: Result<(), RtError> = if sep.is_empty() {
            text.chars().try_for_each(|ch| {
                let piece = self.alloc_rope_from_codepoint(ch as u32)?;
                parts.push(piece);
                Ok(())
            })
        } else {
            text.split(&sep).try_for_each(|seg| {
                let piece = self.alloc_rope_str(seg)?;
                parts.push(piece);
                Ok(())
            })
        };
        if let Err(err) = alloc_res {
            for w in parts {
                let _ = self.dec_rc_inner(w);
            }
            return Err(err);
        }
        let out = self.alloc_pvec_inner(&parts);
        for w in parts {
            let _ = self.dec_rc_inner(w);
        }
        out
    }

    /// Iterates every element word of a sequence (`PVecRoot`, `PamSeq`, or `Array`) in `O(N)`
    /// time with zero heap allocations.
    fn seq_for_each_word_inner(
        &self,
        arr_word: Word,
        mut visit: impl FnMut(Word) -> Result<(), RtError>,
    ) -> Result<(), RtError> {
        match self.header_inner(arr_word)?.tag {
            ObjTag::PVecRoot => {
                let n = self.pvec_len_inner(arr_word)?;
                for i in 0..n {
                    visit(self.pvec_get_inner(arr_word, i)?)?;
                }
                Ok(())
            }
            ObjTag::Array => {
                for &w in self.array_items_inner(arr_word)? {
                    visit(w)?;
                }
                Ok(())
            }
            ObjTag::PamSeq => {
                let mut stack = [Word::int(0); crate::pam_types::MAX_WB_DEPTH];
                let mut sp = 0usize;
                let mut cur = self.pam_seq_root_inner(arr_word)?;
                while let Some((_, left, _, _)) = self.pam_seq_step_inner(cur) {
                    stack[sp] = cur;
                    sp += 1;
                    cur = left;
                }
                while sp > 0 {
                    sp -= 1;
                    if let Some((val, _, right, _)) = self.pam_seq_step_inner(stack[sp]) {
                        visit(val)?;
                        let mut r = right;
                        while let Some((_, rl, _, _)) = self.pam_seq_step_inner(r) {
                            stack[sp] = r;
                            sp += 1;
                            r = rl;
                        }
                    }
                }
                Ok(())
            }
            actual => Err(RtError::TagMismatch {
                expected: ObjTag::PVecRoot,
                actual,
            }),
        }
    }

    /// Joins a sequence (`PVecRoot`, `PamSeq`, or `Array`) of `Utf8String` ropes with
    /// separator `sep_word` in a single `O(N)` pass (exact byte pre-scan, one allocation).
    pub(crate) fn rope_join_inner(
        &mut self,
        arr_word: Word,
        sep_word: Word,
    ) -> Result<Word, RtError> {
        let sep_len = usize::try_from(self.rope_byte_len_inner(sep_word)?)
            .ok()
            .ok_or(RtError::OutOfMemory { bytes: usize::MAX })?;
        let count = self.array_any_len_inner(arr_word)?;
        if count == 0 {
            return self.alloc_rope_str("");
        }
        if count == 1 {
            let only = self.array_any_get_inner(arr_word, 0)?;
            let _ = self.rope_byte_len_inner(only)?;
            self.inc_rc_inner(only)?;
            return Ok(only);
        }
        let mut total: usize = 0;
        let mut idx: u64 = 0;
        self.seq_for_each_word_inner(arr_word, |el| {
            let el_len = usize::try_from(self.rope_byte_len_inner(el)?)
                .ok()
                .ok_or(RtError::OutOfMemory { bytes: usize::MAX })?;
            total = total
                .checked_add(el_len)
                .ok_or(RtError::OutOfMemory { bytes: usize::MAX })?;
            if idx + 1 < count {
                total = total
                    .checked_add(sep_len)
                    .ok_or(RtError::OutOfMemory { bytes: usize::MAX })?;
            }
            idx += 1;
            Ok(())
        })?;
        if total <= SMALL_INLINE_CAP {
            return self.rope_join_inline_inner(arr_word, sep_word, count, sep_len);
        }
        let mut out = String::new();
        if out.try_reserve_exact(total).is_err() {
            return Err(RtError::OutOfMemory { bytes: total });
        }
        let mut i: u64 = 0;
        self.seq_for_each_word_inner(arr_word, |el| {
            self.rope_for_each_chunk_inner(el, |chunk| out.push_str(chunk))?;
            if i + 1 < count && sep_len > 0 {
                self.rope_for_each_chunk_inner(sep_word, |chunk| out.push_str(chunk))?;
            }
            i += 1;
            Ok(())
        })?;
        self.alloc_rope_str(&out)
    }

    fn rope_join_inline_inner(
        &self,
        arr_word: Word,
        sep_word: Word,
        count: u64,
        sep_len: usize,
    ) -> Result<Word, RtError> {
        let mut buf = [0u8; SMALL_INLINE_CAP];
        let mut pos = 0usize;
        let mut i: u64 = 0;
        self.seq_for_each_word_inner(arr_word, |el| {
            self.rope_for_each_chunk_inner(el, |chunk| {
                let bs = chunk.as_bytes();
                buf[pos..pos + bs.len()].copy_from_slice(bs);
                pos += bs.len();
            })?;
            if i + 1 < count && sep_len > 0 {
                self.rope_for_each_chunk_inner(sep_word, |chunk| {
                    let bs = chunk.as_bytes();
                    buf[pos..pos + bs.len()].copy_from_slice(bs);
                    pos += bs.len();
                })?;
            }
            i += 1;
            Ok(())
        })?;
        Word::small_str_from_utf8(&buf[..pos]).ok_or(RtError::InvalidUtf8 { offset: pos })
    }

    /// Returns the Unicode lowercase mapping of a UTF-8 rope in `O(N)` time.
    pub(crate) fn rope_lower_inner(&mut self, word: Word) -> Result<Word, RtError> {
        let text = self.rope_to_string_inner(word)?;
        let lowered = text.to_lowercase();
        self.alloc_rope_str(&lowered)
    }

    /// Returns the Unicode uppercase mapping of a UTF-8 rope in `O(N)` time.
    pub(crate) fn rope_upper_inner(&mut self, word: Word) -> Result<Word, RtError> {
        let text = self.rope_to_string_inner(word)?;
        let uppered = text.to_uppercase();
        self.alloc_rope_str(&uppered)
    }

    /// Trims leading and trailing Unicode whitespace from a UTF-8 rope in `O(N)`.
    pub(crate) fn rope_trim_inner(&mut self, word: Word) -> Result<Word, RtError> {
        let text = self.rope_to_string_inner(word)?;
        self.alloc_rope_str(text.trim())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rope_text_ops_cover_unicode_empty_sep_oom_and_type_errors() {
        let mut heap = RtHeap::new();
        let bad = Word::int(7);
        assert!(heap.rope_codepoints_inner(bad).is_err());
        assert!(heap.rope_lower_inner(bad).is_err());
        assert!(heap.rope_upper_inner(bad).is_err());
        assert!(heap.rope_trim_inner(bad).is_err());
        assert!(heap.rope_split_inner(bad, bad).is_err());

        let s = heap.alloc_rope_str("  a,é,🚀  ").unwrap_or(bad);
        let sep = heap.alloc_rope_str(",").unwrap_or(bad);
        let empty = heap.alloc_rope_str("").unwrap_or(bad);
        assert_ne!(s, bad);
        assert_ne!(sep, bad);
        assert_ne!(empty, bad);
        assert!(heap.rope_split_inner(s, bad).is_err());

        let cps = heap.rope_codepoints_inner(s).unwrap_or(bad);
        let cp_items = heap.pvec_to_vec_inner(cps).unwrap_or_default();
        assert_eq!(cp_items.len(), 9);
        assert_eq!(cp_items[2], Word::int(i64::from('a' as u32)));
        assert_eq!(cp_items[4], Word::int(i64::from('é' as u32)));
        assert_eq!(cp_items[6], Word::int(i64::from('🚀' as u32)));
        let _ = heap.dec_rc_inner(cps);

        let trimmed = heap.rope_trim_inner(s).unwrap_or(bad);
        assert_eq!(heap.rope_to_string_inner(trimmed), Ok("a,é,🚀".to_owned()));
        let parts = heap.rope_split_inner(trimmed, sep).unwrap_or(bad);
        let part_items = heap.pvec_to_vec_inner(parts).unwrap_or_default();
        assert_eq!(part_items.len(), 3);
        assert_eq!(heap.rope_to_string_inner(part_items[1]), Ok("é".to_owned()));
        let _ = heap.dec_rc_inner(parts);

        let chars = heap.rope_split_inner(trimmed, empty).unwrap_or(bad);
        let char_items = heap.pvec_to_vec_inner(chars).unwrap_or_default();
        assert_eq!(char_items.len(), 5);
        assert_eq!(
            heap.rope_to_string_inner(char_items[4]),
            Ok("🚀".to_owned())
        );
        let _ = heap.dec_rc_inner(chars);
        let _ = heap.dec_rc_inner(trimmed);

        let chars_empty = heap.rope_split_inner(empty, empty).unwrap_or(bad);
        assert_eq!(heap.pvec_to_vec_inner(chars_empty), Ok(Vec::new()));
        let _ = heap.dec_rc_inner(chars_empty);
        let _ = heap.dec_rc_inner(s);
        let _ = heap.dec_rc_inner(sep);
        let _ = heap.dec_rc_inner(empty);

        let mixed = heap.alloc_rope_str("HeLLo Äß").unwrap_or(bad);
        let lo = heap.rope_lower_inner(mixed).unwrap_or(bad);
        assert_eq!(heap.rope_to_string_inner(lo), Ok("hello äß".to_owned()));
        let _ = heap.dec_rc_inner(lo);
        let up = heap.rope_upper_inner(mixed).unwrap_or(bad);
        assert_eq!(heap.rope_to_string_inner(up), Ok("HELLO ÄSS".to_owned()));
        let _ = heap.dec_rc_inner(up);
        let _ = heap.dec_rc_inner(mixed);

        // Tight heap budget lets initial strings allocate, then fails mid-split with zero leaks.
        let mut tight = RtHeap::with_memory_limit(1024);
        let seg = "0123456789abcdef";
        let long_csv = vec![seg; 24].join(",");
        let ts = tight.alloc_rope_str(&long_csv).unwrap_or(bad);
        let tsep = tight.alloc_rope_str(",").unwrap_or(bad);
        let tempty = tight.alloc_rope_str("").unwrap_or(bad);
        assert_ne!(ts, bad);
        assert_ne!(tsep, bad);
        assert_ne!(tempty, bad);
        assert!(tight.rope_split_inner(ts, tsep).is_err());
        assert!(tight.rope_split_inner(ts, tempty).is_err());
        let _ = tight.dec_rc_inner(ts);
        let _ = tight.dec_rc_inner(tsep);
        let _ = tight.dec_rc_inner(tempty);
        assert_eq!(tight.live_objects(), 0);
        assert_eq!(heap.live_objects(), 0);
    }

    #[test]
    fn rope_join_covers_empty_single_small_heap_utf8_and_errors() {
        let mut heap = RtHeap::new();
        let bad = Word::int(9);
        let empty_arr = heap.alloc_pvec_inner(&[]).unwrap_or(bad);
        let sep = heap.alloc_rope_str(", ").unwrap_or(bad);
        let empty_sep = heap.alloc_rope_str("").unwrap_or(bad);
        let s1 = heap.alloc_rope_str("a").unwrap_or(bad);
        let s2 = heap.alloc_rope_str("é🚀").unwrap_or(bad);
        let long_el = heap.alloc_rope_str("0123456789abcdef_long").unwrap_or(bad);

        assert!(heap.rope_join_inner(bad, sep).is_err());
        assert!(heap.rope_join_inner(empty_arr, bad).is_err());

        let j0 = heap.rope_join_inner(empty_arr, sep).unwrap_or(bad);
        assert_eq!(heap.rope_to_string_inner(j0), Ok(String::new()));
        assert!(j0.is_small_str());

        let one_small = heap.alloc_pvec_inner(&[s1]).unwrap_or(bad);
        let j1s = heap.rope_join_inner(one_small, sep).unwrap_or(bad);
        assert_eq!(heap.rope_to_string_inner(j1s), Ok("a".to_owned()));
        let _ = heap.dec_rc_inner(j1s);
        let _ = heap.dec_rc_inner(one_small);

        let one_heap = heap.alloc_pvec_inner(&[long_el]).unwrap_or(bad);
        let j1h = heap.rope_join_inner(one_heap, sep).unwrap_or(bad);
        assert_eq!(
            heap.rope_to_string_inner(j1h),
            Ok("0123456789abcdef_long".to_owned())
        );
        let _ = heap.dec_rc_inner(j1h);
        let _ = heap.dec_rc_inner(one_heap);

        let bad_one = heap.alloc_pvec_inner(&[bad]).unwrap_or(bad);
        assert!(heap.rope_join_inner(bad_one, sep).is_err());
        let _ = heap.dec_rc_inner(bad_one);

        let bad_two = heap.alloc_pvec_inner(&[s1, bad]).unwrap_or(bad);
        assert!(heap.rope_join_inner(bad_two, sep).is_err());
        let _ = heap.dec_rc_inner(bad_two);

        let two_small = heap.alloc_pvec_inner(&[s1, s2]).unwrap_or(bad);
        let j_inline = heap.rope_join_inner(two_small, sep).unwrap_or(bad);
        assert!(j_inline.is_small_str());
        assert_eq!(heap.rope_to_string_inner(j_inline), Ok("a, é🚀".to_owned()));
        let j_nosep = heap.rope_join_inner(two_small, empty_sep).unwrap_or(bad);
        assert_eq!(heap.rope_to_string_inner(j_nosep), Ok("aé🚀".to_owned()));
        let _ = heap.dec_rc_inner(two_small);

        let two_heap = heap.alloc_pvec_inner(&[long_el, s2]).unwrap_or(bad);
        let j_heap = heap.rope_join_inner(two_heap, sep).unwrap_or(bad);
        assert_eq!(
            heap.rope_to_string_inner(j_heap),
            Ok("0123456789abcdef_long, é🚀".to_owned())
        );
        let _ = heap.dec_rc_inner(j_heap);
        let j_heap_nosep = heap.rope_join_inner(two_heap, empty_sep).unwrap_or(bad);
        assert_eq!(
            heap.rope_to_string_inner(j_heap_nosep),
            Ok("0123456789abcdef_longé🚀".to_owned())
        );
        let _ = heap.dec_rc_inner(j_heap_nosep);
        let _ = heap.dec_rc_inner(two_heap);

        let pam = heap.alloc_pam_seq_inner(&[s1, s2, long_el]).unwrap_or(bad);
        let j_pam = heap.rope_join_inner(pam, sep).unwrap_or(bad);
        assert_eq!(
            heap.rope_to_string_inner(j_pam),
            Ok("a, é🚀, 0123456789abcdef_long".to_owned())
        );
        let _ = heap.dec_rc_inner(j_pam);
        let _ = heap.dec_rc_inner(pam);

        let arr = heap.alloc_array_inner(&[s1, s2]).unwrap_or(bad);
        let j_arr = heap.rope_join_inner(arr, sep).unwrap_or(bad);
        assert_eq!(heap.rope_to_string_inner(j_arr), Ok("a, é🚀".to_owned()));
        let _ = heap.dec_rc_inner(arr);

        let flat = heap.alloc_flat_i64(&[1, 2], 2).unwrap_or(bad);
        assert!(heap.rope_join_inner(flat, sep).is_err());
        let _ = heap.dec_rc_inner(flat);

        let _ = heap.dec_rc_inner(empty_arr);
        let _ = heap.dec_rc_inner(sep);
        let _ = heap.dec_rc_inner(empty_sep);
        let _ = heap.dec_rc_inner(s1);
        let _ = heap.dec_rc_inner(s2);
        let _ = heap.dec_rc_inner(long_el);
        assert_eq!(heap.live_objects(), 0);
    }
}
