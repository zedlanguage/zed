//! Runtime string view (`::codepoints`) and text methods (`.split`, `.lower`,
//! `.upper`, `.trim`) over AVL-balanced immutable UTF-8 ropes (`R9-04c/A4`).

#![forbid(unsafe_code)]

use crate::ObjTag;
use crate::heap::{RtError, RtHeap};
use crate::pvec::PVEC_BRANCH;
use crate::rope_balance::MAX_ROPE_LEAF_BYTES;
use crate::word::{SMALL_INLINE_CAP, Word};

enum RopeStrRef {
    Inline([u8; SMALL_INLINE_CAP], usize),
    Owned(String),
}

impl RopeStrRef {
    fn as_str(&self) -> &str {
        match self {
            Self::Inline(buf, len) => std::str::from_utf8(&buf[..*len]).unwrap_or(""),
            Self::Owned(s) => s.as_str(),
        }
    }
}

struct PVecStreamBuilder {
    chunk: [Word; PVEC_BRANCH],
    buf_len: usize,
    leaves: Vec<Word>,
    total: u64,
}

impl PVecStreamBuilder {
    const fn new() -> Self {
        Self {
            chunk: [Word::unit(); PVEC_BRANCH],
            buf_len: 0,
            leaves: Vec::new(),
            total: 0,
        }
    }

    fn push_owned(&mut self, heap: &mut RtHeap, piece: Word) -> Result<(), RtError> {
        if self.buf_len == PVEC_BRANCH {
            match heap.alloc_pvec_node(&self.chunk) {
                Ok(leaf) => {
                    self.leaves.push(leaf);
                    self.buf_len = 0;
                }
                Err(err) => {
                    heap.release_live(piece);
                    return Err(err);
                }
            }
        }
        self.chunk[self.buf_len] = piece;
        self.buf_len += 1;
        self.total += 1;
        Ok(())
    }

    fn abort(self, heap: &mut RtHeap) {
        heap.release_pvec_words(&self.chunk[..self.buf_len]);
        heap.release_pvec_words(&self.leaves);
    }

    fn finish(self, heap: &mut RtHeap) -> Result<Word, RtError> {
        if self.total == 0 {
            return heap.alloc_pvec_inner(&[]);
        }
        let tail = match heap.alloc_pvec_node(&self.chunk[..self.buf_len]) {
            Ok(t) => t,
            Err(err) => {
                self.abort(heap);
                return Err(err);
            }
        };
        heap.pack_pvec_levels(self.leaves, tail, self.total)
    }
}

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
    fn rope_to_str_ref(&self, word: Word) -> Result<RopeStrRef, RtError> {
        if word.is_small_str() {
            let (buf, len) = word.unpack_small_bytes();
            Ok(RopeStrRef::Inline(buf, len))
        } else {
            Ok(RopeStrRef::Owned(self.rope_to_string_inner(word)?))
        }
    }

    pub(crate) fn rope_split_inner(&mut self, word: Word, sep_word: Word) -> Result<Word, RtError> {
        let text_ref = self.rope_to_str_ref(word)?;
        let sep_ref = self.rope_to_str_ref(sep_word)?;
        let text = text_ref.as_str();
        let sep = sep_ref.as_str();
        let mut builder = PVecStreamBuilder::new();
        let res: Result<(), RtError> = if sep.is_empty() {
            text.chars().try_for_each(|ch| {
                let piece = self.alloc_rope_from_codepoint(ch as u32)?;
                builder.push_owned(self, piece)
            })
        } else {
            text.split(sep).try_for_each(|seg| {
                let piece = self.alloc_rope_str(seg)?;
                builder.push_owned(self, piece)
            })
        };
        if let Err(err) = res {
            builder.abort(self);
            return Err(err);
        }
        builder.finish(self)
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
        let sep_len = self.rope_byte_len_inner(sep_word)? as usize;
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
            let el_len = self.rope_byte_len_inner(el)? as usize;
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
        if total <= MAX_ROPE_LEAF_BYTES {
            return self.rope_join_leaf_inner(arr_word, sep_word, count, sep_len, total);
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

    fn rope_join_into_buf(
        &self,
        arr_word: Word,
        sep_word: Word,
        count: u64,
        sep_len: usize,
        buf: &mut [u8],
    ) -> Result<usize, RtError> {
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
        Ok(pos)
    }

    fn rope_join_inline_inner(
        &self,
        arr_word: Word,
        sep_word: Word,
        count: u64,
        sep_len: usize,
    ) -> Result<Word, RtError> {
        let mut buf = [0u8; SMALL_INLINE_CAP];
        let pos = self.rope_join_into_buf(arr_word, sep_word, count, sep_len, &mut buf)?;
        Word::small_str_from_utf8(&buf[..pos]).ok_or(RtError::InvalidUtf8 { offset: pos })
    }

    fn rope_join_leaf_inner(
        &mut self,
        arr_word: Word,
        sep_word: Word,
        count: u64,
        sep_len: usize,
        total: usize,
    ) -> Result<Word, RtError> {
        let mut buf = [0u8; MAX_ROPE_LEAF_BYTES];
        let pos = self.rope_join_into_buf(arr_word, sep_word, count, sep_len, &mut buf[..total])?;
        self.alloc_rope_leaf_str(std::str::from_utf8(&buf[..pos]).unwrap_or(""))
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
    fn rope_text_ops_cover_unicode_empty_sep_streaming_oom_and_type_errors() {
        let mut heap = RtHeap::new();
        let bad = Word::int(7);
        for res in [
            heap.rope_codepoints_inner(bad),
            heap.rope_lower_inner(bad),
            heap.rope_upper_inner(bad),
            heap.rope_trim_inner(bad),
            heap.rope_split_inner(bad, bad),
        ] {
            assert!(res.is_err());
        }
        let s = heap.alloc_rope_str("  a,é,🚀  ").unwrap_or(bad);
        let sep = heap.alloc_rope_str(",").unwrap_or(bad);
        let empty = heap.alloc_rope_str("").unwrap_or(bad);
        assert!(heap.rope_split_inner(s, bad).is_err());

        let cps = heap.rope_codepoints_inner(s).unwrap_or(bad);
        let cp_items = heap.pvec_to_vec_inner(cps).unwrap_or_default();
        assert_eq!(cp_items.len(), 9);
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
        let chars_empty = heap.rope_split_inner(empty, empty).unwrap_or(bad);
        assert_eq!(heap.pvec_to_vec_inner(chars_empty), Ok(Vec::new()));

        let mixed = heap.alloc_rope_str("HeLLo Äß").unwrap_or(bad);
        let lo = heap.rope_lower_inner(mixed).unwrap_or(bad);
        let up = heap.rope_upper_inner(mixed).unwrap_or(bad);
        assert_eq!(heap.rope_to_string_inner(lo), Ok("hello äß".to_owned()));
        assert_eq!(heap.rope_to_string_inner(up), Ok("HELLO ÄSS".to_owned()));
        for w in [chars, trimmed, chars_empty, s, sep, empty, mixed, lo, up] {
            let _ = heap.dec_rc_inner(w);
        }

        // Streaming > 2 chunks (70 segs) + OOM mid-chunk/tail unwind with 0 leaks.
        let src_str = (0..70)
            .map(|i| format!("s{i:02}"))
            .collect::<Vec<_>>()
            .join("&&&");
        let hs = heap.alloc_rope_str(&src_str).unwrap_or(bad);
        let hsep = heap.alloc_rope_str("&&&").unwrap_or(bad);
        let hrep = heap.alloc_rope_str("&&").unwrap_or(bad);
        let hp = heap.rope_split_inner(hs, hsep).unwrap_or(bad);
        let hj = heap.rope_join_inner(hp, hrep).unwrap_or(bad);
        assert_eq!(heap.pvec_len_inner(hp), Ok(70));
        assert_eq!(
            heap.rope_to_string_inner(hj),
            Ok(src_str.replace("&&&", "&&"))
        );
        for w in [hs, hsep, hrep, hp, hj] {
            let _ = heap.dec_rc_inner(w);
        }
        for limit in [256u64, 512, 768, 1024, 1280, 1536, 1792, 2048] {
            let mut tight = RtHeap::with_memory_limit(limit);
            let long_csv = vec!["0123456789abcdef"; 40].join(",");
            if let Ok(ts) = tight.alloc_rope_str(&long_csv) {
                let tc = tight.alloc_rope_str(",").unwrap_or(bad);
                let te = tight.alloc_rope_str("").unwrap_or(bad);
                if let Ok(p) = tight.rope_split_inner(ts, tc) {
                    let _ = tight.dec_rc_inner(p);
                }
                if let Ok(p) = tight.rope_split_inner(ts, te) {
                    let _ = tight.dec_rc_inner(p);
                }
                let _ = tight.dec_rc_inner(ts);
            }
            assert_eq!(tight.live_objects(), 0);
        }
        let tiny_csv = vec!["a"; 40].join(",");
        for limit in [128u64, 384, 600, 900, 1150] {
            let mut tight = RtHeap::with_memory_limit(limit);
            if let Ok(ts) = tight.alloc_rope_str(&tiny_csv) {
                let tc = tight.alloc_rope_str(",").unwrap_or(bad);
                if let Ok(p) = tight.rope_split_inner(ts, tc) {
                    let _ = tight.dec_rc_inner(p);
                }
                let _ = tight.dec_rc_inner(ts);
            }
            assert_eq!(tight.live_objects(), 0);
        }
        assert_eq!(heap.live_objects(), 0);
    }

    #[test]
    fn rope_join_covers_empty_single_small_leaf_multi_leaf_utf8_and_errors() {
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
        assert!(j0.is_small_str() && heap.rope_to_string_inner(j0) == Ok(String::new()));
        let one_h = heap.alloc_pvec_inner(&[long_el]).unwrap_or(bad);
        let j1h = heap.rope_join_inner(one_h, sep).unwrap_or(bad);
        assert_eq!(
            heap.rope_to_string_inner(j1h),
            Ok("0123456789abcdef_long".to_owned())
        );
        let bad_one = heap.alloc_pvec_inner(&[bad]).unwrap_or(bad);
        let bad_two = heap.alloc_pvec_inner(&[s1, bad]).unwrap_or(bad);
        assert!(heap.rope_join_inner(bad_one, sep).is_err());
        assert!(heap.rope_join_inner(bad_two, sep).is_err());
        let two_s = heap.alloc_pvec_inner(&[s1, s2]).unwrap_or(bad);
        let j_in = heap.rope_join_inner(two_s, sep).unwrap_or(bad);
        assert!(j_in.is_small_str() && heap.rope_to_string_inner(j_in) == Ok("a, é🚀".to_owned()));
        let mut tj = RtHeap::with_memory_limit(1400);
        if let (Ok(ts1), Ok(ts2)) = (tj.alloc_rope_str(&"x".repeat(600)), tj.alloc_rope_str(","))
            && let Ok(ta) = tj.alloc_pvec_inner(&[ts1, ts1])
        {
            assert!(tj.rope_join_inner(ta, ts2).is_err());
            let _ = tj.dec_rc_inner(ta);
            let _ = tj.dec_rc_inner(ts1);
        }
        let j_in0 = heap.rope_join_inner(two_s, empty_sep).unwrap_or(bad);
        assert_eq!(heap.rope_to_string_inner(j_in0), Ok("aé🚀".to_owned()));

        let two_h = heap.alloc_pvec_inner(&[long_el, s2]).unwrap_or(bad);
        let j_leaf = heap.rope_join_inner(two_h, sep).unwrap_or(bad);
        assert_eq!(
            heap.rope_to_string_inner(j_leaf),
            Ok("0123456789abcdef_long, é🚀".to_owned())
        );
        let j_leaf0 = heap.rope_join_inner(two_h, empty_sep).unwrap_or(bad);
        assert_eq!(
            heap.rope_to_string_inner(j_leaf0),
            Ok("0123456789abcdef_longé🚀".to_owned())
        );

        // > MAX_ROPE_LEAF_BYTES (> 1024 B) multi-leaf join path.
        let big_str = vec!["abcdefghij"; 140].join(",");
        let big = heap.alloc_rope_str(&big_str).unwrap_or(bad);
        let comma = heap.alloc_rope_str(",").unwrap_or(bad);
        let bp = heap.rope_split_inner(big, comma).unwrap_or(bad);
        let bj = heap.rope_join_inner(bp, sep).unwrap_or(bad);
        assert_eq!(
            heap.rope_to_string_inner(bj),
            Ok(big_str.replace(',', ", "))
        );

        let pam = heap.alloc_pam_seq_inner(&[s1, s2, long_el]).unwrap_or(bad);
        let j_pam = heap.rope_join_inner(pam, sep).unwrap_or(bad);
        assert_eq!(
            heap.rope_to_string_inner(j_pam),
            Ok("a, é🚀, 0123456789abcdef_long".to_owned())
        );
        let arr = heap.alloc_array_inner(&[s1, s2]).unwrap_or(bad);
        let j_arr = heap.rope_join_inner(arr, sep).unwrap_or(bad);
        assert_eq!(heap.rope_to_string_inner(j_arr), Ok("a, é🚀".to_owned()));
        let flat = heap.alloc_flat_i64(&[1, 2], 2).unwrap_or(bad);
        assert!(heap.rope_join_inner(flat, sep).is_err());

        for w in [
            one_h, j1h, bad_one, bad_two, two_s, two_h, j_leaf, j_leaf0, big, comma, bp, bj, pam,
            j_pam, arr, flat, empty_arr, sep, empty_sep, s1, s2, long_el,
        ] {
            let _ = heap.dec_rc_inner(w);
        }
        assert_eq!(heap.live_objects(), 0);
    }
}
