//! Lossless iterative `O(1)`-stack boundary codecs converting between compact 24-byte
//! [`crate::pair_slab::NichedPairNode`] trees and canonical 16-byte [`crate::word::Word`]s.

use crate::heap::{RtError, RtHeap};
use crate::pair_slab::niched_raw_is_sentinel;
use crate::word::Word;

/// Decodes a sentinel or low-bit-tagged bare atom (`raw == 0` -> `sentinel_atom_id`,
/// `(raw & 7) == 1` -> `(raw >> 3) as u32`) into a canonical [`Word`].
#[inline]
#[must_use]
pub fn decode_niched_sentinel(raw: u64, sentinel_atom_id: u32) -> Word {
    if raw == 0 {
        Word::atom(sentinel_atom_id)
    } else if (raw & 7) == 1 {
        Word::atom((raw >> 3) as u32)
    } else {
        Word::atom(sentinel_atom_id)
    }
}

/// Encodes a bare atom ID into a niched 64-bit value (`0` for `sentinel_atom_id`,
/// `((atom_id as u64) << 3) | 1` for any other bare atom such as `#stack_overflow`).
#[inline]
#[must_use]
pub const fn encode_niched_atom(atom_id: u32, sentinel_atom_id: u32) -> u64 {
    if atom_id == sentinel_atom_id {
        0
    } else {
        ((atom_id as u64) << 3) | 1
    }
}

impl RtHeap {
    /// Materializes a [`crate::pair_slab::NichedPairNode`] tree into canonical [`Word`]s
    /// (`Word::atom(sentinel)` for `0`, tagged atoms for `(raw & 7) == 1`, and 2-element
    /// `ObjTag::Tuple` for interior nodes) iteratively with zero call-stack recursion.
    pub fn niched_pair_to_word(
        &mut self,
        raw: u64,
        sentinel_atom_id: u32,
    ) -> Result<Word, RtError> {
        if niched_raw_is_sentinel(raw) {
            return Ok(decode_niched_sentinel(raw, sentinel_atom_id));
        }
        enum Step {
            Visit(u64),
            Build,
        }
        let mut stack = vec![Step::Visit(raw)];
        let mut vals: Vec<Word> = Vec::new();
        while let Some(step) = stack.pop() {
            match step {
                Step::Visit(cur) => {
                    if niched_raw_is_sentinel(cur) {
                        vals.push(decode_niched_sentinel(cur, sentinel_atom_id));
                    } else {
                        let l = match self.niched_pair_get(cur, 0) {
                            Ok(v) => v,
                            Err(err) => {
                                for w in vals {
                                    self.release_live(w);
                                }
                                return Err(err);
                            }
                        };
                        let r = self.niched_pair_get(cur, 1)?;
                        stack.push(Step::Build);
                        stack.push(Step::Visit(r));
                        stack.push(Step::Visit(l));
                    }
                }
                Step::Build => {
                    let right = vals.pop().unwrap_or_else(Word::unit);
                    let left = vals.pop().unwrap_or_else(Word::unit);
                    match self.alloc_tuple_pair_owned_inner(left, right) {
                        Ok(pair) => vals.push(pair),
                        Err(err) => {
                            self.release_live(left);
                            self.release_live(right);
                            for w in vals {
                                self.release_live(w);
                            }
                            return Err(err);
                        }
                    }
                }
            }
        }
        let fallback = Word::atom(sentinel_atom_id);
        Ok(vals.pop().unwrap_or(fallback))
    }

    /// Converts a canonical [`Word`] tree (`Word::atom(...)` or 2-element `ObjTag::Tuple`)
    /// into compact 24-byte [`crate::pair_slab::NichedPairNode`]s iteratively with zero recursion.
    pub fn word_to_niched_pair(
        &mut self,
        word: Word,
        sentinel_atom_id: u32,
    ) -> Result<u64, RtError> {
        if let Some(aid) = word.as_atom() {
            return Ok(encode_niched_atom(aid, sentinel_atom_id));
        }
        enum Step {
            Visit(Word),
            Build,
        }
        let mut stack = vec![Step::Visit(word)];
        let mut vals: Vec<u64> = Vec::new();
        while let Some(step) = stack.pop() {
            match step {
                Step::Visit(cur) => {
                    if let Some(aid) = cur.as_atom() {
                        vals.push(encode_niched_atom(aid, sentinel_atom_id));
                    } else {
                        let items = match self.tuple_items_inner(cur) {
                            Ok(it) => it,
                            Err(err) => {
                                for v in vals {
                                    let _ = self.dec_rc_niched_pair(v);
                                }
                                return Err(err);
                            }
                        };
                        let len = items.len();
                        if len != 2 {
                            for v in vals {
                                let _ = self.dec_rc_niched_pair(v);
                            }
                            return Err(RtError::OutOfBounds { index: 2, len });
                        }
                        let (l, r) = (items[0], items[1]);
                        stack.push(Step::Build);
                        stack.push(Step::Visit(r));
                        stack.push(Step::Visit(l));
                    }
                }
                Step::Build => {
                    let right = vals.pop().unwrap_or(0);
                    let left = vals.pop().unwrap_or(0);
                    match self.alloc_niched_pair(left, right) {
                        Ok(node) => vals.push(node),
                        Err(err) => {
                            let _ = self.dec_rc_niched_pair(left);
                            let _ = self.dec_rc_niched_pair(right);
                            for v in vals {
                                let _ = self.dec_rc_niched_pair(v);
                            }
                            return Err(err);
                        }
                    }
                }
            }
        }
        Ok(vals.pop().unwrap_or(0))
    }
}
