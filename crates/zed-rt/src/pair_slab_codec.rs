//! Lossless iterative `O(1)`-stack boundary codecs converting between compact 24-byte
//! [`crate::pair_slab::NichedPairNode`] trees and canonical 16-byte [`crate::word::Word`]s,
//! plus safe heap-scoped [`OwnedNichedPair`] handles for `#![forbid(unsafe_code)]` callers.

use crate::heap::{RtError, RtHeap};
use crate::pair_slab::niched_raw_is_sentinel;
use crate::word::Word;

/// Safe, heap-scoped owned handle to a live 24-byte [`crate::pair_slab::NichedPairNode`]
/// (or sentinel `0`). Enables `#![forbid(unsafe_code)]` callers to allocate, compose, and
/// release niched-pair trees without raw-pointer `unsafe` blocks or extra OS allocation.
#[derive(Debug)]
pub struct OwnedNichedPair {
    heap_id: u64,
    raw: u64,
}

impl OwnedNichedPair {
    /// Returns the zero sentinel leaf handle (valid on any [`RtHeap`]).
    #[inline]
    #[must_use]
    pub const fn leaf() -> Self {
        Self { heap_id: 0, raw: 0 }
    }

    /// Returns the raw 64-bit representation for diagnostics, identity checks, or hashing.
    #[inline]
    #[must_use]
    pub const fn raw(&self) -> u64 {
        self.raw
    }
}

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
    /// Safe owned wrapper over [`RtHeap::alloc_niched_pair`]: verifies `left` and `right`
    /// belong to `self` (or are sentinels), transfers ownership, and returns an
    /// [`OwnedNichedPair`] bound to `self`. Releases any `self`-owned children on error.
    #[inline]
    pub fn alloc_niched_pair_owned(
        &mut self,
        left: OwnedNichedPair,
        right: OwnedNichedPair,
    ) -> Result<OwnedNichedPair, RtError> {
        let hid = self.ensure_heap_id();
        let bad_l = left.raw != 0 && left.heap_id != hid;
        let bad_r = right.raw != 0 && right.heap_id != hid;
        if bad_l || bad_r {
            if !bad_l {
                let _ = self.release_niched_pair(left);
            }
            if !bad_r {
                let _ = self.release_niched_pair(right);
            }
            return Err(RtError::RefCount {
                reason: "niched pair does not belong to this RtHeap",
            });
        }
        match self.alloc_niched_pair(left.raw, right.raw) {
            Ok(raw) => Ok(OwnedNichedPair { heap_id: hid, raw }),
            Err(err) => {
                let _ = self.release_niched_pair(left);
                let _ = self.release_niched_pair(right);
                Err(err)
            }
        }
    }

    /// Safe owned wrapper over [`RtHeap::dec_rc_niched_pair`]: verifies `pair` belongs to
    /// `self` (or is a sentinel) and iteratively releases its tree.
    #[inline]
    pub fn release_niched_pair(&mut self, pair: OwnedNichedPair) -> Result<(), RtError> {
        if pair.raw == 0 {
            return Ok(());
        }
        if self.heap_id() == 0 || pair.heap_id != self.heap_id() {
            return Err(RtError::RefCount {
                reason: "niched pair does not belong to this RtHeap",
            });
        }
        #[expect(
            unsafe_code,
            reason = "releasing heap-verified OwnedNichedPair allocated by self"
        )]
        // SAFETY: `OwnedNichedPair` is only constructed by `alloc_niched_pair_owned` on
        // `self` (verified via `heap_id`), consumed by move, and holds a live tree.
        unsafe {
            self.dec_rc_niched_pair(pair.raw)
        }
    }

    /// Materializes a [`crate::pair_slab::NichedPairNode`] tree into canonical [`Word`]s
    /// (`Word::atom(sentinel)` for `0`, tagged atoms for `(raw & 7) == 1`, and 2-element
    /// `ObjTag::Tuple` for interior nodes) iteratively with zero call-stack recursion.
    ///
    /// # Safety
    /// - `raw` must be either a sentinel (`0` or `(raw & 7) == 1`) or a valid, aligned, live
    ///   [`crate::pair_slab::NichedPairNode`] pointer previously allocated on `self` whose
    ///   entire transitively reachable niched-pair subtree is live and owned by `self`.
    /// - No other thread may concurrently free or non-atomically mutate nodes reachable from `raw`.
    #[expect(
        unsafe_code,
        reason = "dereferences caller-supplied raw NichedPairNode tree during Word materialization"
    )]
    pub unsafe fn niched_pair_to_word(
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
                        // SAFETY: Caller guarantees `raw` and all reachable non-sentinel nodes
                        // (`cur`) are valid, live `NichedPairNode` pointers owned by `self`.
                        let l_res = unsafe { self.niched_pair_get(cur, 0) };
                        let l = match l_res {
                            Ok(v) => v,
                            Err(err) => {
                                for w in vals {
                                    self.release_live(w);
                                }
                                return Err(err);
                            }
                        };
                        // SAFETY: `cur` was just validated live by `niched_pair_get(cur, 0)`.
                        let r = unsafe { self.niched_pair_get(cur, 1)? };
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
    ///
    /// # Safety
    /// - `word` must be either an inline scalar (e.g. `Word::atom`) or a valid, live heap
    ///   pointer belonging to `self`, and every transitively reachable tuple element must
    ///   likewise be a valid scalar or live heap pointer on `self`.
    /// - No other thread may concurrently free or non-atomically mutate nodes reachable from `word`.
    #[expect(
        unsafe_code,
        reason = "dereferences caller-supplied raw Word tree during NichedPairNode encoding"
    )]
    pub unsafe fn word_to_niched_pair(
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
                                // SAFETY: Every entry in `vals` is a sentinel or freshly allocated
                                // live `NichedPairNode` owned exclusively by `self`.
                                unsafe {
                                    for v in vals {
                                        let _ = self.dec_rc_niched_pair(v);
                                    }
                                }
                                return Err(err);
                            }
                        };
                        let len = items.len();
                        if len != 2 {
                            // SAFETY: Every entry in `vals` is a sentinel or freshly allocated
                            // live `NichedPairNode` owned exclusively by `self`.
                            unsafe {
                                for v in vals {
                                    let _ = self.dec_rc_niched_pair(v);
                                }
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
                            // SAFETY: `left`, `right`, and all entries in `vals` are sentinels or
                            // freshly allocated live `NichedPairNode`s owned exclusively by `self`.
                            unsafe {
                                let _ = self.dec_rc_niched_pair(left);
                                let _ = self.dec_rc_niched_pair(right);
                                for v in vals {
                                    let _ = self.dec_rc_niched_pair(v);
                                }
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
