//! Query-local candidate deduplication and bounded top-`k` ranking helpers.
//!
//! Common-case `nearest` (`max_results == 1`) queries execute with **zero**
//! heap allocations by keeping both the single best suggestion ([`TopMatches::One`])
//! and up to 16 visited symbol IDs ([`SeenSyms`]) inline on the stack.

use std::cmp::Ordering;
use std::hash::BuildHasher;

use hashbrown::HashTable;
use rustc_hash::FxBuildHasher;

use crate::interner::{StringInterner, SymId};
use crate::spelling::Suggestion;

const INLINE_SEEN_CAP: usize = 16;

/// Query-local visited-symbol set with zero heap allocation for `<= 16` items
/// and `O(1)` amortized [`HashTable`] spill beyond that threshold.
pub(crate) struct SeenSyms {
    inline: [SymId; INLINE_SEEN_CAP],
    inline_len: usize,
    spill: HashTable<SymId>,
}

impl SeenSyms {
    pub(crate) fn new() -> Self {
        Self {
            inline: [SymId(0); INLINE_SEEN_CAP],
            inline_len: 0,
            spill: HashTable::new(),
        }
    }

    pub(crate) fn contains(&self, sym: SymId) -> bool {
        if self.spill.is_empty() {
            self.inline[..self.inline_len].contains(&sym)
        } else {
            self.spill.find(hash_sym(sym), |&s| s == sym).is_some()
        }
    }

    /// Inserts `sym` and returns `true` iff it was not previously present.
    pub(crate) fn insert(&mut self, sym: SymId) -> bool {
        if self.spill.is_empty() {
            if self.inline[..self.inline_len].contains(&sym) {
                return false;
            }
            if self.inline_len < INLINE_SEEN_CAP {
                self.inline[self.inline_len] = sym;
                self.inline_len += 1;
                return true;
            }
            self.spill = HashTable::with_capacity(INLINE_SEEN_CAP * 2);
            for existing in self.inline {
                let h = hash_sym(existing);
                self.spill.insert_unique(h, existing, hash_sym_ref);
            }
        }
        let h = hash_sym(sym);
        if self.spill.find(h, |&s| s == sym).is_some() {
            return false;
        }
        self.spill.insert_unique(h, sym, hash_sym_ref);
        true
    }
}

/// Bounded top-`k` suggestion collector ranked by `(distance, text, sym)`.
///
/// Uses an inline slot for `max_results == 1` (zero heap allocation) and an
/// in-place binary max-heap (`items[0]` is always the worst retained match) for
/// `max_results > 1` so pushing runs in `O(log k)` worst case even for large `k`.
pub(crate) enum TopMatches {
    One(Option<Suggestion>),
    Many { max: usize, items: Vec<Suggestion> },
}

impl TopMatches {
    pub(crate) fn new(max_results: usize) -> Self {
        if max_results <= 1 {
            Self::One(None)
        } else {
            Self::Many {
                max: max_results,
                items: Vec::new(),
            }
        }
    }

    /// Returns `true` when `self` is full of `distance == 0` exact matches.
    pub(crate) fn is_exact_saturated(&self) -> bool {
        match self {
            Self::One(Some(best)) => best.distance == 0,
            Self::One(None) => false,
            Self::Many { max, items } => items.len() >= *max && items[0].distance == 0,
        }
    }

    /// Returns `true` iff `self` is full and its worst retained suggestion is
    /// already `<= (1, cand_text, cand_sym)`.
    ///
    /// Because AVL buckets yield symbols in strictly ascending `(text, sym)`
    /// order, returning `true` proves no remaining symbol in the bucket can
    /// enter the top-`k` set at distance `1`.
    pub(crate) fn cannot_improve_dist1(
        &self,
        interner: &StringInterner,
        cand_text: &str,
        cand_sym: SymId,
    ) -> bool {
        let worst = match self {
            Self::One(Some(best)) => *best,
            Self::One(None) => return false,
            Self::Many { max, items } => {
                if items.len() < *max {
                    return false;
                }
                items[0]
            }
        };
        cmp_to_dist1(interner, worst, cand_text, cand_sym) != Ordering::Greater
    }

    /// Inserts a unique candidate `cand` (caller ensures `cand.sym` is not
    /// already tracked) into the bounded top-`k` set.
    pub(crate) fn push(&mut self, interner: &StringInterner, cand: Suggestion) {
        match self {
            Self::One(slot) => {
                let replace =
                    slot.is_none_or(|cur| cmp_suggestion(interner, cand, cur) == Ordering::Less);
                if replace {
                    *slot = Some(cand);
                }
            }
            Self::Many { max, items } => {
                if items.len() < *max {
                    items.push(cand);
                    let last = items.len() - 1;
                    sift_up_max(interner, items, last);
                } else if cmp_suggestion(interner, cand, items[0]) == Ordering::Less {
                    items[0] = cand;
                    sift_down_max(interner, items, 0);
                }
            }
        }
    }

    pub(crate) fn into_one(self, interner: &StringInterner) -> Option<Suggestion> {
        match self {
            Self::One(slot) => slot,
            Self::Many { items, .. } => items
                .into_iter()
                .min_by(|a, b| cmp_suggestion(interner, *a, *b)),
        }
    }

    pub(crate) fn into_vec(self, interner: &StringInterner) -> Vec<Suggestion> {
        match self {
            Self::One(Some(best)) => vec![best],
            Self::One(None) => Vec::new(),
            Self::Many { mut items, .. } => {
                items.sort_unstable_by(|a, b| cmp_suggestion(interner, *a, *b));
                items
            }
        }
    }
}

#[inline]
fn cmp_suggestion(interner: &StringInterner, a: Suggestion, b: Suggestion) -> Ordering {
    (a.distance, interner.resolve_or_empty(a.sym), a.sym).cmp(&(
        b.distance,
        interner.resolve_or_empty(b.sym),
        b.sym,
    ))
}

#[inline]
fn cmp_to_dist1(
    interner: &StringInterner,
    existing: Suggestion,
    cand_text: &str,
    cand_sym: SymId,
) -> Ordering {
    (
        existing.distance,
        interner.resolve_or_empty(existing.sym),
        existing.sym,
    )
        .cmp(&(1, cand_text, cand_sym))
}

fn sift_up_max(interner: &StringInterner, heap: &mut [Suggestion], mut idx: usize) {
    while idx > 0 {
        let parent = (idx - 1) >> 1;
        if cmp_suggestion(interner, heap[idx], heap[parent]) == Ordering::Greater {
            heap.swap(idx, parent);
            idx = parent;
        } else {
            break;
        }
    }
}

fn sift_down_max(interner: &StringInterner, heap: &mut [Suggestion], mut idx: usize) {
    let len = heap.len();
    loop {
        let left = (idx << 1) + 1;
        if left >= len {
            break;
        }
        let right = left + 1;
        let largest = if right < len
            && cmp_suggestion(interner, heap[right], heap[left]) == Ordering::Greater
        {
            right
        } else {
            left
        };
        if cmp_suggestion(interner, heap[largest], heap[idx]) == Ordering::Greater {
            heap.swap(idx, largest);
            idx = largest;
        } else {
            break;
        }
    }
}

#[inline]
fn hash_sym(sym: SymId) -> u64 {
    FxBuildHasher.hash_one(sym)
}

#[inline]
fn hash_sym_ref(sym: &SymId) -> u64 {
    hash_sym(*sym)
}

#[cfg(test)]
mod tests {
    use super::super::MatchKind;
    use super::*;

    #[test]
    fn top_matches_many_into_one_returns_best_not_worst() {
        let mut it = StringInterner::new();
        let sa = it.intern("alpha");
        let sb = it.intern("beta");
        let sc = it.intern("gamma");
        let mut tm = TopMatches::new(3);
        tm.push(
            &it,
            Suggestion {
                sym: sc,
                distance: 2,
                kind: MatchKind::OneEdit,
            },
        );
        tm.push(
            &it,
            Suggestion {
                sym: sa,
                distance: 1,
                kind: MatchKind::OneEdit,
            },
        );
        tm.push(
            &it,
            Suggestion {
                sym: sb,
                distance: 1,
                kind: MatchKind::OneEdit,
            },
        );
        assert_eq!(
            tm.into_one(&it),
            Some(Suggestion {
                sym: sa,
                distance: 1,
                kind: MatchKind::OneEdit,
            })
        );
    }
}
