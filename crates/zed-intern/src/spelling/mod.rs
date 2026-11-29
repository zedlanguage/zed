//! `O(L)` prefix-hash deletion-neighborhood [`SpellingIndex`] for typo suggestions.
//!
//! Each indexed symbol of scalar length `L` inserts `2L + 2` integer hash keys
//! derived in `O(L)` from rolling Mersenne-prime prefix hashes:
//! - exact full-word hash,
//! - all `L` single-character deletion hashes (without position, for insert/delete),
//! - all `L` positioned single-character deletion hashes (for substitution), and
//! - case-and-underscore folded hash (`myVar` <-> `my_var`).
//!
//! Queries probe `O(L)` keys (exact, deletions, positioned deletions, adjacent
//! swaps, and folded spelling), verify every candidate against the interned
//! string, and rank results deterministically by `(distance, text, sym)`.
//! Buckets are stored in a flat `Vec` posting arena with zero per-bucket heap
//! allocations and zero hash-table iteration.

use std::hash::BuildHasher;

use hashbrown::HashTable;
use rustc_hash::FxBuildHasher;

use crate::interner::{StringInterner, SymId};
use crate::rolling::{PrefixHash, hash_folded, matches_folded, osa_distance_le_one};
use crate::sym_set::SymSet;

#[cfg(test)]
mod tests;

const NO_NEXT: u32 = u32::MAX;

/// Classification of how a dictionary symbol matched a query.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MatchKind {
    /// Identical spelling (edit distance `0`).
    Exact,
    /// Single-slip edit: 1 insertion, deletion, substitution, or adjacent swap.
    OneEdit,
    /// Identical after dropping `'_'` and Unicode lowercasing (`myVar` vs `my_var`).
    CaseFolded,
}

/// A deterministic spelling suggestion returned by [`SpellingIndex`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Suggestion {
    /// Interned handle of the suggested symbol.
    pub sym: SymId,
    /// Edit distance (`0` for exact match, `1` for one-slip edit or case-folded match).
    pub distance: u8,
    /// Classification of the match.
    pub kind: MatchKind,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u8)]
enum KeyKind {
    Exact = 0,
    Del = 1,
    DelAt = 2,
    Folded = 3,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
struct SpellingKey {
    kind: KeyKind,
    len: u32,
    pos: u32,
    hash: u64,
}

impl SpellingKey {
    const fn exact(len: u32, hash: u64) -> Self {
        Self {
            kind: KeyKind::Exact,
            len,
            pos: 0,
            hash,
        }
    }

    const fn del(len: u32, hash: u64) -> Self {
        Self {
            kind: KeyKind::Del,
            len,
            pos: 0,
            hash,
        }
    }

    const fn del_at(len: u32, pos: u32, hash: u64) -> Self {
        Self {
            kind: KeyKind::DelAt,
            len,
            pos,
            hash,
        }
    }

    const fn folded(len: u32, hash: u64) -> Self {
        Self {
            kind: KeyKind::Folded,
            len,
            pos: 0,
            hash,
        }
    }
}

#[derive(Clone, Copy, Debug)]
struct Posting {
    sym: SymId,
    next: u32,
}

#[derive(Clone, Copy, Debug)]
struct BucketHead {
    key: SpellingKey,
    head: u32,
}

/// `O(L)` prefix-hash spelling index supporting deterministic typo suggestions.
#[derive(Clone, Debug, Default)]
pub struct SpellingIndex {
    buckets: HashTable<BucketHead>,
    postings: Vec<Posting>,
    indexed: SymSet,
}

impl SpellingIndex {
    /// Creates an empty spelling index.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Creates an empty index pre-allocated for `symbols` entries totaling roughly
    /// `approx_total_chars` Unicode scalars.
    #[must_use]
    pub fn with_capacity(symbols: usize, approx_total_chars: usize) -> Self {
        let est_postings = approx_total_chars
            .saturating_mul(2)
            .saturating_add(symbols.saturating_mul(2));
        Self {
            buckets: HashTable::with_capacity(est_postings),
            postings: Vec::with_capacity(est_postings),
            indexed: SymSet::with_capacity(symbols),
        }
    }

    /// Builds a [`SpellingIndex`] containing every symbol currently in `interner`.
    #[must_use]
    pub fn from_interner(interner: &StringInterner) -> Self {
        let mut index = Self::with_capacity(interner.len(), interner.byte_len());
        for (sym, _) in interner.iter() {
            let _ = index.insert(interner, sym);
        }
        index
    }

    /// Returns the number of distinct symbols indexed.
    #[must_use]
    pub fn len(&self) -> usize {
        self.indexed.len()
    }

    /// Returns `true` when no symbols are indexed.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.indexed.is_empty()
    }

    /// Returns `true` if `sym` has been inserted into this index.
    #[must_use]
    pub fn contains(&self, sym: SymId) -> bool {
        self.indexed.contains(sym)
    }

    /// Removes all indexed entries while retaining allocated storage.
    pub fn clear(&mut self) {
        self.buckets.clear();
        self.postings.clear();
        self.indexed.clear();
    }

    /// Indexes `sym` using its text from `interner`.
    ///
    /// Returns `true` if newly added, or `false` if already indexed or unknown.
    pub fn insert(&mut self, interner: &StringInterner, sym: SymId) -> bool {
        let Some(text) = interner.resolve(sym) else {
            return false;
        };
        if !self.indexed.insert(sym) {
            return false;
        }

        let ph = PrefixHash::new(text);
        let len = u32::try_from(ph.char_len()).unwrap_or(u32::MAX);
        self.push_posting(SpellingKey::exact(len, ph.full_hash()), sym);

        let del_len = len.saturating_sub(1);
        for i in 0..ph.char_len() {
            let h_del = ph.delete_at(i);
            let pos = u32::try_from(i).unwrap_or(u32::MAX);
            self.push_posting(SpellingKey::del(del_len, h_del), sym);
            self.push_posting(SpellingKey::del_at(len, pos, h_del), sym);
        }

        let (folded_len, folded_hash) = hash_folded(text);
        if folded_len > 0 {
            self.push_posting(SpellingKey::folded(folded_len, folded_hash), sym);
        }
        true
    }

    /// Returns up to `max_results` deterministic suggestions for `query`,
    /// ranked by `(distance, lexicographic_text, sym)`.
    #[must_use]
    pub fn suggest(
        &self,
        interner: &StringInterner,
        query: &str,
        max_results: usize,
    ) -> Vec<Suggestion> {
        if max_results == 0 || self.is_empty() {
            return Vec::new();
        }
        let mut results = self.collect_matches(interner, query, None, true);
        results.truncate(max_results);
        results
    }

    /// Returns up to `max_results` non-exact typo suggestions (`distance > 0`),
    /// ranked deterministically by `(distance, lexicographic_text, sym)`.
    #[must_use]
    pub fn suggest_typos(
        &self,
        interner: &StringInterner,
        query: &str,
        max_results: usize,
    ) -> Vec<Suggestion> {
        if max_results == 0 || self.is_empty() {
            return Vec::new();
        }
        let mut results = self.collect_matches(interner, query, None, false);
        results.truncate(max_results);
        results
    }

    /// Returns the single highest-ranked suggestion for `query`, if any.
    #[must_use]
    pub fn nearest(&self, interner: &StringInterner, query: &str) -> Option<Suggestion> {
        self.suggest(interner, query, 1).into_iter().next()
    }

    /// Returns the single highest-ranked suggestion for `query` restricted to
    /// symbols present in `visible`.
    #[must_use]
    pub fn nearest_in_scope(
        &self,
        interner: &StringInterner,
        query: &str,
        visible: &SymSet,
    ) -> Option<Suggestion> {
        if self.is_empty() || visible.is_empty() {
            return None;
        }
        let results = self.collect_matches(interner, query, Some(visible), true);
        results.into_iter().next()
    }

    fn collect_matches(
        &self,
        interner: &StringInterner,
        query: &str,
        visible: Option<&SymSet>,
        include_exact: bool,
    ) -> Vec<Suggestion> {
        let ph = PrefixHash::new(query);
        let len = u32::try_from(ph.char_len()).unwrap_or(u32::MAX);
        let mut out = Vec::new();

        if include_exact {
            let key = SpellingKey::exact(len, ph.full_hash());
            self.probe_edit_bucket(key, interner, query, visible, true, &mut out);
        }

        let del_key = SpellingKey::del(len, ph.full_hash());
        self.probe_edit_bucket(del_key, interner, query, visible, include_exact, &mut out);

        let del_len = len.saturating_sub(1);
        for i in 0..ph.char_len() {
            let h_del = ph.delete_at(i);
            let pos = u32::try_from(i).unwrap_or(u32::MAX);
            self.probe_edit_bucket(
                SpellingKey::exact(del_len, h_del),
                interner,
                query,
                visible,
                include_exact,
                &mut out,
            );
            self.probe_edit_bucket(
                SpellingKey::del_at(len, pos, h_del),
                interner,
                query,
                visible,
                include_exact,
                &mut out,
            );
        }

        for i in 0..ph.char_len().saturating_sub(1) {
            let swap_key = SpellingKey::exact(len, ph.swap_adjacent(i));
            self.probe_edit_bucket(swap_key, interner, query, visible, include_exact, &mut out);
        }

        let (folded_len, folded_hash) = hash_folded(query);
        if folded_len > 0 {
            let fold_key = SpellingKey::folded(folded_len, folded_hash);
            self.probe_folded_bucket(fold_key, interner, query, visible, include_exact, &mut out);
        }

        dedup_and_rank(interner, &mut out);
        out
    }

    fn probe_edit_bucket(
        &self,
        key: SpellingKey,
        interner: &StringInterner,
        query: &str,
        visible: Option<&SymSet>,
        include_exact: bool,
        out: &mut Vec<Suggestion>,
    ) {
        let Some(mut cursor) = self.bucket_head(key) else {
            return;
        };
        while cursor != NO_NEXT {
            let Some(&posting) = self.postings.get(cursor as usize) else {
                break;
            };
            cursor = posting.next;
            if visible.is_some_and(|set| !set.contains(posting.sym)) {
                continue;
            }
            let Some(cand) = interner.resolve(posting.sym) else {
                continue;
            };
            if let Some(dist) = osa_distance_le_one(query, cand) {
                if dist == 0 && !include_exact {
                    continue;
                }
                let kind = if dist == 0 {
                    MatchKind::Exact
                } else {
                    MatchKind::OneEdit
                };
                out.push(Suggestion {
                    sym: posting.sym,
                    distance: dist,
                    kind,
                });
            }
        }
    }

    fn probe_folded_bucket(
        &self,
        key: SpellingKey,
        interner: &StringInterner,
        query: &str,
        visible: Option<&SymSet>,
        include_exact: bool,
        out: &mut Vec<Suggestion>,
    ) {
        let Some(mut cursor) = self.bucket_head(key) else {
            return;
        };
        while cursor != NO_NEXT {
            let Some(&posting) = self.postings.get(cursor as usize) else {
                break;
            };
            cursor = posting.next;
            if visible.is_some_and(|set| !set.contains(posting.sym)) {
                continue;
            }
            let Some(cand) = interner.resolve(posting.sym) else {
                continue;
            };
            if !matches_folded(query, cand) {
                continue;
            }
            if query == cand {
                if include_exact {
                    out.push(Suggestion {
                        sym: posting.sym,
                        distance: 0,
                        kind: MatchKind::Exact,
                    });
                }
            } else {
                out.push(Suggestion {
                    sym: posting.sym,
                    distance: 1,
                    kind: MatchKind::CaseFolded,
                });
            }
        }
    }

    fn bucket_head(&self, key: SpellingKey) -> Option<u32> {
        let h = hash_key(key);
        self.buckets
            .find(h, |entry| entry.key == key)
            .map(|entry| entry.head)
    }

    fn push_posting(&mut self, key: SpellingKey, sym: SymId) {
        let Ok(new_idx) = u32::try_from(self.postings.len()) else {
            return;
        };
        if new_idx == NO_NEXT {
            return;
        }

        let h = hash_key(key);
        if let Some(entry) = self.buckets.find_mut(h, |e| e.key == key) {
            if self
                .postings
                .get(entry.head as usize)
                .is_some_and(|p| p.sym == sym)
            {
                return;
            }
            let prev_head = entry.head;
            entry.head = new_idx;
            self.postings.push(Posting {
                sym,
                next: prev_head,
            });
        } else {
            self.postings.push(Posting { sym, next: NO_NEXT });
            self.buckets
                .insert_unique(h, BucketHead { key, head: new_idx }, |e| hash_key(e.key));
        }
    }
}

fn hash_key(key: SpellingKey) -> u64 {
    FxBuildHasher.hash_one(key)
}

fn dedup_and_rank(interner: &StringInterner, out: &mut Vec<Suggestion>) {
    if out.len() <= 1 {
        return;
    }
    out.sort_unstable_by_key(|s| (s.sym, s.distance, s.kind));
    out.dedup_by_key(|s| s.sym);
    out.sort_unstable_by(|a, b| {
        a.distance
            .cmp(&b.distance)
            .then_with(|| {
                interner
                    .resolve_or_empty(a.sym)
                    .cmp(interner.resolve_or_empty(b.sym))
            })
            .then_with(|| a.sym.cmp(&b.sym))
    });
}
