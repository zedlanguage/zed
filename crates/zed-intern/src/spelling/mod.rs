//! `O(L)` prefix-hash deletion-neighborhood [`SpellingIndex`] and reversible
//! [`SpellingScope`] for deterministic typo suggestions.
//!
//! Each indexed symbol of scalar length `L` inserts up to `2L + 2` integer keys
//! derived in `O(L)` from rolling Mersenne-prime prefix hashes into a unified
//! flat-arena iterative AVL forest ([`buckets::OrderedBuckets`]):
//! - exact full-word hash,
//! - coalesced single-character deletion hashes (for insert/delete),
//! - positioned single-character deletion hashes (for substitution), and
//! - case-and-underscore folded hash (`myVar` <-> `my_var`, `__` <-> `____`).
//!
//! Because every bucket is maintained in strictly ascending `(text, sym)` order,
//! top-`m` queries early-stop each bucket walk once the next lexicographic key
//! cannot improve the retained set (`O(log k + m * L)` even under adversarial
//! shared-stem or case-variant collisions), verify each candidate at most once
//! per query, and execute `nearest` / `nearest_in_scope` with zero heap
//! allocations for identifiers up to 64 Unicode scalars.

mod buckets;
mod query;
mod rank;
mod scope;

#[cfg(test)]
mod tests;

pub use scope::SpellingScope;

use crate::interner::{StringInterner, SymId};
use crate::rolling::{PrefixHash, hash_folded};
use crate::spelling::buckets::{OrderedBuckets, SpellingKey};
use crate::spelling::query::QueryCtx;
use crate::sym_set::SymSet;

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

/// `O(L)` prefix-hash spelling index supporting deterministic typo suggestions.
#[derive(Clone, Debug, Default)]
pub struct SpellingIndex {
    buckets: OrderedBuckets,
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
            buckets: OrderedBuckets::with_capacity(est_postings),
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

    /// Builds a [`SpellingIndex`] containing only the symbols present in `visible`.
    ///
    /// Useful when issuing many typo queries against the same static scope.
    #[must_use]
    pub fn from_subset(interner: &StringInterner, visible: &SymSet) -> Self {
        let mut index = Self::with_capacity(visible.len(), visible.len().saturating_mul(8));
        for sym in visible.iter() {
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
        self.indexed.clear();
    }

    /// Atomically indexes `sym` using its text from `interner`.
    ///
    /// Returns `true` if newly added, or `false` without mutating the index if
    /// `sym` is unknown, already indexed, or would exceed the 32-bit posting
    /// arena capacity.
    pub fn insert(&mut self, interner: &StringInterner, sym: SymId) -> bool {
        let Some(text) = interner.resolve(sym) else {
            return false;
        };
        if self.indexed.contains(sym) {
            return false;
        }
        let ph = PrefixHash::new(text);
        let has_folded = !text.is_empty();
        if !self.buckets.has_capacity_for(ph.char_len(), has_folded) {
            return false;
        }
        let _ = self.indexed.insert(sym);
        self.apply_symbol_keys(interner, text, &ph, sym, true);
        true
    }

    /// Removes `sym` from this index, reclaiming its posting nodes for reuse.
    ///
    /// Returns `true` if `sym` was indexed and removed, or `false` otherwise.
    pub fn remove(&mut self, interner: &StringInterner, sym: SymId) -> bool {
        let Some(text) = interner.resolve(sym) else {
            return false;
        };
        if !self.indexed.remove(sym) {
            return false;
        }
        let ph = PrefixHash::new(text);
        self.apply_symbol_keys(interner, text, &ph, sym, false);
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
        let ctx = QueryCtx {
            interner,
            query,
            visible: None,
            include_exact: true,
        };
        self.collect_matches(&ctx, max_results).into_vec(interner)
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
        let ctx = QueryCtx {
            interner,
            query,
            visible: None,
            include_exact: false,
        };
        self.collect_matches(&ctx, max_results).into_vec(interner)
    }

    /// Returns the single highest-ranked suggestion for `query`, if any.
    #[must_use]
    pub fn nearest(&self, interner: &StringInterner, query: &str) -> Option<Suggestion> {
        if self.is_empty() {
            return None;
        }
        let ctx = QueryCtx {
            interner,
            query,
            visible: None,
            include_exact: true,
        };
        self.collect_matches(&ctx, 1).into_one(interner)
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
        let ctx = QueryCtx {
            interner,
            query,
            visible: Some(visible),
            include_exact: true,
        };
        self.collect_matches(&ctx, 1).into_one(interner)
    }

    fn apply_symbol_keys(
        &mut self,
        interner: &StringInterner,
        text: &str,
        ph: &PrefixHash,
        sym: SymId,
        is_insert: bool,
    ) {
        let len = u32::try_from(ph.char_len()).unwrap_or(u32::MAX);
        self.mutate_key(
            interner,
            SpellingKey::exact(len, ph.full_hash()),
            sym,
            is_insert,
        );

        let del_len = len.saturating_sub(1);
        for i in 0..ph.char_len() {
            let h_del = ph.delete_at(i);
            let pos = u32::try_from(i).unwrap_or(u32::MAX);
            if i == 0 || ph.char_val_at(i) != ph.char_val_at(i - 1) {
                self.mutate_key(interner, SpellingKey::del(del_len, h_del), sym, is_insert);
            }
            self.mutate_key(
                interner,
                SpellingKey::del_at(len, pos, h_del),
                sym,
                is_insert,
            );
        }

        if !text.is_empty() {
            let (folded_len, folded_hash) = hash_folded(text);
            self.mutate_key(
                interner,
                SpellingKey::folded(folded_len, folded_hash),
                sym,
                is_insert,
            );
        }
    }

    #[inline]
    fn mutate_key(
        &mut self,
        interner: &StringInterner,
        key: SpellingKey,
        sym: SymId,
        is_insert: bool,
    ) {
        if is_insert {
            self.buckets.insert(interner, key, sym);
        } else {
            self.buckets.remove(interner, key, sym);
        }
    }
}
