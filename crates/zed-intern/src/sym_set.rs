//! Dense bitset keyed by [`SymId`].

use std::iter::FusedIterator;

use crate::interner::SymId;

/// Dense bitset of [`SymId`] handles backed by a flat `Vec<u64>`.
///
/// Iteration always proceeds in strictly ascending [`SymId`] order.
#[derive(Clone, Debug, Default)]
pub struct SymSet {
    words: Vec<u64>,
    len: usize,
}

impl SymSet {
    /// Creates an empty symbol set.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Creates an empty symbol set with capacity for symbols `0..max_symbols`.
    #[must_use]
    pub fn with_capacity(max_symbols: usize) -> Self {
        let words = max_symbols.div_ceil(64);
        Self {
            words: Vec::with_capacity(words),
            len: 0,
        }
    }

    /// Returns the number of symbols currently in the set.
    #[must_use]
    pub fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` when the set contains no symbols.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Removes every symbol while retaining allocated storage.
    pub fn clear(&mut self) {
        self.words.clear();
        self.len = 0;
    }

    /// Inserts `id` into the set. Returns `true` if `id` was newly added.
    ///
    /// Ignores the reserved `SymId(u32::MAX)` overflow sentinel (returning `false`
    /// without allocating) so overflow sentinels from [`crate::StringInterner::intern`]
    /// cannot trigger a 512 MiB bitset resize.
    pub fn insert(&mut self, id: SymId) -> bool {
        if id.0 == u32::MAX {
            return false;
        }
        let (word_idx, mask) = word_and_mask(id);
        if word_idx >= self.words.len() {
            self.words.resize(word_idx + 1, 0);
        }
        let word = &mut self.words[word_idx];
        let present = (*word & mask) != 0;
        if !present {
            *word |= mask;
            self.len += 1;
        }
        !present
    }

    /// Removes `id` from the set. Returns `true` if `id` was previously present.
    pub fn remove(&mut self, id: SymId) -> bool {
        let (word_idx, mask) = word_and_mask(id);
        let Some(word) = self.words.get_mut(word_idx) else {
            return false;
        };
        let present = (*word & mask) != 0;
        if present {
            *word &= !mask;
            self.len -= 1;
        }
        present
    }

    /// Returns `true` if `id` is in the set.
    #[must_use]
    pub fn contains(&self, id: SymId) -> bool {
        let (word_idx, mask) = word_and_mask(id);
        self.words
            .get(word_idx)
            .is_some_and(|&word| (word & mask) != 0)
    }

    /// Inserts every symbol from `other` into `self` (`self |= other`).
    pub fn union_with(&mut self, other: &Self) {
        if other.words.len() > self.words.len() {
            self.words.resize(other.words.len(), 0);
        }
        for (dst, &src) in self.words.iter_mut().zip(other.words.iter()) {
            let added = (src & !*dst).count_ones() as usize;
            *dst |= src;
            self.len += added;
        }
    }

    /// Retains only symbols also present in `other` (`self &= other`).
    pub fn intersect_with(&mut self, other: &Self) {
        let common = self.words.len().min(other.words.len());
        let mut count = 0usize;
        for i in 0..common {
            self.words[i] &= other.words[i];
            count += self.words[i].count_ones() as usize;
        }
        self.words.truncate(common);
        self.len = count;
    }

    /// Removes all symbols present in `other` from `self` (`self &= !other`).
    pub fn difference_with(&mut self, other: &Self) {
        for (dst, &src) in self.words.iter_mut().zip(other.words.iter()) {
            let removed = (*dst & src).count_ones() as usize;
            *dst &= !src;
            self.len -= removed;
        }
    }

    /// Returns `true` if every symbol in `self` is also contained in `other`.
    #[must_use]
    pub fn is_subset(&self, other: &Self) -> bool {
        if self.len > other.len {
            return false;
        }
        for (idx, &word) in self.words.iter().enumerate() {
            let other_word = other.words.get(idx).copied().unwrap_or(0);
            if (word & !other_word) != 0 {
                return false;
            }
        }
        true
    }

    /// Returns `true` if `self` and `other` share no symbols.
    #[must_use]
    pub fn is_disjoint(&self, other: &Self) -> bool {
        self.words
            .iter()
            .zip(other.words.iter())
            .all(|(&a, &b)| (a & b) == 0)
    }

    /// Returns `true` if `self` contains at least one symbol in `min_sym..=max_sym`.
    #[must_use]
    pub(crate) fn has_any_in_range(&self, min_sym: SymId, max_sym: SymId) -> bool {
        let lo = min_sym.index();
        let hi = max_sym.index();
        if self.is_empty() || lo > hi {
            return false;
        }
        let w_lo = lo >> 6;
        if w_lo >= self.words.len() {
            return false;
        }
        let w_hi = hi >> 6;
        let last_word = w_hi.min(self.words.len() - 1);
        let mask_lo = !0u64 << (lo & 63);
        let mask_hi = if w_hi == last_word {
            !0u64 >> (63 - (hi & 63))
        } else {
            !0u64
        };
        if w_lo == last_word {
            return (self.words[w_lo] & (mask_lo & mask_hi)) != 0;
        }
        if (self.words[w_lo] & mask_lo) != 0 {
            return true;
        }
        if self.words[w_lo + 1..last_word].iter().any(|&w| w != 0) {
            return true;
        }
        (self.words[last_word] & mask_hi) != 0
    }

    /// Iterates over all contained [`SymId`] values in ascending order.
    #[must_use]
    pub fn iter(&self) -> SymSetIter<'_> {
        let first_word = self.words.first().copied().unwrap_or(0);
        SymSetIter {
            words: &self.words,
            word_idx: 0,
            current: first_word,
            remaining: self.len,
        }
    }
}

impl PartialEq for SymSet {
    fn eq(&self, other: &Self) -> bool {
        if self.len != other.len {
            return false;
        }
        // Proof: all `self.len` set bits of the shorter bitset lie in `0..min_words`.
        // If `self.words[..min_words] == other.words[..min_words]`, both bitsets
        // account for all `self.len` set bits inside `0..min_words`, so any trailing
        // words in the longer vector are guaranteed all zero.
        let min_words = self.words.len().min(other.words.len());
        self.words[..min_words] == other.words[..min_words]
    }
}

impl Eq for SymSet {}

impl FromIterator<SymId> for SymSet {
    fn from_iter<T: IntoIterator<Item = SymId>>(iter: T) -> Self {
        let mut set = Self::new();
        set.extend(iter);
        set
    }
}

impl Extend<SymId> for SymSet {
    fn extend<T: IntoIterator<Item = SymId>>(&mut self, iter: T) {
        for id in iter {
            let _ = self.insert(id);
        }
    }
}

impl<'a> IntoIterator for &'a SymSet {
    type Item = SymId;
    type IntoIter = SymSetIter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// Ascending [`SymId`] iterator over a [`SymSet`].
#[derive(Clone, Debug)]
pub struct SymSetIter<'a> {
    words: &'a [u64],
    word_idx: usize,
    current: u64,
    remaining: usize,
}

impl Iterator for SymSetIter<'_> {
    type Item = SymId;

    fn next(&mut self) -> Option<Self::Item> {
        if self.remaining == 0 {
            return None;
        }
        while self.current == 0 {
            self.word_idx += 1;
            self.current = *self.words.get(self.word_idx)?;
        }
        let bit = self.current.trailing_zeros() as usize;
        self.current &= self.current - 1;
        self.remaining = self.remaining.saturating_sub(1);
        let idx = self.word_idx * 64 + bit;
        SymId::from_index(idx)
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}

impl ExactSizeIterator for SymSetIter<'_> {}
impl FusedIterator for SymSetIter<'_> {}

#[inline]
const fn word_and_mask(id: SymId) -> (usize, u64) {
    let idx = id.index();
    (idx >> 6, 1u64 << (idx & 63))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn insert_remove_contains_and_word_boundaries() {
        let mut set = SymSet::with_capacity(130);
        assert!(set.is_empty());
        assert!(!set.contains(SymId(0)));
        assert!(!set.remove(SymId(0)));

        let boundary_ids = [SymId(0), SymId(63), SymId(64), SymId(65), SymId(191)];
        for &id in &boundary_ids {
            assert!(set.insert(id));
            assert!(!set.insert(id));
            assert!(set.contains(id));
        }
        assert_eq!(set.len(), boundary_ids.len());

        let collected: Vec<SymId> = (&set).into_iter().collect();
        assert_eq!(collected, boundary_ids);

        assert!(set.remove(SymId(64)));
        assert!(!set.remove(SymId(64)));
        assert!(!set.contains(SymId(64)));
        assert_eq!(set.len(), 4);

        // Removing a high-index entry preserves semantic equality with an empty set.
        let mut ephemeral = SymSet::new();
        ephemeral.insert(SymId(256));
        ephemeral.remove(SymId(256));
        assert_eq!(ephemeral, SymSet::new());

        set.clear();
        assert!(set.is_empty());
        assert_eq!(set.iter().len(), 0);
        assert_eq!(set.iter().next(), None);
    }

    #[test]
    fn set_algebra_union_intersect_difference_subset_and_disjoint() {
        let a: SymSet = [SymId(1), SymId(64), SymId(130)].into_iter().collect();
        let b: SymSet = [SymId(64), SymId(65), SymId(200)].into_iter().collect();
        let c: SymSet = [SymId(1), SymId(130)].into_iter().collect();

        assert!(c.is_subset(&a));
        assert!(!a.is_subset(&c));
        assert!(!a.is_subset(&b));
        assert!(c.is_disjoint(&b));
        assert!(!a.is_disjoint(&b));
        assert_ne!(a, b);
        assert_ne!(a, [SymId(1), SymId(64), SymId(131)].into_iter().collect());

        let mut u = a.clone();
        u.union_with(&b);
        assert_eq!(
            u.iter().collect::<Vec<_>>(),
            vec![SymId(1), SymId(64), SymId(65), SymId(130), SymId(200)]
        );

        let mut inter = b.clone();
        inter.intersect_with(&a);
        assert_eq!(inter.iter().collect::<Vec<_>>(), vec![SymId(64)]);

        let mut diff = a;
        diff.difference_with(&b);
        assert_eq!(diff, c);
    }

    #[test]
    fn eq_short_circuits_long_empty_tails_and_range_queries_cover_all_boundaries() {
        let mut sparse = SymSet::new();
        sparse.insert(SymId(5));
        sparse.insert(SymId(50_000));
        sparse.remove(SymId(50_000));

        let mut compact = SymSet::new();
        compact.insert(SymId(5));
        assert_eq!(sparse, compact);
        assert_eq!(compact, sparse);
        assert_eq!(sparse.iter().collect::<Vec<_>>(), vec![SymId(5)]);

        let mut high = SymSet::new();
        high.insert(SymId(50_000));
        assert_ne!(compact, high);
        assert_ne!(high, compact);

        let empty = SymSet::new();
        assert!(!empty.has_any_in_range(SymId(0), SymId(10)));
        assert!(!compact.has_any_in_range(SymId(10), SymId(5)));
        assert!(!compact.has_any_in_range(SymId(64), SymId(127)));
        assert!(!compact.has_any_in_range(SymId(0), SymId(4)));
        assert!(compact.has_any_in_range(SymId(5), SymId(5)));
        assert!(compact.has_any_in_range(SymId(5), SymId(200)));

        let multi: SymSet = [SymId(10), SymId(130), SymId(250)].into_iter().collect();
        assert!(multi.has_any_in_range(SymId(0), SymId(70)));
        assert!(!multi.has_any_in_range(SymId(11), SymId(129)));
        assert!(multi.has_any_in_range(SymId(11), SymId(199)));
        assert!(multi.has_any_in_range(SymId(131), SymId(250)));
        assert!(!multi.has_any_in_range(SymId(131), SymId(249)));
    }

    #[test]
    fn insert_rejects_u32_max_sentinel_without_allocating() {
        let mut set = SymSet::new();
        assert!(!set.insert(SymId(u32::MAX)));
        assert!(set.is_empty());
        assert!(!set.contains(SymId(u32::MAX)));
        assert!(!set.remove(SymId(u32::MAX)));
        assert!(set.insert(SymId(2)));
        assert!(set.contains(SymId(2)));
    }
}
