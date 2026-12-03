//! Zero-copy two-chain [`CandidateView`], [`CandidateIter`], and canonically
//! sorted owned [`CandidateSlice`] storage for overload and UFCS candidate sets.

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};

use crate::model::DefId;

/// Zero-copy sorted, deduplicated iterator merging up to two sorted [`DefId`] slices.
#[derive(Clone, Debug)]
pub struct CandidateIter<'a> {
    a: &'a [DefId],
    b: &'a [DefId],
    i: usize,
    j: usize,
}

impl<'a> Iterator for CandidateIter<'a> {
    type Item = &'a DefId;

    fn next(&mut self) -> Option<Self::Item> {
        match (self.a.get(self.i), self.b.get(self.j)) {
            (Some(x), Some(y)) => match x.cmp(y) {
                Ordering::Less => {
                    self.i += 1;
                    Some(x)
                }
                Ordering::Greater => {
                    self.j += 1;
                    Some(y)
                }
                Ordering::Equal => {
                    self.i += 1;
                    self.j += 1;
                    Some(x)
                }
            },
            (Some(x), None) => {
                self.i += 1;
                Some(x)
            }
            (None, Some(y)) => {
                self.j += 1;
                Some(y)
            }
            (None, None) => None,
        }
    }
}

/// Zero-copy borrowed view over up to two sorted candidate chains, exposing
/// canonical sorted, deduplicated [`DefId`] membership without materializing merges.
#[derive(Clone, Copy)]
pub struct CandidateView<'a> {
    first: &'a [DefId],
    second: &'a [DefId],
}

impl<'a> CandidateView<'a> {
    /// Empty candidate view.
    pub const EMPTY: Self = Self {
        first: &[],
        second: &[],
    };

    #[must_use]
    pub(crate) const fn new(first: &'a [DefId], second: &'a [DefId]) -> Self {
        Self { first, second }
    }

    /// Iterates over all unique candidate [`DefId`]s in ascending canonical order.
    #[must_use]
    pub const fn iter(self) -> CandidateIter<'a> {
        CandidateIter {
            a: self.first,
            b: self.second,
            i: 0,
            j: 0,
        }
    }

    /// Returns `true` when the view contains no candidates.
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.first.is_empty() && self.second.is_empty()
    }

    /// Returns the exact count of distinct candidates (`O(1)` for single or disjoint chains).
    #[must_use]
    pub fn len(self) -> usize {
        if self.second.is_empty() {
            return self.first.len();
        }
        if self.first.is_empty() {
            return self.second.len();
        }
        let disjoint = self
            .first
            .last()
            .zip(self.second.first())
            .is_some_and(|(a_hi, b_lo)| a_hi < b_lo)
            || self
                .second
                .last()
                .zip(self.first.first())
                .is_some_and(|(b_hi, a_lo)| b_hi < a_lo);
        if disjoint {
            self.first.len() + self.second.len()
        } else {
            self.iter().count()
        }
    }

    /// Returns the sole candidate [`DefId`] in `O(1)` iff cardinality is `1`.
    #[must_use]
    pub fn single(self) -> Option<DefId> {
        let mut it = self.iter();
        let first = *it.next()?;
        it.next().is_none().then_some(first)
    }

    /// Returns `self` (compatibility accessor matching [`CandidateSlice::view`]).
    #[must_use]
    pub const fn view(self) -> Self {
        self
    }

    /// Returns the smallest candidate [`DefId`] in `O(1)`.
    #[must_use]
    pub fn first(self) -> Option<&'a DefId> {
        match (self.first.first(), self.second.first()) {
            (Some(a), Some(b)) => Some(a.min(b)),
            (Some(a), None) | (None, Some(a)) => Some(a),
            (None, None) => None,
        }
    }

    /// Returns `true` when `target` is present (`O(log n)` binary search).
    #[must_use]
    pub fn contains(self, target: &DefId) -> bool {
        self.first.binary_search(target).is_ok() || self.second.binary_search(target).is_ok()
    }

    /// Borrows a single contiguous slice when backed by at most one non-empty chain.
    #[must_use]
    pub const fn as_single_slice(self) -> Option<&'a [DefId]> {
        if self.second.is_empty() {
            Some(self.first)
        } else if self.first.is_empty() {
            Some(self.second)
        } else {
            None
        }
    }

    /// Materializes the canonical sorted, deduplicated candidate vector.
    #[must_use]
    pub fn to_vec(self) -> Vec<DefId> {
        self.iter().copied().collect()
    }

    /// Invokes `f` with a contiguous `&[DefId]` slice, borrowing directly when
    /// backed by a single chain and materializing once for two-chain views.
    pub fn with_slice<R>(self, f: impl FnOnce(&[DefId]) -> R) -> R {
        match self.as_single_slice() {
            Some(s) => f(s),
            None => {
                let owned = self.to_vec();
                f(&owned)
            }
        }
    }
}

impl<'a> IntoIterator for CandidateView<'a> {
    type Item = &'a DefId;
    type IntoIter = CandidateIter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'a> IntoIterator for &CandidateView<'a> {
    type Item = &'a DefId;
    type IntoIter = CandidateIter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl fmt::Debug for CandidateView<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

impl PartialEq for CandidateView<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.iter().eq(other.iter())
    }
}

impl Eq for CandidateView<'_> {}

impl PartialEq<&[DefId]> for CandidateView<'_> {
    fn eq(&self, other: &&[DefId]) -> bool {
        self.iter().copied().eq(other.iter().copied())
    }
}

impl PartialEq<Vec<DefId>> for CandidateView<'_> {
    fn eq(&self, other: &Vec<DefId>) -> bool {
        self.iter().copied().eq(other.iter().copied())
    }
}

impl Hash for CandidateView<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        let mut count = 0usize;
        for &d in self.iter() {
            d.hash(state);
            count += 1;
        }
        count.hash(state);
    }
}

/// Owned canonically sorted, deduplicated candidate set (`O(log n)` lookup,
/// zero reference counting).
#[derive(Clone, Default)]
pub struct CandidateSlice {
    defs: Vec<DefId>,
}

impl CandidateSlice {
    /// Consumes this set and returns its canonically sorted, deduplicated vector.
    #[must_use]
    pub(crate) fn into_vec(self) -> Vec<DefId> {
        self.defs
    }

    /// Borrows a zero-copy [`CandidateView`] over this candidate set.
    #[must_use]
    pub fn view(&self) -> CandidateView<'_> {
        CandidateView::new(&self.defs, &[])
    }

    /// Borrows a contiguous slice of all unique candidates.
    #[must_use]
    pub fn as_single_slice(&self) -> Option<&[DefId]> {
        Some(&self.defs)
    }

    /// Iterates over all unique candidates in canonical ascending [`DefId`] order.
    #[must_use]
    pub fn iter(&self) -> CandidateIter<'_> {
        self.view().iter()
    }

    /// Returns `true` when empty.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.defs.is_empty()
    }

    /// Returns the exact count of unique candidates.
    #[must_use]
    pub fn len(&self) -> usize {
        self.defs.len()
    }

    /// Returns the smallest candidate [`DefId`].
    #[must_use]
    pub fn first(&self) -> Option<&DefId> {
        self.defs.first()
    }

    /// Returns `true` when `target` is contained in this set (`O(log n)`).
    #[must_use]
    pub fn contains(&self, target: &DefId) -> bool {
        self.defs.binary_search(target).is_ok()
    }

    /// Materializes all candidates into a sorted, deduplicated `Vec<DefId>`.
    #[must_use]
    pub fn to_vec(&self) -> Vec<DefId> {
        self.defs.clone()
    }

    /// Invokes `f` with a contiguous `&[DefId]` view of this candidate set.
    pub fn with_slice<R>(&self, f: impl FnOnce(&[DefId]) -> R) -> R {
        f(&self.defs)
    }
}

impl fmt::Debug for CandidateSlice {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.view(), f)
    }
}

impl PartialEq for CandidateSlice {
    fn eq(&self, other: &Self) -> bool {
        self.defs == other.defs
    }
}

impl Eq for CandidateSlice {}

impl PartialEq<Vec<DefId>> for CandidateSlice {
    fn eq(&self, other: &Vec<DefId>) -> bool {
        self.defs == *other
    }
}

impl Hash for CandidateSlice {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.view().hash(state);
    }
}

impl<'a> IntoIterator for &'a CandidateSlice {
    type Item = &'a DefId;
    type IntoIter = CandidateIter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl From<Vec<DefId>> for CandidateSlice {
    fn from(mut defs: Vec<DefId>) -> Self {
        defs.sort_unstable();
        defs.dedup();
        Self { defs }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn candidate_view_and_slice_cover_empty_overlapping_and_single_chain_edges() {
        let empty = CandidateView::EMPTY;
        assert!(empty.is_empty());
        assert_eq!(empty.len(), 0);
        assert_eq!(empty.first(), None);
        assert_eq!(empty.single(), None);
        assert_eq!(empty.view(), empty);
        assert_eq!(empty.as_single_slice(), Some(&[][..]));

        let second_only = CandidateView::new(&[], &[DefId(4), DefId(8)]);
        assert!(!second_only.is_empty());
        assert_eq!(second_only.len(), 2);
        assert_eq!(second_only.first(), Some(&DefId(4)));
        assert_eq!(
            second_only.as_single_slice(),
            Some(&[DefId(4), DefId(8)][..])
        );
        assert_eq!(second_only.with_slice(|s| s.len()), 2);

        let overlap = CandidateView::new(&[DefId(1), DefId(3), DefId(5)], &[DefId(2), DefId(3)]);
        assert_eq!(overlap.len(), 4);
        assert_eq!(overlap.first(), Some(&DefId(1)));
        assert_eq!(
            overlap.to_vec(),
            vec![DefId(1), DefId(2), DefId(3), DefId(5)]
        );
        assert_eq!(overlap.with_slice(|s| s.to_vec()), overlap.to_vec());

        let rev_disjoint = CandidateView::new(&[DefId(7)], &[DefId(1), DefId(2)]);
        assert_eq!(rev_disjoint.len(), 3);
        assert_eq!(rev_disjoint.first(), Some(&DefId(1)));

        let empty_slice = CandidateSlice::default();
        assert!(empty_slice.is_empty());
        assert_eq!(empty_slice, CandidateSlice::default());
        assert_eq!(empty_slice, Vec::<DefId>::new());
        assert_eq!(empty_slice.with_slice(<[DefId]>::len), 0);
        let filled = CandidateSlice::from(vec![DefId(9), DefId(3), DefId(9)]);
        assert_eq!(filled, vec![DefId(3), DefId(9)]);
        assert_eq!(filled.with_slice(|s| s.to_vec()), vec![DefId(3), DefId(9)]);
        assert_eq!(filled.into_vec(), vec![DefId(3), DefId(9)]);
    }
}
