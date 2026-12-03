//! Zero-copy two-chain [`CandidateView`], [`CandidateIter`], and shared
//! [`CandidateSlice`] storage for overload and UFCS candidate sets.

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::sync::Arc;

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

/// Shared immutable candidate set backed by one or two `Arc<[DefId]>` chain
/// prefixes in `O(1)` time and `O(1)` memory per interned set.
#[derive(Clone)]
pub struct CandidateSlice {
    first: Arc<[DefId]>,
    first_len: u32,
    second: Option<Arc<[DefId]>>,
    second_len: u32,
}

impl CandidateSlice {
    #[must_use]
    pub(crate) fn from_shared(backing: Arc<[DefId]>, len: u32) -> Self {
        let clamped = u32::try_from((len as usize).min(backing.len())).unwrap_or(u32::MAX);
        Self {
            first: backing,
            first_len: clamped,
            second: None,
            second_len: 0,
        }
    }

    #[must_use]
    pub(crate) fn from_shared_pair(
        first: Arc<[DefId]>,
        first_len: u32,
        second: Arc<[DefId]>,
        second_len: u32,
    ) -> Self {
        let fl = u32::try_from((first_len as usize).min(first.len())).unwrap_or(u32::MAX);
        let sl = u32::try_from((second_len as usize).min(second.len())).unwrap_or(u32::MAX);
        Self {
            first,
            first_len: fl,
            second: Some(second),
            second_len: sl,
        }
    }

    /// Borrows a zero-copy [`CandidateView`] over this candidate set.
    #[must_use]
    pub fn view(&self) -> CandidateView<'_> {
        let first = &self.first[..(self.first_len as usize).min(self.first.len())];
        let second = match &self.second {
            Some(buf) => &buf[..(self.second_len as usize).min(buf.len())],
            None => &[],
        };
        CandidateView::new(first, second)
    }

    /// Borrows a contiguous slice when backed by a single chain.
    #[must_use]
    pub fn as_single_slice(&self) -> Option<&[DefId]> {
        self.view().as_single_slice()
    }

    /// Iterates over all unique candidates in canonical ascending [`DefId`] order.
    #[must_use]
    pub fn iter(&self) -> CandidateIter<'_> {
        self.view().iter()
    }

    /// Returns `true` when empty.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.view().is_empty()
    }

    /// Returns the exact count of unique candidates.
    #[must_use]
    pub fn len(&self) -> usize {
        self.view().len()
    }

    /// Returns the smallest candidate [`DefId`].
    #[must_use]
    pub fn first(&self) -> Option<&DefId> {
        self.view().first()
    }

    /// Returns `true` when `target` is contained in this set.
    #[must_use]
    pub fn contains(&self, target: &DefId) -> bool {
        self.view().contains(target)
    }

    /// Materializes all candidates into a sorted, deduplicated `Vec<DefId>`.
    #[must_use]
    pub fn to_vec(&self) -> Vec<DefId> {
        self.view().to_vec()
    }

    /// Invokes `f` with a contiguous `&[DefId]` view of this candidate set.
    pub fn with_slice<R>(&self, f: impl FnOnce(&[DefId]) -> R) -> R {
        self.view().with_slice(f)
    }
}

impl Default for CandidateSlice {
    fn default() -> Self {
        Self {
            first: Arc::from([] as [DefId; 0]),
            first_len: 0,
            second: None,
            second_len: 0,
        }
    }
}

impl fmt::Debug for CandidateSlice {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.view(), f)
    }
}

impl PartialEq for CandidateSlice {
    fn eq(&self, other: &Self) -> bool {
        self.view() == other.view()
    }
}

impl Eq for CandidateSlice {}

impl PartialEq<Vec<DefId>> for CandidateSlice {
    fn eq(&self, other: &Vec<DefId>) -> bool {
        self.view() == *other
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
    fn from(defs: Vec<DefId>) -> Self {
        let len = u32::try_from(defs.len()).unwrap_or(u32::MAX);
        Self {
            first: Arc::from(defs),
            first_len: len,
            second: None,
            second_len: 0,
        }
    }
}
