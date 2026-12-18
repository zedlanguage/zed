//! Exact canonical sorted finite-set domain [`FiniteSet`].
//!
//! Elements are stored in a deduplicated, strictly ascending `Vec<T>`, so all
//! binary set operations (`union`, `intersect`, `diff`, `is_subset_of`) run in
//! deterministic `O(|A| + |B|)` time with zero hash-order dependence.

use std::cmp::Ordering;

/// Canonical strictly-sorted finite set of exact values.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FiniteSet<T> {
    elems: Vec<T>,
}

impl<T> Default for FiniteSet<T> {
    fn default() -> Self {
        Self::empty()
    }
}

impl<T> FiniteSet<T> {
    /// Returns the empty set `∅`.
    #[must_use]
    pub const fn empty() -> Self {
        Self { elems: Vec::new() }
    }

    /// Returns a singleton set `{value}`.
    #[must_use]
    pub fn singleton(value: T) -> Self {
        Self { elems: vec![value] }
    }

    /// Returns the number of elements in the set.
    #[must_use]
    pub fn len(&self) -> usize {
        self.elems.len()
    }

    /// Returns `true` when the set contains no elements.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.elems.is_empty()
    }

    /// Borrows the canonical sorted slice of elements.
    #[must_use]
    pub fn as_slice(&self) -> &[T] {
        &self.elems
    }

    /// Returns the smallest element, or `None` if empty.
    #[must_use]
    pub fn min(&self) -> Option<&T> {
        self.elems.first()
    }

    /// Returns the largest element, or `None` if empty.
    #[must_use]
    pub fn max(&self) -> Option<&T> {
        self.elems.last()
    }

    /// Iterates over elements in strictly ascending order.
    pub fn iter(&self) -> std::slice::Iter<'_, T> {
        self.elems.iter()
    }

    /// Consumes the set and returns its canonical sorted vector.
    #[must_use]
    pub fn into_vec(self) -> Vec<T> {
        self.elems
    }
}

impl<T: Ord> FiniteSet<T> {
    /// Constructs a canonical finite set by sorting and deduplicating `elems` in `O(n log n)`.
    #[must_use]
    pub fn from_vec(mut elems: Vec<T>) -> Self {
        elems.sort();
        elems.dedup();
        Self { elems }
    }

    /// Constructs a canonical finite set from any iterator in `O(n log n)`.
    #[must_use]
    pub fn from_elements(iter: impl IntoIterator<Item = T>) -> Self {
        Self::from_vec(iter.into_iter().collect())
    }

    /// Constructs a canonical finite set from a strictly ascending unique `Vec` in `O(1)`.
    #[must_use]
    pub(crate) fn from_sorted_unique_vec(elems: Vec<T>) -> Self {
        debug_assert!(elems.windows(2).all(|w| w[0] < w[1]));
        Self { elems }
    }

    /// Returns `true` when `value` is a member of `self` (`O(log n)`).
    #[must_use]
    pub fn contains(&self, value: &T) -> bool {
        self.elems.binary_search(value).is_ok()
    }

    /// Returns `true` when `self ⊆ other` (`O(|self| + |other|)`).
    #[must_use]
    pub fn is_subset_of(&self, other: &Self) -> bool {
        if self.elems.is_empty() || std::ptr::eq(self, other) {
            return true;
        }
        if self.elems.len() > other.elems.len() {
            return false;
        }
        if self.elems[0] < other.elems[0]
            || self.elems[self.elems.len() - 1] > other.elems[other.elems.len() - 1]
        {
            return false;
        }
        let mut i = 0usize;
        let mut j = 0usize;
        while i < self.elems.len() && j < other.elems.len() {
            match self.elems[i].cmp(&other.elems[j]) {
                Ordering::Less => return false,
                Ordering::Equal => {
                    i += 1;
                    j += 1;
                }
                Ordering::Greater => j += 1,
            }
        }
        i == self.elems.len()
    }

    /// Retains only elements satisfying `pred`, preserving sorted uniqueness in `O(n)`.
    #[must_use]
    pub fn filter(&self, mut pred: impl FnMut(&T) -> bool) -> Self
    where
        T: Clone,
    {
        let elems = self.elems.iter().filter(|x| pred(x)).cloned().collect();
        Self { elems }
    }

    /// Returns a new set without `value` (`O(n)`).
    #[must_use]
    pub fn without(&self, value: &T) -> Self
    where
        T: Clone,
    {
        let Ok(pos) = self.elems.binary_search(value) else {
            return self.clone();
        };
        let mut out = Vec::with_capacity(self.elems.len().saturating_sub(1));
        out.extend_from_slice(&self.elems[..pos]);
        out.extend_from_slice(&self.elems[pos + 1..]);
        Self { elems: out }
    }

    /// Exact set union `self ∪ other` in `O(|self| + |other|)`.
    #[must_use]
    pub fn union(&self, other: &Self) -> Self
    where
        T: Clone,
    {
        if self.elems.is_empty() {
            return other.clone();
        }
        if other.elems.is_empty() || std::ptr::eq(self, other) {
            return self.clone();
        }
        if self.elems[self.elems.len() - 1] < other.elems[0] {
            let mut out = Vec::with_capacity(self.elems.len() + other.elems.len());
            out.extend_from_slice(&self.elems);
            out.extend_from_slice(&other.elems);
            return Self { elems: out };
        }
        if other.elems[other.elems.len() - 1] < self.elems[0] {
            let mut out = Vec::with_capacity(self.elems.len() + other.elems.len());
            out.extend_from_slice(&other.elems);
            out.extend_from_slice(&self.elems);
            return Self { elems: out };
        }
        let mut out = Vec::with_capacity(self.len() + other.len());
        let mut i = 0usize;
        let mut j = 0usize;
        while i < self.elems.len() && j < other.elems.len() {
            match self.elems[i].cmp(&other.elems[j]) {
                Ordering::Less => {
                    out.push(self.elems[i].clone());
                    i += 1;
                }
                Ordering::Greater => {
                    out.push(other.elems[j].clone());
                    j += 1;
                }
                Ordering::Equal => {
                    out.push(self.elems[i].clone());
                    i += 1;
                    j += 1;
                }
            }
        }
        out.extend_from_slice(&self.elems[i..]);
        out.extend_from_slice(&other.elems[j..]);
        Self { elems: out }
    }

    /// Exact set intersection `self ∩ other` in `O(|self| + |other|)`.
    #[must_use]
    pub fn intersect(&self, other: &Self) -> Self
    where
        T: Clone,
    {
        if self.elems.is_empty() || other.elems.is_empty() {
            return Self::empty();
        }
        if std::ptr::eq(self, other) {
            return self.clone();
        }
        if self.elems[self.elems.len() - 1] < other.elems[0]
            || other.elems[other.elems.len() - 1] < self.elems[0]
        {
            return Self::empty();
        }
        let mut out = Vec::with_capacity(self.len().min(other.len()));
        let mut i = 0usize;
        let mut j = 0usize;
        while i < self.elems.len() && j < other.elems.len() {
            match self.elems[i].cmp(&other.elems[j]) {
                Ordering::Less => i += 1,
                Ordering::Greater => j += 1,
                Ordering::Equal => {
                    out.push(self.elems[i].clone());
                    i += 1;
                    j += 1;
                }
            }
        }
        Self { elems: out }
    }

    /// Exact set difference `self \ other` in `O(|self| + |other|)`.
    #[must_use]
    pub fn diff(&self, other: &Self) -> Self
    where
        T: Clone,
    {
        if self.elems.is_empty() || std::ptr::eq(self, other) {
            return Self::empty();
        }
        if other.elems.is_empty()
            || self.elems[self.elems.len() - 1] < other.elems[0]
            || other.elems[other.elems.len() - 1] < self.elems[0]
        {
            return self.clone();
        }
        let mut out = Vec::with_capacity(self.len());
        let mut i = 0usize;
        let mut j = 0usize;
        while i < self.elems.len() && j < other.elems.len() {
            match self.elems[i].cmp(&other.elems[j]) {
                Ordering::Less => {
                    out.push(self.elems[i].clone());
                    i += 1;
                }
                Ordering::Greater => j += 1,
                Ordering::Equal => {
                    i += 1;
                    j += 1;
                }
            }
        }
        out.extend_from_slice(&self.elems[i..]);
        Self { elems: out }
    }
}
