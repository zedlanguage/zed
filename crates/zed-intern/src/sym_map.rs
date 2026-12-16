//! Dense side-table map indexed directly by [`SymId`].

use std::iter::FusedIterator;

use crate::interner::SymId;

/// Dense map from [`SymId`] to `V`, backed by a flat `Vec<Option<V>>`.
///
/// Lookups and updates are `O(1)` array indexing with zero hashing. Iteration
/// always yields entries in strictly ascending [`SymId`] order.
#[derive(Clone, Debug)]
pub struct SymMap<V> {
    slots: Vec<Option<V>>,
    len: usize,
}

impl<V> Default for SymMap<V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<V> SymMap<V> {
    /// Creates an empty dense symbol map.
    #[must_use]
    pub fn new() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
        }
    }

    /// Creates an empty dense map pre-allocated for `capacity` symbol indices.
    #[must_use]
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            slots: Vec::with_capacity(capacity),
            len: 0,
        }
    }

    /// Returns the number of populated entries.
    #[must_use]
    pub fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if no entries are stored.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Removes all entries while retaining allocated slot capacity.
    pub fn clear(&mut self) {
        self.slots.clear();
        self.len = 0;
    }

    /// Inserts `(id, value)` and returns any previous value at `id`.
    ///
    /// Ignores the reserved `SymId(u32::MAX)` overflow sentinel (returning `None`
    /// without allocating) so overflow sentinels from [`crate::StringInterner::intern`]
    /// cannot trigger multi-GiB slot growth.
    pub fn insert(&mut self, id: SymId, value: V) -> Option<V> {
        if id.0 == u32::MAX {
            return None;
        }
        let idx = id.index();
        if idx >= self.slots.len() {
            self.slots.resize_with(idx + 1, || None);
        }
        let slot = self.slots.get_mut(idx)?;
        let prev = slot.replace(value);
        if prev.is_none() {
            self.len += 1;
        }
        prev
    }

    /// Returns a shared reference to the value associated with `id`.
    #[must_use]
    pub fn get(&self, id: SymId) -> Option<&V> {
        self.slots.get(id.index()).and_then(Option::as_ref)
    }

    /// Returns a mutable reference to the value associated with `id`.
    #[must_use]
    pub fn get_mut(&mut self, id: SymId) -> Option<&mut V> {
        self.slots.get_mut(id.index()).and_then(Option::as_mut)
    }

    /// Returns `true` if `id` has an associated value.
    #[must_use]
    pub fn contains_key(&self, id: SymId) -> bool {
        self.get(id).is_some()
    }

    /// Removes and returns the value stored at `id`, if any.
    pub fn remove(&mut self, id: SymId) -> Option<V> {
        let prev = self.slots.get_mut(id.index()).and_then(Option::take);
        if prev.is_some() {
            self.len -= 1;
        }
        prev
    }

    /// Returns a mutable reference to `id`'s value, inserting `f()` if absent.
    ///
    /// Unwind-safe: `self.len` is incremented only after `f()` returns normally.
    ///
    /// # Panics
    ///
    /// Panics if `id` is the reserved `SymId(u32::MAX)` overflow sentinel (matching
    /// `DenseMap::get_or_insert_with` so overflow sentinels cannot trigger multi-GiB
    /// slot growth or 32-bit `idx + 1` wrap).
    pub fn get_or_insert_with(&mut self, id: SymId, f: impl FnOnce() -> V) -> &mut V {
        assert_ne!(
            id.0,
            u32::MAX,
            "SymMap::get_or_insert_with cannot insert reserved u32::MAX overflow sentinel"
        );
        let idx = id.index();
        if idx >= self.slots.len() {
            self.slots.resize_with(idx + 1, || None);
        }
        let len = &mut self.len;
        self.slots[idx].get_or_insert_with(|| {
            let value = f();
            *len += 1;
            value
        })
    }

    /// Iterates over `(SymId, &V)` entries in ascending [`SymId`] order.
    #[must_use]
    pub fn iter(&self) -> SymMapIter<'_, V> {
        SymMapIter {
            inner: self.slots.iter().enumerate(),
            remaining: self.len,
        }
    }

    /// Iterates over `(SymId, &mut V)` entries in ascending [`SymId`] order.
    #[must_use]
    pub fn iter_mut(&mut self) -> SymMapIterMut<'_, V> {
        SymMapIterMut {
            inner: self.slots.iter_mut().enumerate(),
            remaining: self.len,
        }
    }

    /// Iterates over populated [`SymId`] keys in ascending order.
    pub fn keys(&self) -> impl ExactSizeIterator<Item = SymId> + '_ {
        self.iter().map(|(id, _)| id)
    }

    /// Iterates over stored values in ascending [`SymId`] order.
    pub fn values(&self) -> impl ExactSizeIterator<Item = &V> + '_ {
        self.iter().map(|(_, value)| value)
    }
}

impl<V: PartialEq> PartialEq for SymMap<V> {
    fn eq(&self, other: &Self) -> bool {
        if self.len != other.len {
            return false;
        }
        // Proof: all `self.len` entries of the shorter slice lie in `0..min_len`.
        // If `self.slots[..min_len] == other.slots[..min_len]`, both slices hold
        // all `self.len` populated entries inside `0..min_len`, so any trailing
        // `min_len..max_len` slice in the longer vector is guaranteed 100% `None`.
        let min_len = self.slots.len().min(other.slots.len());
        self.slots[..min_len] == other.slots[..min_len]
    }
}

impl<V: Eq> Eq for SymMap<V> {}

impl<V> FromIterator<(SymId, V)> for SymMap<V> {
    fn from_iter<T: IntoIterator<Item = (SymId, V)>>(iter: T) -> Self {
        let mut map = Self::new();
        map.extend(iter);
        map
    }
}

impl<V> Extend<(SymId, V)> for SymMap<V> {
    fn extend<T: IntoIterator<Item = (SymId, V)>>(&mut self, iter: T) {
        for (id, value) in iter {
            let _ = self.insert(id, value);
        }
    }
}

impl<'a, V> IntoIterator for &'a SymMap<V> {
    type Item = (SymId, &'a V);
    type IntoIter = SymMapIter<'a, V>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

impl<'a, V> IntoIterator for &'a mut SymMap<V> {
    type Item = (SymId, &'a mut V);
    type IntoIter = SymMapIterMut<'a, V>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter_mut()
    }
}

impl<V> IntoIterator for SymMap<V> {
    type Item = (SymId, V);
    type IntoIter = SymMapIntoIter<V>;

    fn into_iter(self) -> Self::IntoIter {
        SymMapIntoIter {
            inner: self.slots.into_iter().enumerate(),
            remaining: self.len,
        }
    }
}

/// Shared ascending-order iterator over a [`SymMap`].
#[derive(Clone, Debug)]
pub struct SymMapIter<'a, V> {
    inner: std::iter::Enumerate<std::slice::Iter<'a, Option<V>>>,
    remaining: usize,
}

impl<'a, V> Iterator for SymMapIter<'a, V> {
    type Item = (SymId, &'a V);

    fn next(&mut self) -> Option<Self::Item> {
        for (idx, slot) in &mut self.inner {
            if let Some(value) = slot {
                self.remaining = self.remaining.saturating_sub(1);
                return Some((SymId::from_index(idx)?, value));
            }
        }
        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}

impl<V> ExactSizeIterator for SymMapIter<'_, V> {}
impl<V> FusedIterator for SymMapIter<'_, V> {}

/// Mutable ascending-order iterator over a [`SymMap`].
#[derive(Debug)]
pub struct SymMapIterMut<'a, V> {
    inner: std::iter::Enumerate<std::slice::IterMut<'a, Option<V>>>,
    remaining: usize,
}

impl<'a, V> Iterator for SymMapIterMut<'a, V> {
    type Item = (SymId, &'a mut V);

    fn next(&mut self) -> Option<Self::Item> {
        for (idx, slot) in &mut self.inner {
            if let Some(value) = slot {
                self.remaining = self.remaining.saturating_sub(1);
                return Some((SymId::from_index(idx)?, value));
            }
        }
        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}

impl<V> ExactSizeIterator for SymMapIterMut<'_, V> {}
impl<V> FusedIterator for SymMapIterMut<'_, V> {}

/// Owning ascending-order iterator over a [`SymMap`].
#[derive(Debug)]
pub struct SymMapIntoIter<V> {
    inner: std::iter::Enumerate<std::vec::IntoIter<Option<V>>>,
    remaining: usize,
}

impl<V> Iterator for SymMapIntoIter<V> {
    type Item = (SymId, V);

    fn next(&mut self) -> Option<Self::Item> {
        for (idx, slot) in &mut self.inner {
            if let Some(value) = slot {
                self.remaining = self.remaining.saturating_sub(1);
                return Some((SymId::from_index(idx)?, value));
            }
        }
        None
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        (self.remaining, Some(self.remaining))
    }
}

impl<V> ExactSizeIterator for SymMapIntoIter<V> {}
impl<V> FusedIterator for SymMapIntoIter<V> {}

#[cfg(test)]
mod tests {
    use super::*;

    #[derive(Debug, PartialEq, Eq)]
    struct NonClone(u32);

    #[test]
    fn supports_non_clone_values_insert_replace_remove_and_get_or_insert() {
        let mut map: SymMap<NonClone> = SymMap::with_capacity(8);
        assert!(map.is_empty());
        assert_eq!(map.get(SymId(3)), None);
        assert_eq!(map.remove(SymId(3)), None);

        assert_eq!(map.insert(SymId(5), NonClone(50)), None);
        assert_eq!(map.insert(SymId(1), NonClone(10)), None);
        assert_eq!(map.insert(SymId(5), NonClone(55)), Some(NonClone(50)));
        assert_eq!(map.len(), 2);
        assert!(map.contains_key(SymId(1)));
        assert!(!map.contains_key(SymId(2)));

        if let Some(v) = map.get_mut(SymId(1)) {
            v.0 += 1;
        }
        assert_eq!(map.get(SymId(1)), Some(&NonClone(11)));

        let entry = map.get_or_insert_with(SymId(3), || NonClone(30));
        assert_eq!(entry.0, 30);
        let existing = map.get_or_insert_with(SymId(3), || NonClone(999));
        assert_eq!(existing.0, 30);
        assert_eq!(map.len(), 3);

        assert_eq!(map.remove(SymId(5)), Some(NonClone(55)));
        assert_eq!(map.len(), 2);
        assert_eq!(map.remove(SymId(5)), None);
    }

    #[test]
    fn iterators_and_semantic_equality_are_deterministic() {
        let mut map: SymMap<u32> = [(SymId(4), 40), (SymId(1), 10), (SymId(7), 70)]
            .into_iter()
            .collect();

        assert_eq!(
            map.keys().collect::<Vec<_>>(),
            vec![SymId(1), SymId(4), SymId(7)]
        );
        assert_eq!(map.values().copied().collect::<Vec<_>>(), vec![10, 40, 70]);

        for (_, v) in &mut map {
            *v += 1;
        }
        let pairs: Vec<(SymId, u32)> = (&map).into_iter().map(|(k, &v)| (k, v)).collect();
        assert_eq!(pairs, vec![(SymId(1), 11), (SymId(4), 41), (SymId(7), 71)]);
        assert_eq!(map.iter().len(), 3);
        assert_eq!(map.iter_mut().len(), 3);

        // Trailing empty slots do not affect equality.
        let mut other = SymMap::default();
        other.insert(SymId(100), 9);
        other.remove(SymId(100));
        assert_eq!(other, SymMap::new());
        assert_ne!(map, other);
        let mut diff_val = map.clone();
        diff_val.insert(SymId(4), 999);
        assert_ne!(map, diff_val);

        let owned: Vec<(SymId, u32)> = map.into_iter().collect();
        assert_eq!(owned, vec![(SymId(1), 11), (SymId(4), 41), (SymId(7), 71)]);

        other.insert(SymId(0), 1);
        other.clear();
        assert!(other.is_empty());
    }

    #[test]
    fn get_or_insert_with_panic_preserves_len_and_slot() {
        let mut map: SymMap<u32> = SymMap::new();
        map.insert(SymId(1), 10);
        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let _ = map.get_or_insert_with(SymId(5), || -> u32 {
                std::panic::resume_unwind(Box::new("factory failure"));
            });
        }));
        assert!(res.is_err());
        assert_eq!(map.len(), 1);
        assert!(!map.contains_key(SymId(5)));
        assert_eq!(map.get(SymId(5)), None);
        assert_eq!(map.iter().len(), 1);
        assert_eq!(map.iter().collect::<Vec<_>>(), vec![(SymId(1), &10)]);

        assert_eq!(*map.get_or_insert_with(SymId(5), || 50), 50);
        assert_eq!(map.len(), 2);
    }

    #[test]
    fn eq_short_circuits_long_empty_tails() {
        let mut sparse = SymMap::new();
        sparse.insert(SymId(2), 20u32);
        sparse.insert(SymId(50_000), 99);
        sparse.remove(SymId(50_000));

        let mut compact = SymMap::new();
        compact.insert(SymId(2), 20u32);
        assert_eq!(sparse, compact);
        assert_eq!(compact, sparse);

        let mut high = SymMap::new();
        high.insert(SymId(50_000), 20u32);
        assert_ne!(compact, high);
        assert_ne!(high, compact);
    }

    #[test]
    fn insert_rejects_u32_max_sentinel_without_allocating() {
        let mut map: SymMap<u32> = SymMap::new();
        assert_eq!(map.insert(SymId(u32::MAX), 1), None);
        assert!(map.is_empty());
        assert_eq!(map.get(SymId(u32::MAX)), None);
        assert_eq!(map.insert(SymId(3), 9), None);
        assert_eq!(map.get(SymId(3)), Some(&9));
    }

    #[test]
    #[should_panic(expected = "reserved u32::MAX overflow sentinel")]
    fn get_or_insert_with_rejects_u32_max_sentinel() {
        let mut map: SymMap<u32> = SymMap::new();
        let _ = map.get_or_insert_with(SymId(u32::MAX), || 1);
    }
}
