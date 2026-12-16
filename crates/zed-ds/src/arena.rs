//! Flat owning [`Arena`] and non-`Clone`-friendly [`DenseMap`] keyed by [`Id`].

use std::fmt;
use std::marker::PhantomData;

use crate::{DsError, Id};

/// Contiguous owning arena storing `T` values addressed by typed [`Id`] handles.
///
/// Complexity: amortized `O(1)` push, `O(1)` lookup (`get`/`get_mut`), `O(n)`
/// deterministic ascending-ID iteration, and `O(1)` flat-vector deallocation.
pub struct Arena<I: Id, T> {
    items: Vec<T>,
    _marker: PhantomData<fn() -> I>,
}

impl<I: Id, T> Default for Arena<I, T> {
    fn default() -> Self {
        Self::new()
    }
}

impl<I: Id, T: Clone> Clone for Arena<I, T> {
    fn clone(&self) -> Self {
        Self {
            items: self.items.clone(),
            _marker: PhantomData,
        }
    }
}

impl<I: Id, T: fmt::Debug> fmt::Debug for Arena<I, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter_enumerated()).finish()
    }
}

impl<I: Id, T: PartialEq> PartialEq for Arena<I, T> {
    fn eq(&self, other: &Self) -> bool {
        self.items == other.items
    }
}

impl<I: Id, T: Eq> Eq for Arena<I, T> {}

impl<I: Id, T> Arena<I, T> {
    /// Creates an empty arena.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            items: Vec::new(),
            _marker: PhantomData,
        }
    }

    /// Creates an empty arena with pre-allocated capacity for `cap` items.
    #[must_use]
    pub fn with_capacity(cap: usize) -> Self {
        Self {
            items: Vec::with_capacity(cap),
            _marker: PhantomData,
        }
    }

    /// Returns the number of stored items.
    #[must_use]
    pub fn len(&self) -> usize {
        self.items.len()
    }

    /// Returns `true` when the arena holds no items.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.items.is_empty()
    }

    /// Allocates `value` in the arena, returning its typed [`Id`] or
    /// [`DsError::CapacityOverflow`] if `u32::MAX - 1` handles are exhausted
    /// (reserving `u32::MAX` as sentinel for [`Self::push`]).
    pub fn try_push(&mut self, value: T) -> Result<I, DsError> {
        let raw = checked_arena_next_id(self.items.len())?;
        self.items.push(value);
        Ok(I::from_u32(raw))
    }

    /// Allocates `value` in the arena and returns its typed [`Id`].
    ///
    /// Wrapper over [`Self::try_push`] that returns the sentinel ID `u32::MAX`
    /// without growing past `u32::MAX` capacity if overflow occurs. Prefer
    /// [`Self::try_push`] when handling untrusted sizes.
    pub fn push(&mut self, value: T) -> I {
        match self.try_push(value) {
            Ok(id) => id,
            Err(_) => I::from_u32(u32::MAX),
        }
    }

    /// Returns a shared reference to the item at `id`, or `None` if out of bounds.
    #[must_use]
    pub fn get(&self, id: I) -> Option<&T> {
        self.items.get(id.index())
    }

    /// Returns a mutable reference to the item at `id`, or `None` if out of bounds.
    #[must_use]
    pub fn get_mut(&mut self, id: I) -> Option<&mut T> {
        self.items.get_mut(id.index())
    }

    /// Returns the underlying contiguous slice of items in allocation order.
    #[must_use]
    pub fn as_slice(&self) -> &[T] {
        &self.items
    }

    /// Iterates over `(id, &item)` pairs in deterministic ascending [`Id`] order.
    pub fn iter_enumerated(&self) -> impl DoubleEndedIterator<Item = (I, &T)> + ExactSizeIterator {
        self.items
            .iter()
            .enumerate()
            .map(|(idx, item)| (I::from_u32(u32::try_from(idx).unwrap_or(u32::MAX)), item))
    }

    /// Iterates over `(id, &mut item)` pairs in deterministic ascending [`Id`] order.
    pub fn iter_enumerated_mut(
        &mut self,
    ) -> impl DoubleEndedIterator<Item = (I, &mut T)> + ExactSizeIterator {
        self.items
            .iter_mut()
            .enumerate()
            .map(|(idx, item)| (I::from_u32(u32::try_from(idx).unwrap_or(u32::MAX)), item))
    }

    /// Iterates over shared references to all stored items.
    pub fn values(&self) -> std::slice::Iter<'_, T> {
        self.items.iter()
    }
}

/// Dense side-table mapping [`Id`] handles to optional values `V`.
///
/// Backed by a flat `Vec<Option<V>>`, supporting non-`Clone` value types `V`,
/// `O(1)` lookup/insert/remove, and deterministic ascending-ID iteration.
pub struct DenseMap<I: Id, V> {
    slots: Vec<Option<V>>,
    len: usize,
    _marker: PhantomData<fn() -> I>,
}

impl<I: Id, V> Default for DenseMap<I, V> {
    fn default() -> Self {
        Self::new()
    }
}

impl<I: Id, V: Clone> Clone for DenseMap<I, V> {
    fn clone(&self) -> Self {
        Self {
            slots: self.slots.clone(),
            len: self.len,
            _marker: PhantomData,
        }
    }
}

impl<I: Id, V: fmt::Debug> fmt::Debug for DenseMap<I, V> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

impl<I: Id, V: PartialEq> PartialEq for DenseMap<I, V> {
    fn eq(&self, other: &Self) -> bool {
        if self.len != other.len {
            return false;
        }
        self.iter().eq(other.iter())
    }
}

impl<I: Id, V: Eq> Eq for DenseMap<I, V> {}

impl<I: Id, V> DenseMap<I, V> {
    /// Creates an empty dense map.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            slots: Vec::new(),
            len: 0,
            _marker: PhantomData,
        }
    }

    /// Creates an empty dense map with pre-allocated slot capacity for `cap` IDs.
    #[must_use]
    pub fn with_capacity(cap: usize) -> Self {
        Self {
            slots: Vec::with_capacity(cap),
            len: 0,
            _marker: PhantomData,
        }
    }

    /// Returns the number of occupied entries.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` when no entries are present.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Removes all entries without releasing slot capacity.
    pub fn clear(&mut self) {
        self.slots.clear();
        self.len = 0;
    }

    /// Inserts `value` at `id`, returning the previously stored value if any.
    ///
    /// Ignores the reserved `u32::MAX` overflow sentinel (returning `None`
    /// without allocating) so sentinel IDs from [`Arena::push`] cannot trigger
    /// multi-GiB backing-table growth.
    pub fn insert(&mut self, id: I, value: V) -> Option<V> {
        if id.to_u32() == u32::MAX {
            return None;
        }
        let idx = id.index();
        if idx >= self.slots.len() {
            self.slots.resize_with(idx + 1, || None);
        }
        let prev = self.slots[idx].replace(value);
        if prev.is_none() {
            self.len += 1;
        }
        prev
    }

    /// Returns a shared reference to the value at `id`, if present.
    #[must_use]
    pub fn get(&self, id: I) -> Option<&V> {
        self.slots.get(id.index()).and_then(Option::as_ref)
    }

    /// Returns a mutable reference to the value at `id`, if present.
    #[must_use]
    pub fn get_mut(&mut self, id: I) -> Option<&mut V> {
        self.slots.get_mut(id.index()).and_then(Option::as_mut)
    }

    /// Returns `true` when `id` has an entry.
    #[must_use]
    pub fn contains_key(&self, id: I) -> bool {
        self.get(id).is_some()
    }

    /// Removes and returns the value at `id`, if present.
    pub fn remove(&mut self, id: I) -> Option<V> {
        let slot = self.slots.get_mut(id.index())?;
        let removed = slot.take();
        if removed.is_some() {
            self.len -= 1;
        }
        removed
    }

    /// Fallible version of [`DenseMap::get_or_insert_with`] that rejects the reserved
    /// `u32::MAX` overflow sentinel without allocating or invoking `f`.
    pub fn try_get_or_insert_with(
        &mut self,
        id: I,
        f: impl FnOnce() -> V,
    ) -> Result<&mut V, DsError> {
        if id.to_u32() == u32::MAX {
            return Err(DsError::CapacityOverflow { what: "dense_map" });
        }
        Ok(self.get_or_insert_valid(id, f))
    }

    /// Returns a mutable reference to the value at `id`, inserting `f()` if absent.
    ///
    /// Unwind-safe: `self.len` is incremented only after `f()` returns normally.
    /// Panics immediately without allocating if `id.to_u32() == u32::MAX`.
    pub fn get_or_insert_with(&mut self, id: I, f: impl FnOnce() -> V) -> &mut V {
        assert_ne!(
            id.to_u32(),
            u32::MAX,
            "DenseMap::get_or_insert_with cannot insert reserved u32::MAX overflow sentinel"
        );
        self.get_or_insert_valid(id, f)
    }

    fn get_or_insert_valid(&mut self, id: I, f: impl FnOnce() -> V) -> &mut V {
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

    /// Iterates over `(id, &value)` pairs in deterministic ascending [`Id`] order.
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = (I, &V)> {
        self.slots.iter().enumerate().filter_map(|(idx, slot)| {
            slot.as_ref()
                .map(|v| (I::from_u32(u32::try_from(idx).unwrap_or(u32::MAX)), v))
        })
    }

    /// Iterates over `(id, &mut value)` pairs in deterministic ascending [`Id`] order.
    pub fn iter_mut(&mut self) -> impl DoubleEndedIterator<Item = (I, &mut V)> {
        self.slots.iter_mut().enumerate().filter_map(|(idx, slot)| {
            slot.as_mut()
                .map(|v| (I::from_u32(u32::try_from(idx).unwrap_or(u32::MAX)), v))
        })
    }

    /// Iterates over present keys in deterministic ascending [`Id`] order.
    pub fn keys(&self) -> impl DoubleEndedIterator<Item = I> + '_ {
        self.iter().map(|(k, _)| k)
    }

    /// Iterates over present values in deterministic ascending [`Id`] order.
    pub fn values(&self) -> impl DoubleEndedIterator<Item = &V> {
        self.iter().map(|(_, v)| v)
    }
}

fn checked_arena_next_id(len: usize) -> Result<u32, DsError> {
    let raw = u32::try_from(len).map_err(|_| DsError::CapacityOverflow { what: "arena" })?;
    if raw == u32::MAX {
        return Err(DsError::CapacityOverflow { what: "arena" });
    }
    Ok(raw)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn arena_try_push_reserves_u32_max_sentinel() {
        assert_eq!(checked_arena_next_id(0), Ok(0));
        assert_eq!(
            checked_arena_next_id((u32::MAX - 1) as usize),
            Ok(u32::MAX - 1)
        );
        assert_eq!(
            checked_arena_next_id(u32::MAX as usize),
            Err(DsError::CapacityOverflow { what: "arena" })
        );
    }

    #[test]
    fn dense_map_insert_rejects_u32_max_sentinel_without_allocating() {
        let mut map: DenseMap<u32, i32> = DenseMap::new();
        assert_eq!(map.insert(u32::MAX, 42), None);
        assert!(map.is_empty());
        assert_eq!(map.len(), 0);
        assert_eq!(map.get(u32::MAX), None);
        assert_eq!(map.insert(0, 7), None);
        assert_eq!(map.get(0), Some(&7));
        let mut called = false;
        assert_eq!(
            map.try_get_or_insert_with(u32::MAX, || {
                called = true;
                9
            }),
            Err(DsError::CapacityOverflow { what: "dense_map" })
        );
        assert!(!called);
        assert_eq!(map.try_get_or_insert_with(1, || 99), Ok(&mut 99));
        assert_eq!(map.len(), 2);
    }

    #[test]
    #[should_panic(expected = "reserved u32::MAX")]
    fn dense_map_get_or_insert_with_rejects_u32_max_sentinel() {
        let mut map: DenseMap<u32, i32> = DenseMap::new();
        let _ = map.get_or_insert_with(u32::MAX, || 1);
    }
}
