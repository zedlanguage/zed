//! Contiguous arena string interner with `Copy` `SymId(u32)` handles.

use std::hash::BuildHasher;
use std::iter::FusedIterator;

use hashbrown::HashTable;
use hashbrown::hash_table::Entry;
use rustc_hash::FxBuildHasher;

use crate::error::InternError;

/// Compact `Copy` identifier for an interned symbol.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SymId(pub u32);

impl SymId {
    /// Returns the zero-based arena index for dense `Vec` side-tables.
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }

    /// Returns the underlying `u32` handle value.
    #[must_use]
    pub const fn raw(self) -> u32 {
        self.0
    }

    /// Constructs a [`SymId`] from a zero-based index if it fits in `u32`.
    #[must_use]
    pub fn from_index(index: usize) -> Option<Self> {
        u32::try_from(index).ok().map(Self)
    }
}

/// Owning symbol interner backed by a single contiguous UTF-8 arena.
///
/// Symbols are stored end-to-end in `buf` with byte offsets in `starts`, and
/// deduplicated through a `hashbrown::HashTable<SymId>` using deterministic
/// `FxBuildHasher`. Iteration always follows deterministic insertion order
/// (`SymId(0)`, `SymId(1)`, ...), never hash-table bucket order.
///
/// Complexity: amortized `O(len)` to intern or look up a symbol, `O(1)` to
/// resolve a [`SymId`] back to `&str`.
#[derive(Clone, Debug)]
pub struct StringInterner {
    buf: String,
    /// Byte start offsets in `buf`; invariant: `starts.len() == count + 1`,
    /// `starts[0] == 0`, and `*starts.last() == buf.len()`.
    starts: Vec<u32>,
    table: HashTable<SymId>,
}

/// Backwards-compatible alias for [`StringInterner`].
pub type Interner = StringInterner;

impl Default for StringInterner {
    fn default() -> Self {
        Self::new()
    }
}

impl StringInterner {
    /// Creates an empty symbol interner.
    #[must_use]
    pub fn new() -> Self {
        Self {
            buf: String::new(),
            starts: vec![0],
            table: HashTable::new(),
        }
    }

    /// Creates an empty interner pre-allocated for `symbols` entries and `bytes` of UTF-8 text.
    #[must_use]
    pub fn with_capacity(symbols: usize, bytes: usize) -> Self {
        let mut starts = Vec::with_capacity(symbols.saturating_add(1));
        starts.push(0);
        Self {
            buf: String::with_capacity(bytes),
            starts,
            table: HashTable::with_capacity(symbols),
        }
    }

    /// Returns the number of distinct symbols interned so far.
    #[must_use]
    pub fn len(&self) -> usize {
        self.starts.len().saturating_sub(1)
    }

    /// Returns `true` when no symbols have been interned.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Returns the total UTF-8 byte length stored in the contiguous arena.
    #[must_use]
    pub fn byte_len(&self) -> usize {
        self.buf.len()
    }

    /// Removes all interned symbols while retaining allocated capacity.
    pub fn clear(&mut self) {
        self.buf.clear();
        self.starts.clear();
        self.starts.push(0);
        self.table.clear();
    }

    /// Interns `text` and returns its stable [`SymId`].
    ///
    /// Wrapper over [`StringInterner::try_intern`] that returns an existing
    /// handle if `text` is already present, or the sentinel `SymId(u32::MAX)`
    /// without mutating the arena if 32-bit capacity is exhausted. Prefer
    /// [`StringInterner::try_intern`] when handling untrusted input sizes.
    #[inline]
    pub fn intern(&mut self, text: &str) -> SymId {
        match self.try_intern(text) {
            Ok(id) => id,
            Err(_) => SymId(u32::MAX),
        }
    }

    /// Interns `text` and returns its stable [`SymId`], or an [`InternError`] if
    /// the 32-bit symbol count or byte-offset limit would be exceeded.
    #[inline]
    pub fn try_intern(&mut self, text: &str) -> Result<SymId, InternError> {
        let hash = hash_str(text);
        let buf = &self.buf;
        let starts = &self.starts;
        let entry = self.table.entry(
            hash,
            |&id| eq_slice(buf, starts, id, text),
            |&existing| hash_str(slice_of(buf, starts, existing)),
        );
        match entry {
            Entry::Occupied(occ) => Ok(*occ.get()),
            Entry::Vacant(vac) => {
                let (id, new_end) = checked_append_bounds(
                    self.starts.len().saturating_sub(1),
                    self.buf.len(),
                    text.len(),
                )?;
                self.buf.push_str(text);
                self.starts.push(new_end);
                vac.insert(id);
                Ok(id)
            }
        }
    }

    /// Looks up `text` without inserting it.
    #[must_use]
    #[inline]
    pub fn get(&self, text: &str) -> Option<SymId> {
        let hash = hash_str(text);
        self.table
            .find(hash, |&id| eq_slice(&self.buf, &self.starts, id, text))
            .copied()
    }

    /// Returns `true` if `text` is already interned.
    #[must_use]
    #[inline]
    pub fn contains(&self, text: &str) -> bool {
        self.get(text).is_some()
    }

    /// Resolves `id` to its interned string slice, or `None` if out of bounds.
    #[must_use]
    #[inline]
    pub fn resolve(&self, id: SymId) -> Option<&str> {
        let i = id.index();
        let start = *self.starts.get(i)? as usize;
        let end = *self.starts.get(i + 1)? as usize;
        self.buf.get(start..end)
    }

    /// Resolves `id` to its interned string slice, or `""` if out of bounds.
    #[must_use]
    #[inline]
    pub fn resolve_or_empty(&self, id: SymId) -> &str {
        self.resolve(id).unwrap_or("")
    }

    /// Iterates over all `(SymId, &str)` pairs in deterministic insertion order.
    #[must_use]
    pub fn iter(&self) -> Iter<'_> {
        Iter {
            interner: self,
            front: 0,
            back: self.len(),
        }
    }
}

impl<'a> IntoIterator for &'a StringInterner {
    type Item = (SymId, &'a str);
    type IntoIter = Iter<'a>;

    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// Deterministic insertion-order iterator over `(SymId, &str)` pairs in a [`StringInterner`].
#[derive(Clone, Debug)]
pub struct Iter<'a> {
    interner: &'a StringInterner,
    front: usize,
    back: usize,
}

impl<'a> Iterator for Iter<'a> {
    type Item = (SymId, &'a str);

    fn next(&mut self) -> Option<Self::Item> {
        if self.front >= self.back {
            return None;
        }
        let id = SymId::from_index(self.front)?;
        self.front += 1;
        let text = self.interner.resolve(id)?;
        Some((id, text))
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = self.back.saturating_sub(self.front);
        (rem, Some(rem))
    }
}

impl DoubleEndedIterator for Iter<'_> {
    fn next_back(&mut self) -> Option<Self::Item> {
        if self.front >= self.back {
            return None;
        }
        self.back -= 1;
        let id = SymId::from_index(self.back)?;
        let text = self.interner.resolve(id)?;
        Some((id, text))
    }
}

impl ExactSizeIterator for Iter<'_> {}
impl FusedIterator for Iter<'_> {}

fn checked_append_bounds(
    current_syms: usize,
    current_bytes: usize,
    added_bytes: usize,
) -> Result<(SymId, u32), InternError> {
    let raw_id = u32::try_from(current_syms).map_err(|_| InternError::SymbolTableFull)?;
    if raw_id == u32::MAX {
        return Err(InternError::SymbolTableFull);
    }
    let total = current_bytes
        .checked_add(added_bytes)
        .and_then(|n| u32::try_from(n).ok())
        .ok_or(InternError::ArenaOverflow {
            current_bytes,
            added_bytes,
        })?;
    Ok((SymId(raw_id), total))
}

#[inline]
fn hash_str(text: &str) -> u64 {
    FxBuildHasher.hash_one(text)
}

#[inline]
fn slice_of<'a>(buf: &'a str, starts: &[u32], id: SymId) -> &'a str {
    let i = id.index();
    let start = starts.get(i).copied().unwrap_or(0) as usize;
    let end = starts.get(i + 1).copied().unwrap_or(0) as usize;
    buf.get(start..end).unwrap_or("")
}

#[inline]
fn eq_slice(buf: &str, starts: &[u32], id: SymId, text: &str) -> bool {
    let i = id.index();
    let start = starts.get(i).copied().unwrap_or(0) as usize;
    let end = starts.get(i + 1).copied().unwrap_or(0) as usize;
    end.wrapping_sub(start) == text.len() && buf.as_bytes().get(start..end) == Some(text.as_bytes())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn intern_deduplicates_resolves_and_handles_empty_unicode_and_long() {
        let mut interner = StringInterner::default();
        assert!(interner.is_empty());
        assert_eq!(interner.byte_len(), 0);

        let a = interner.intern("alpha");
        let b = interner.intern("beta");
        let a2 = interner.intern("alpha");
        let empty = interner.intern("");
        let unicode = interner.intern("café_αβγ_🦀");
        let long_text = "x".repeat(4_096);
        let long_id = interner.intern(&long_text);

        assert_eq!(a, a2);
        assert_ne!(a, b);
        assert_eq!(a.raw(), 0);
        assert_eq!(a.index(), 0);
        assert_eq!(SymId::from_index(1), Some(b));
        assert_eq!(interner.len(), 5);
        assert!(!interner.is_empty());
        assert!(interner.contains("beta"));
        assert!(!interner.contains("missing"));
        assert_eq!(interner.get("beta"), Some(b));
        assert_eq!(interner.get("missing"), None);
        assert_eq!(interner.resolve(a), Some("alpha"));
        assert_eq!(interner.resolve(b), Some("beta"));
        assert_eq!(interner.resolve(empty), Some(""));
        assert_eq!(interner.resolve(unicode), Some("café_αβγ_🦀"));
        assert_eq!(interner.resolve(long_id), Some(long_text.as_str()));
        assert_eq!(interner.resolve(SymId(99)), None);
        assert_eq!(interner.resolve_or_empty(SymId(99)), "");
        assert_eq!(interner.resolve_or_empty(a), "alpha");
        assert!(interner.byte_len() >= 4_096);
    }

    #[test]
    fn iteration_preserves_insertion_order_forward_and_reverse() {
        let mut interner = Interner::with_capacity(4, 32);
        let words = ["zeta", "alpha", "mu", "beta"];
        let ids: Vec<SymId> = words.iter().map(|w| interner.intern(w)).collect();

        let forward: Vec<(SymId, &str)> = (&interner).into_iter().collect();
        let expected: Vec<(SymId, &str)> = ids.iter().copied().zip(words).collect();
        assert_eq!(forward, expected);

        let mut iter = interner.iter();
        assert_eq!(iter.len(), 4);
        assert_eq!(iter.next(), Some((ids[0], "zeta")));
        assert_eq!(iter.next_back(), Some((ids[3], "beta")));
        assert_eq!(iter.len(), 2);
        assert_eq!(iter.next_back(), Some((ids[2], "mu")));
        assert_eq!(iter.next(), Some((ids[1], "alpha")));
        assert_eq!(iter.next(), None);
        assert_eq!(iter.next_back(), None);

        interner.clear();
        assert!(interner.is_empty());
        assert_eq!(interner.byte_len(), 0);
        assert_eq!(interner.get("zeta"), None);
        let fresh = interner.intern("fresh");
        assert_eq!(fresh, SymId(0));
    }

    #[test]
    fn intern_handles_growth_rehash_and_overflow_checks() {
        let mut interner = StringInterner::new();
        let ids: Vec<SymId> = (0..1_024)
            .map(|i| interner.try_intern(&format!("sym_{i}")).unwrap())
            .collect();
        for (i, &id) in ids.iter().enumerate() {
            let expected = format!("sym_{i}");
            assert_eq!(interner.resolve(id), Some(expected.as_str()));
            assert_eq!(interner.get(&expected), Some(id));
        }

        assert_eq!(
            checked_append_bounds(u32::MAX as usize, 0, 1),
            Err(InternError::SymbolTableFull)
        );
        assert_eq!(
            checked_append_bounds(0, u32::MAX as usize, 1),
            Err(InternError::ArenaOverflow {
                current_bytes: u32::MAX as usize,
                added_bytes: 1,
            })
        );
        assert_eq!(checked_append_bounds(7, 10, 5), Ok((SymId(7), 15)));
    }
}
