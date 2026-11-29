//! Arena-backed deterministic string interner with `Copy` `u32` handles.
//!
//! Stores every unique symbol in a single contiguous UTF-8 buffer indexed by
//! `SymId(u32)` and deduplicated through a `hashbrown::HashTable<SymId>` using
//! deterministic `FxHasher`. Zero `Arc<str>`, zero `unsafe`, zero global state.

use std::hash::BuildHasher;

use hashbrown::HashTable;
use rustc_hash::FxBuildHasher;

/// Compact `Copy` identifier for an interned symbol.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SymId(pub u32);

impl SymId {
    /// Returns the zero-based arena index for dense `Vec` side-tables.
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

/// Owning symbol interner backed by a single contiguous UTF-8 arena.
///
/// Complexity: amortized `O(len)` to intern a symbol, `O(1)` to resolve a
/// [`SymId`] back to `&str`.
#[derive(Clone, Debug, Default)]
pub struct Interner {
    buf: String,
    /// Byte start offsets in `buf`; `starts.len() == count + 1`, with the last
    /// entry equal to `buf.len()`.
    starts: Vec<u32>,
    table: HashTable<SymId>,
}

impl Interner {
    /// Creates an empty symbol interner.
    #[must_use]
    pub fn new() -> Self {
        Self {
            buf: String::new(),
            starts: vec![0],
            table: HashTable::new(),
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

    /// Interns `text` and returns its stable [`SymId`].
    pub fn intern(&mut self, text: &str) -> SymId {
        if self.starts.is_empty() {
            self.starts.push(0);
        }
        let hash = hash_str(text);
        if let Some(&id) = self
            .table
            .find(hash, |&id| slice_of(&self.buf, &self.starts, id) == text)
        {
            return id;
        }
        let next_idx = self.starts.len().saturating_sub(1);
        let id = SymId(u32::try_from(next_idx).unwrap_or(u32::MAX));
        self.buf.push_str(text);
        let new_end = u32::try_from(self.buf.len()).unwrap_or(u32::MAX);
        self.starts.push(new_end);

        let buf = &self.buf;
        let starts = &self.starts;
        self.table.insert_unique(hash, id, |&existing| {
            hash_str(slice_of(buf, starts, existing))
        });
        id
    }

    /// Looks up `text` without inserting it.
    #[must_use]
    pub fn get(&self, text: &str) -> Option<SymId> {
        let hash = hash_str(text);
        self.table
            .find(hash, |&id| slice_of(&self.buf, &self.starts, id) == text)
            .copied()
    }

    /// Resolves `id` to its interned string slice, or `None` if out of bounds.
    #[must_use]
    pub fn resolve(&self, id: SymId) -> Option<&str> {
        let i = id.index();
        let start = usize::try_from(*self.starts.get(i)?).ok()?;
        let end = usize::try_from(*self.starts.get(i + 1)?).ok()?;
        self.buf.get(start..end)
    }
}

fn hash_str(text: &str) -> u64 {
    FxBuildHasher.hash_one(text)
}

fn slice_of<'a>(buf: &'a str, starts: &[u32], id: SymId) -> &'a str {
    let i = id.index();
    let start = starts.get(i).copied().unwrap_or(0) as usize;
    let end = starts.get(i + 1).copied().unwrap_or(0) as usize;
    buf.get(start..end).unwrap_or("")
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn intern_deduplicates_and_resolves() {
        let mut interner = Interner::new();
        assert!(interner.is_empty());

        let a = interner.intern("alpha");
        let b = interner.intern("beta");
        let a2 = interner.intern("alpha");
        let empty = interner.intern("");

        assert_eq!(a, a2);
        assert_ne!(a, b);
        assert_eq!(interner.len(), 3);
        assert_eq!(interner.get("beta"), Some(b));
        assert_eq!(interner.get("missing"), None);
        assert_eq!(interner.resolve(a), Some("alpha"));
        assert_eq!(interner.resolve(b), Some("beta"));
        assert_eq!(interner.resolve(empty), Some(""));
        assert_eq!(interner.resolve(SymId(99)), None);
    }

    #[test]
    fn intern_handles_growth_and_rehash() {
        let mut interner = Interner::new();
        let ids: Vec<SymId> = (0..1024)
            .map(|i| interner.intern(&format!("sym_{i}")))
            .collect();
        for (i, id) in ids.iter().enumerate() {
            let expected = format!("sym_{i}");
            assert_eq!(interner.resolve(*id), Some(expected.as_str()));
            assert_eq!(interner.get(&expected), Some(*id));
        }
    }

    #[test]
    fn interner_scales_linearly_at_8x() {
        let report = zed_benchkit::check_scaling(
            "zed_intern_linear",
            1_000,
            3,
            |n| (0..n).map(|i| format!("ident_{i}")).collect::<Vec<_>>(),
            |names| {
                let mut interner = Interner::new();
                for name in names {
                    let _ = interner.intern(name);
                }
                assert_eq!(interner.len(), names.len());
            },
        )
        .unwrap();
        assert!(report.work_ratio < zed_benchkit::HARD_LIMIT_RATIO);
    }
}
