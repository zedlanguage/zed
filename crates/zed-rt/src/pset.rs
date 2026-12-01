//! Canonical deterministic persistent ordered set (`ObjTag::PSet`).
//!
//! Shares [`crate::pmap`]'s AVL-balanced [`ObjTag::PMapNode`] engine (storing
//! `Word::unit()` as the value slot), providing canonical order independent of
//! insertion history, `O(1)` cardinality, `O(log N)` membership/insert/remove/rank,
//! `O(m log(n/m + 1))` union/intersection/difference, and Perceus in-place reuse.

use crate::heap::{ObjTag, RtError, RtHeap};
use crate::pmap_ops::CombineOp;
use crate::word::Word;

impl RtHeap {
    /// Allocates an empty canonical persistent set (`ObjTag::PSet`).
    pub fn alloc_pset_empty(&mut self) -> Result<Word, RtError> {
        self.alloc_tree_wrapper(ObjTag::PSet, Word::unit())
    }

    /// Allocates a canonical persistent set populated from `items`.
    pub(crate) fn alloc_pset_inner(&mut self, items: &[Word]) -> Result<Word, RtError> {
        let mut set = self.alloc_pset_empty()?;
        for &item in items {
            match self.pset_insert_inner(set, item) {
                Ok(next) => set = next,
                Err(err) => {
                    self.release_live(set);
                    return Err(err);
                }
            }
        }
        Ok(set)
    }

    /// Returns the cardinality of `set` in `O(1)`.
    pub(crate) fn pset_len_inner(&self, set: Word) -> Result<u64, RtError> {
        let (_, root) = self.tree_wrapper_root(set, ObjTag::PSet)?;
        Ok(self.pmap_node_meta(root).0)
    }

    /// Returns `true` iff `set` contains `item` in `O(log N)`.
    pub(crate) fn pset_contains_inner(&self, set: Word, item: Word) -> Result<bool, RtError> {
        let (_, root) = self.tree_wrapper_root(set, ObjTag::PSet)?;
        Ok(self.tree_find(root, item)?.is_some())
    }

    /// Returns the `rank`-th element of `set` in canonical ascending order (`O(log N)`).
    pub(crate) fn pset_kth_inner(&self, set: Word, rank: u64) -> Result<Word, RtError> {
        let (_, root) = self.tree_wrapper_root(set, ObjTag::PSet)?;
        Ok(self.tree_kth(root, rank)?.0)
    }

    /// Materializes all elements of `set` in canonical ascending order (`O(N)`).
    pub(crate) fn pset_to_vec_inner(&self, set: Word) -> Result<Vec<Word>, RtError> {
        let (_, root) = self.tree_wrapper_root(set, ObjTag::PSet)?;
        let total = usize::try_from(self.pmap_node_meta(root).0).unwrap_or(0);
        let mut out = Vec::with_capacity(total);
        let mut stack = Vec::new();
        self.push_left_spine(root, &mut stack);
        while let Some(ptr) = stack.pop() {
            let b = *self.pmap_node_ref(ptr);
            out.push(b.key);
            self.push_left_spine(b.right, &mut stack);
        }
        Ok(out)
    }

    /// Inserts `item` into `old` in `O(log N)` with Perceus in-place reuse when unique.
    ///
    /// Consumes one ownership reference to `old` on `Ok` and retains `item` on `Ok`.
    pub(crate) fn pset_insert_inner(&mut self, old: Word, item: Word) -> Result<Word, RtError> {
        self.tree_wrapper_insert(old, ObjTag::PSet, item, Word::unit())
    }

    /// Removes `item` from `old` in `O(log N)` with Perceus in-place reuse when unique.
    ///
    /// Returns `(new_set, was_present)`. Consumes one ownership reference to `old` on `Ok`.
    pub(crate) fn pset_remove_inner(
        &mut self,
        old: Word,
        item: Word,
    ) -> Result<(Word, bool), RtError> {
        let (next, removed) = self.tree_wrapper_remove(old, ObjTag::PSet, item)?;
        Ok((next, removed.is_some()))
    }

    /// Computes canonical set union `a ∪ b` in `O(m log(n/m + 1))`.
    pub(crate) fn pset_union_inner(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        self.tree_wrapper_combine(ObjTag::PSet, CombineOp::Union, a, b)
    }

    /// Computes canonical set intersection `a ∩ b` in `O(m log(n/m + 1))`.
    pub(crate) fn pset_intersect_inner(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        self.tree_wrapper_combine(ObjTag::PSet, CombineOp::Intersect, a, b)
    }

    /// Computes canonical set difference `a \ b` in `O(m log(n/m + 1))`.
    pub(crate) fn pset_diff_inner(&mut self, a: Word, b: Word) -> Result<Word, RtError> {
        self.tree_wrapper_combine(ObjTag::PSet, CombineOp::Diff, a, b)
    }
}
