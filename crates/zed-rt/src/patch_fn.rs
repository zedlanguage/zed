//! Persistent function-override overlay (`f.patch(delta)`) backed by a
//! [`PamTree`] storing values, tombstones, and persistent radix-16
//! [`DeferredEditChain`]s so possibly-divergent base functions are never
//! evaluated at unqueried or `#set`-overwritten keys, repeated deferred
//! updates append in `O(1)` amortized time, and `eval_at` performs zero heap
//! allocations (`design/03-04 §4.5`).

use std::sync::Arc;

use crate::pam::PamTree;
use crate::pam_monoid::SizeOnly;
use crate::pam_types::{PamBudget, StdOrd};
use crate::patch::{
    EditOp, EditRank, FoldSlot, KeyedEdit, PatchAtoms, PatchError, PatchValue, UpdateFn,
    fold_ranked_edits, fold_ranked_edits_iter,
};

const DEFERRED_BITS: u32 = 4;
const DEFERRED_BRANCH: usize = 1 << DEFERRED_BITS;
const MAX_DEFERRED_DEPTH: usize = 12;

/// Single deferred edit stored lazily inside [`FunctionOverrideSlot::Deferred`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DeferredEdit<V, U> {
    /// Edit instruction deferred until the key is queried.
    pub op: EditOp<V, U>,
}

#[derive(Debug)]
enum DeferredNode<V, U> {
    Internal(Vec<Arc<Self>>),
    Leaf(Arc<Vec<DeferredEdit<V, U>>>),
}

/// Persistent radix-16 append-only edit chain with `O(1)` cloning, `O(1)`
/// amortized persistent append (avoiding `Θ(q^2)` history copying), and
/// zero-allocation oldest-to-newest iteration for [`FunctionPatchOverlay::eval_at`].
#[derive(Debug)]
pub struct DeferredEditChain<V, U> {
    len: usize,
    shift: u32,
    root: Option<Arc<DeferredNode<V, U>>>,
    tail: Arc<Vec<DeferredEdit<V, U>>>,
}

impl<V, U> Clone for DeferredEditChain<V, U> {
    #[inline]
    fn clone(&self) -> Self {
        Self {
            len: self.len,
            shift: self.shift,
            root: self.root.as_ref().map(Arc::clone),
            tail: Arc::clone(&self.tail),
        }
    }
}

impl<V: PartialEq, U: PartialEq> PartialEq for DeferredEditChain<V, U> {
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len && self.iter().eq(other.iter())
    }
}

impl<V: Eq, U: Eq> Eq for DeferredEditChain<V, U> {}

impl<V, U> DeferredEditChain<V, U> {
    /// Returns the number of deferred edits stored in this chain in `O(1)`.
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` iff this deferred chain contains zero edits.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns a zero-allocation iterator yielding deferred edits in exact
    /// oldest-to-newest application order.
    #[must_use]
    pub fn iter(&self) -> DeferredEditIter<'_, V, U> {
        let mut it = DeferredEditIter {
            frames: [(&[], 0); MAX_DEFERRED_DEPTH],
            depth: 0,
            cur_leaf: &[],
            leaf_idx: 0,
            in_tail: false,
            tail: self.tail.as_slice(),
        };
        if let Some(root) = self.root.as_deref() {
            it.descend_left(root);
        } else {
            it.in_tail = true;
            it.cur_leaf = it.tail;
        }
        it
    }
}

impl<V: Clone, U: Clone> DeferredEditChain<V, U> {
    fn from_ops(ops: &[&EditOp<V, U>]) -> Self {
        let mut chain = Self {
            len: 0,
            shift: 0,
            root: None,
            tail: Arc::new(Vec::with_capacity(ops.len().min(DEFERRED_BRANCH))),
        };
        chain.append_ops_in_place(ops);
        chain
    }

    fn extend_persistent(&self, ops: &[&EditOp<V, U>]) -> Self {
        let mut next = self.clone();
        next.append_ops_in_place(ops);
        next
    }

    fn append_ops_in_place(&mut self, ops: &[&EditOp<V, U>]) {
        for &op in ops {
            let edit = DeferredEdit { op: op.clone() };
            if self.tail.len() < DEFERRED_BRANCH {
                Arc::make_mut(&mut self.tail).push(edit);
            } else {
                let full_leaf = Arc::new(DeferredNode::Leaf(Arc::clone(&self.tail)));
                self.push_full_leaf(full_leaf);
                let mut fresh_tail = Vec::with_capacity(4);
                fresh_tail.push(edit);
                self.tail = Arc::new(fresh_tail);
            }
            self.len += 1;
        }
    }

    fn push_full_leaf(&mut self, leaf: Arc<DeferredNode<V, U>>) {
        let tail_off = self.len - DEFERRED_BRANCH;
        let Some(old_root) = self.root.take() else {
            self.root = Some(leaf);
            self.shift = 0;
            return;
        };
        let cap_at_shift = DEFERRED_BRANCH << self.shift;
        if tail_off >= cap_at_shift {
            let right = wrap_new_path(self.shift, leaf);
            self.root = Some(Arc::new(DeferredNode::Internal(vec![old_root, right])));
            self.shift += DEFERRED_BITS;
        } else {
            self.root = Some(insert_leaf_into_trie(old_root, self.shift, tail_off, leaf));
        }
    }
}

fn wrap_new_path<V, U>(shift: u32, mut cur: Arc<DeferredNode<V, U>>) -> Arc<DeferredNode<V, U>> {
    let mut level = 0u32;
    while level < shift {
        cur = Arc::new(DeferredNode::Internal(vec![cur]));
        level += DEFERRED_BITS;
    }
    cur
}

fn insert_leaf_into_trie<V, U>(
    root: Arc<DeferredNode<V, U>>,
    shift: u32,
    idx: usize,
    leaf: Arc<DeferredNode<V, U>>,
) -> Arc<DeferredNode<V, U>> {
    let mut path: [Option<Arc<DeferredNode<V, U>>>; MAX_DEFERRED_DEPTH] =
        std::array::from_fn(|_| None);
    let mut slots = [0usize; MAX_DEFERRED_DEPTH];
    let mut depth = 0usize;
    let mut cur = Some(root);
    let mut level = shift;
    let mut child_to_insert = leaf;
    while let Some(node) = cur.take() {
        let slot = (idx >> level) & (DEFERRED_BRANCH - 1);
        let next_node = match node.as_ref() {
            DeferredNode::Internal(children) => {
                if level == DEFERRED_BITS {
                    None
                } else if slot < children.len() {
                    Some(Arc::clone(&children[slot]))
                } else {
                    child_to_insert = wrap_new_path(level - DEFERRED_BITS, child_to_insert);
                    None
                }
            }
            DeferredNode::Leaf(_) => None,
        };
        path[depth] = Some(node);
        slots[depth] = slot;
        depth += 1;
        cur = next_node;
        if cur.is_some() {
            level -= DEFERRED_BITS;
        }
    }
    let mut rebuilt = child_to_insert;
    for d in (0..depth).rev() {
        if let Some(parent) = path[d].take()
            && let DeferredNode::Internal(children) = parent.as_ref()
        {
            let mut next_children = children.clone();
            if d == depth - 1 {
                next_children.push(rebuilt);
            } else {
                next_children[slots[d]] = rebuilt;
            }
            rebuilt = Arc::new(DeferredNode::Internal(next_children));
        }
    }
    rebuilt
}

type DeferredBranchSlice<'a, V, U> = &'a [Arc<DeferredNode<V, U>>];

/// Zero-allocation forward iterator over a [`DeferredEditChain`].
pub struct DeferredEditIter<'a, V, U> {
    frames: [(DeferredBranchSlice<'a, V, U>, usize); MAX_DEFERRED_DEPTH],
    depth: usize,
    cur_leaf: &'a [DeferredEdit<V, U>],
    leaf_idx: usize,
    in_tail: bool,
    tail: &'a [DeferredEdit<V, U>],
}

impl<'a, V, U> DeferredEditIter<'a, V, U> {
    fn descend_left(&mut self, mut node: &'a DeferredNode<V, U>) {
        loop {
            match node {
                DeferredNode::Leaf(leaf) => {
                    self.cur_leaf = leaf.as_slice();
                    self.leaf_idx = 0;
                    return;
                }
                DeferredNode::Internal(children) => {
                    self.frames[self.depth] = (children.as_slice(), 1);
                    self.depth += 1;
                    node = children[0].as_ref();
                }
            }
        }
    }

    fn advance_leaf(&mut self) -> bool {
        while self.depth > 0 {
            let top = self.depth - 1;
            let (slice, next_idx) = self.frames[top];
            if next_idx < slice.len() {
                self.frames[top].1 = next_idx + 1;
                let next_node = slice[next_idx].as_ref();
                self.descend_left(next_node);
                return true;
            }
            self.depth -= 1;
        }
        if !self.in_tail {
            self.in_tail = true;
            self.cur_leaf = self.tail;
            self.leaf_idx = 0;
            return !self.cur_leaf.is_empty();
        }
        false
    }
}

impl<'a, V, U> Iterator for DeferredEditIter<'a, V, U> {
    type Item = &'a DeferredEdit<V, U>;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        while self.leaf_idx >= self.cur_leaf.len() {
            if !self.advance_leaf() {
                return None;
            }
        }
        let item = &self.cur_leaf[self.leaf_idx];
        self.leaf_idx += 1;
        Some(item)
    }
}

/// Persistent override entry in a [`FunctionPatchOverlay`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FunctionOverrideSlot<V, U> {
    /// Key unconditionally bound to `val` (never calls base function `f`).
    Value(PatchValue<V>),
    /// Key explicitly deleted via tombstone (lookup yields absence without calling `f`).
    Tombstone,
    /// Deferred ranked edit chain folded lazily against `f(key)` upon lookup.
    Deferred(DeferredEditChain<V, U>),
}

/// Persistent function-override map representing `f.patch(delta)` (`design/03-04 §4.5`).
pub struct FunctionPatchOverlay<K, V, U> {
    overrides: PamTree<K, FunctionOverrideSlot<V, U>, SizeOnly>,
    atoms: PatchAtoms,
}

impl<K, V, U> std::fmt::Debug for FunctionPatchOverlay<K, V, U> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("FunctionPatchOverlay")
            .field("override_len", &self.overrides.len())
            .field("atoms", &self.atoms)
            .finish()
    }
}

impl<K: Ord + Clone, V: Clone, U: UpdateFn<V> + Clone> FunctionPatchOverlay<K, V, U> {
    /// Creates an empty identity overlay (all lookups delegate directly to `base`).
    #[must_use]
    pub const fn new(atoms: PatchAtoms) -> Self {
        Self {
            overrides: PamTree::new(),
            atoms,
        }
    }

    /// Releases the internal override tree against `budget`.
    pub fn drop_budgeted(self, budget: &mut PamBudget) {
        self.overrides.drop_budgeted(budget);
    }

    /// Returns the number of overridden keys in `O(1)`.
    #[must_use]
    pub fn override_len(&self) -> u64 {
        self.overrides.len()
    }

    /// Looks up the raw override slot for `key` in `O(log m)` with zero allocations.
    #[must_use]
    pub fn slot(&self, key: &K) -> Option<&FunctionOverrideSlot<V, U>> {
        self.overrides.lookup(key)
    }

    /// Applies an atomic wave of keyed, ranked edits onto this overlay,
    /// returning a new persistent [`FunctionPatchOverlay`].
    ///
    /// Never calls the underlying base function `f`:
    /// - If a key's edit sequence contains `#set(v)` (or builds on an existing
    ///   `Value`/`Tombstone` slot), the suffix is folded eagerly into `Value` or
    ///   `Tombstone` without touching `f(key)`.
    /// - Otherwise edits are appended persistently in `O(1)` amortized time into
    ///   [`FunctionOverrideSlot::Deferred`] and folded against `f(key)` only when
    ///   [`Self::eval_at`] queries that key.
    pub fn patch(&self, edits: &[KeyedEdit<K, V, U>]) -> Result<Self, PatchError> {
        self.patch_budgeted(edits, &mut None)
    }

    /// Budget-tracked [`Self::patch`].
    pub fn patch_budgeted(
        &self,
        edits: &[KeyedEdit<K, V, U>],
        budget: &mut Option<&mut PamBudget>,
    ) -> Result<Self, PatchError> {
        if edits.is_empty() {
            return Ok(Self {
                overrides: self.overrides.share()?,
                atoms: self.atoms,
            });
        }
        let grouped = group_fn_edits(edits)?;
        let mut next = self.overrides.share()?;
        for (key, key_ops) in grouped {
            let next_slot = merge_override_slot(next.lookup(key), &key_ops, self.atoms);
            next = next.insert_by_budgeted(&StdOrd, key.clone(), next_slot, budget)?;
        }
        Ok(Self {
            overrides: next,
            atoms: self.atoms,
        })
    }

    /// Evaluates the patched function at `key`, calling `base(key)` **only**
    /// when `key` has no eager `Value`/`Tombstone` override, with **zero heap
    /// allocation** during deferred-chain traversal.
    pub fn eval_at<F>(&self, key: &K, base: F) -> Option<PatchValue<V>>
    where
        F: FnOnce(&K) -> Option<PatchValue<V>>,
    {
        match self.overrides.lookup(key) {
            None => base(key),
            Some(FunctionOverrideSlot::Value(v)) => Some(v.clone()),
            Some(FunctionOverrideSlot::Tombstone) => None,
            Some(FunctionOverrideSlot::Deferred(chain)) => fold_ranked_edits_iter(
                FoldSlot::from_existing(base(key)),
                chain.iter().map(|d| &d.op),
                self.atoms,
            )
            .into_patch_value(),
        }
    }
}

type FnKeyGroup<'a, K, V, U> = (&'a K, Vec<&'a EditOp<V, U>>);

fn group_fn_edits<'a, K: Ord, V, U>(
    edits: &'a [KeyedEdit<K, V, U>],
) -> Result<Vec<FnKeyGroup<'a, K, V, U>>, PatchError> {
    let mut order: Vec<usize> = (0..edits.len()).collect();
    order.sort_by(|&a, &b| {
        edits[a]
            .key
            .cmp(&edits[b].key)
            .then_with(|| edits[a].rank.cmp(&edits[b].rank))
    });
    let mut groups: Vec<(&'a K, Vec<&'a EditOp<V, U>>)> = Vec::new();
    let mut prev_rank = EditRank(0);
    for idx in order {
        let e = &edits[idx];
        if let Some(last) = groups.last_mut()
            && last.0 == &e.key
        {
            if e.rank == prev_rank {
                return Err(PatchError::DuplicateEditRank);
            }
            last.1.push(&e.op);
            prev_rank = e.rank;
        } else {
            groups.push((&e.key, vec![&e.op]));
            prev_rank = e.rank;
        }
    }
    Ok(groups)
}

fn merge_override_slot<V: Clone, U: UpdateFn<V> + Clone>(
    existing: Option<&FunctionOverrideSlot<V, U>>,
    new_ops: &[&EditOp<V, U>],
    atoms: PatchAtoms,
) -> FunctionOverrideSlot<V, U> {
    if let Some(last_set_pos) = new_ops.iter().rposition(|op| matches!(op, EditOp::Set(_))) {
        let folded = fold_ranked_edits(FoldSlot::Absent, &new_ops[last_set_pos..], atoms);
        return match folded.into_patch_value() {
            Some(val) => FunctionOverrideSlot::Value(val),
            None => FunctionOverrideSlot::Tombstone,
        };
    }
    match existing {
        Some(FunctionOverrideSlot::Value(v)) => {
            let folded =
                fold_ranked_edits(FoldSlot::from_existing(Some(v.clone())), new_ops, atoms);
            match folded.into_patch_value() {
                Some(val) => FunctionOverrideSlot::Value(val),
                None => FunctionOverrideSlot::Tombstone,
            }
        }
        Some(FunctionOverrideSlot::Tombstone) => {
            let folded = fold_ranked_edits(FoldSlot::Absent, new_ops, atoms);
            match folded.into_patch_value() {
                Some(val) => FunctionOverrideSlot::Value(val),
                None => FunctionOverrideSlot::Tombstone,
            }
        }
        Some(FunctionOverrideSlot::Deferred(prev)) => {
            FunctionOverrideSlot::Deferred(prev.extend_persistent(new_ops))
        }
        None => FunctionOverrideSlot::Deferred(DeferredEditChain::from_ops(new_ops)),
    }
}
