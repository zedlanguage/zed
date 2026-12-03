//! Iterative `O(m log(n/m + 1))` persistent bulk `patch` over [`PamTree`]
//! (`WB(3, 2)`), sharing all unmodified subtrees and guaranteeing zero leaks
//! under [`PamBudget`] OOM rollback.

use std::cmp::Ordering;

use crate::pam::PamTree;
use crate::pam_join::{join_owned, join2_owned};
use crate::pam_monoid::AugMonoid;
use crate::pam_node::{OptNode, alloc_node, release_opt, retain_live_opt};
use crate::pam_split::split_borrowed;
use crate::pam_types::{PamBudget, PamError, PamOrder, StdOrd};
use crate::patch::{
    EditOp, EditRank, FoldSlot, KeyedEdit, PatchAtoms, PatchError, PatchValue, UpdateFn,
    fold_ranked_edits,
};

struct KeyedGroup<'a, K, V, U> {
    key: &'a K,
    edits: Vec<&'a EditOp<V, U>>,
}

enum PamPatchTask<K, V, M: AugMonoid<K, PatchValue<V>>> {
    Run {
        base: OptNode<K, PatchValue<V>, M>,
        lo: usize,
        hi: usize,
    },
    JoinWith {
        key: K,
        val: PatchValue<V>,
    },
    Join2,
}

struct PamPatchGuard<'a, 'b, K, V, M: AugMonoid<K, PatchValue<V>>> {
    tasks: Vec<PamPatchTask<K, V, M>>,
    results: Vec<OptNode<K, PatchValue<V>, M>>,
    budget: &'a mut Option<&'b mut PamBudget>,
}

impl<K, V, M: AugMonoid<K, PatchValue<V>>> PamPatchGuard<'_, '_, K, V, M> {
    fn finish(mut self) -> OptNode<K, PatchValue<V>, M> {
        let out = self.results.pop().flatten();
        let _ = std::mem::take(&mut self.tasks);
        let _ = std::mem::take(&mut self.results);
        out
    }
}

impl<K, V, M: AugMonoid<K, PatchValue<V>>> Drop for PamPatchGuard<'_, '_, K, V, M> {
    fn drop(&mut self) {
        for r in std::mem::take(&mut self.results) {
            release_opt(r, self.budget);
        }
        for t in std::mem::take(&mut self.tasks) {
            if let PamPatchTask::Run { base, .. } = t {
                release_opt(base, self.budget);
            }
        }
    }
}

/// Applies keyed, ranked batch `edits` to persistent `base` under [`Ord`] in
/// `O(m log(n/m + 1))` time, sharing unmodified subtrees.
pub fn patch_pam_tree<K, V, U, M>(
    base: &PamTree<K, PatchValue<V>, M>,
    edits: &[KeyedEdit<K, V, U>],
    atoms: PatchAtoms,
) -> Result<PamTree<K, PatchValue<V>, M>, PatchError>
where
    K: Ord + Clone,
    V: Clone,
    U: UpdateFn<V>,
    M: AugMonoid<K, PatchValue<V>>,
{
    patch_pam_tree_by_budgeted(base, &StdOrd, edits, atoms, &mut None)
}

/// Budget-tracked [`patch_pam_tree`] under [`Ord`].
pub fn patch_pam_tree_budgeted<K, V, U, M>(
    base: &PamTree<K, PatchValue<V>, M>,
    edits: &[KeyedEdit<K, V, U>],
    atoms: PatchAtoms,
    budget: &mut Option<&mut PamBudget>,
) -> Result<PamTree<K, PatchValue<V>, M>, PatchError>
where
    K: Ord + Clone,
    V: Clone,
    U: UpdateFn<V>,
    M: AugMonoid<K, PatchValue<V>>,
{
    patch_pam_tree_by_budgeted(base, &StdOrd, edits, atoms, budget)
}

/// Budget-tracked `O(m log(n/m + 1))` iterative bulk `patch` over [`PamTree`] under `ord`.
pub fn patch_pam_tree_by_budgeted<K, V, U, M, O>(
    base: &PamTree<K, PatchValue<V>, M>,
    ord: &O,
    edits: &[KeyedEdit<K, V, U>],
    atoms: PatchAtoms,
    budget: &mut Option<&mut PamBudget>,
) -> Result<PamTree<K, PatchValue<V>, M>, PatchError>
where
    K: Clone,
    V: Clone,
    U: UpdateFn<V>,
    M: AugMonoid<K, PatchValue<V>>,
    O: PamOrder<K>,
{
    if edits.is_empty() {
        return Ok(base.share()?);
    }
    let groups = group_pam_edits(edits, ord)?;
    let root = retain_live_opt(base.root);
    let mut g = PamPatchGuard {
        tasks: vec![PamPatchTask::Run {
            base: root,
            lo: 0,
            hi: groups.len(),
        }],
        results: Vec::new(),
        budget,
    };
    while let Some(task) = g.tasks.pop() {
        match task {
            PamPatchTask::Run { base: cur, lo, hi } => {
                step_pam_patch(cur, &groups, lo, hi, ord, atoms, &mut g)?
            }
            PamPatchTask::JoinWith { key, val } => {
                let right = g.results.pop().flatten();
                let left = g.results.pop().flatten();
                let merged = join_owned(left, key, val, right, g.budget)?;
                g.results.push(Some(merged));
            }
            PamPatchTask::Join2 => {
                let right = g.results.pop().flatten();
                let left = g.results.pop().flatten();
                let merged = join2_owned(left, right, g.budget)?;
                g.results.push(merged);
            }
        }
    }
    Ok(PamTree::from_raw(g.finish()))
}

fn group_pam_edits<'a, K, V, U, O>(
    edits: &'a [KeyedEdit<K, V, U>],
    ord: &O,
) -> Result<Vec<KeyedGroup<'a, K, V, U>>, PatchError>
where
    O: PamOrder<K>,
{
    let mut order: Vec<usize> = (0..edits.len()).collect();
    let mut cmp_err: Option<PamError> = None;
    order.sort_by(|&a, &b| {
        if cmp_err.is_some() {
            return Ordering::Equal;
        }
        match ord.cmp_keys(&edits[a].key, &edits[b].key) {
            Ok(Ordering::Equal) => edits[a].rank.cmp(&edits[b].rank),
            Ok(o) => o,
            Err(err) => {
                cmp_err = Some(err);
                Ordering::Equal
            }
        }
    });
    if let Some(err) = cmp_err {
        return Err(PatchError::Pam(err));
    }
    let mut groups: Vec<KeyedGroup<'a, K, V, U>> = Vec::new();
    let mut prev_rank = EditRank(0);
    for idx in order {
        let e = &edits[idx];
        let same_key = match groups.last() {
            Some(last) => ord.cmp_keys(last.key, &e.key)? == Ordering::Equal,
            None => false,
        };
        if same_key {
            if e.rank == prev_rank {
                return Err(PatchError::DuplicateEditRank);
            }
            if let Some(last) = groups.last_mut() {
                last.edits.push(&e.op);
            }
            prev_rank = e.rank;
        } else {
            groups.push(KeyedGroup {
                key: &e.key,
                edits: vec![&e.op],
            });
            prev_rank = e.rank;
        }
    }
    Ok(groups)
}

fn step_pam_patch<K, V, U, M, O>(
    base: OptNode<K, PatchValue<V>, M>,
    groups: &[KeyedGroup<'_, K, V, U>],
    lo: usize,
    hi: usize,
    ord: &O,
    atoms: PatchAtoms,
    g: &mut PamPatchGuard<'_, '_, K, V, M>,
) -> Result<(), PatchError>
where
    K: Clone,
    V: Clone,
    U: UpdateFn<V>,
    M: AugMonoid<K, PatchValue<V>>,
    O: PamOrder<K>,
{
    if lo == hi {
        g.results.push(base);
        return Ok(());
    }
    if base.is_none() {
        let built = build_pam_from_absent(&groups[lo..hi], atoms, g.budget)?;
        g.results.push(built);
        return Ok(());
    }
    let mid = lo + (hi - lo) / 2;
    let pivot = &groups[mid];
    let split_res = split_borrowed(base, ord, pivot.key, g.budget);
    release_opt(base, g.budget);
    let (base_l, old_val, base_r) = split_res?;
    let folded = fold_ranked_edits(FoldSlot::from_existing(old_val), &pivot.edits, atoms);
    match folded.into_patch_value() {
        Some(val) => g.tasks.push(PamPatchTask::JoinWith {
            key: pivot.key.clone(),
            val,
        }),
        None => g.tasks.push(PamPatchTask::Join2),
    }
    g.tasks.push(PamPatchTask::Run {
        base: base_r,
        lo: mid + 1,
        hi,
    });
    g.tasks.push(PamPatchTask::Run {
        base: base_l,
        lo,
        hi: mid,
    });
    Ok(())
}

fn build_pam_from_absent<K, V, U, M>(
    groups: &[KeyedGroup<'_, K, V, U>],
    atoms: PatchAtoms,
    budget: &mut Option<&mut PamBudget>,
) -> Result<OptNode<K, PatchValue<V>, M>, PatchError>
where
    K: Clone,
    V: Clone,
    U: UpdateFn<V>,
    M: AugMonoid<K, PatchValue<V>>,
{
    let mut entries: Vec<(K, PatchValue<V>)> = Vec::new();
    for grp in groups {
        let folded = fold_ranked_edits(FoldSlot::Absent, &grp.edits, atoms);
        if let Some(val) = folded.into_patch_value() {
            entries.push((grp.key.clone(), val));
        }
    }
    if entries.is_empty() {
        return Ok(None);
    }
    enum BuildTask {
        Split(usize, usize),
        Combine(usize),
    }
    let mut stack = vec![BuildTask::Split(0, entries.len())];
    let mut built: Vec<OptNode<K, PatchValue<V>, M>> = Vec::new();
    while let Some(task) = stack.pop() {
        match task {
            BuildTask::Split(lo, hi) => {
                if lo >= hi {
                    built.push(None);
                } else {
                    let mid = lo + (hi - lo) / 2;
                    stack.push(BuildTask::Combine(mid));
                    stack.push(BuildTask::Split(mid + 1, hi));
                    stack.push(BuildTask::Split(lo, mid));
                }
            }
            BuildTask::Combine(mid) => {
                let right = built.pop().flatten();
                let left = built.pop().flatten();
                let (k, v) = entries[mid].clone();
                match alloc_node(k, v, left, right, budget) {
                    Ok(node) => built.push(Some(node)),
                    Err(err) => {
                        for n in built {
                            release_opt(n, budget);
                        }
                        return Err(PatchError::Pam(err));
                    }
                }
            }
        }
    }
    Ok(built.pop().flatten())
}
