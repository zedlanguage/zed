//! Structural symmetric and asymmetric `diff` over persistent [`PamTree`]
//! collections, skipping identical shared subtrees in `O(1)` via physical
//! pointer identity (`a_ptr == b_ptr`) in 100% safe Rust.

use crate::pam::PamTree;
use crate::pam_bulk::{
    SetTask, SetWorkGuard, finish_join_task, map_entries_raw, retain_root_pair, split_around_pivot,
};
use crate::pam_monoid::{AugMonoid, SizeOnly};
use crate::pam_node::{NodePtr, OptNode, node_size, release_opt};
use crate::pam_types::{PamBudget, PamError, PamOrder, StdOrd};

/// One structural delta entry comparing `old` against `new`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum DiffEntry<V> {
    /// Key present only in `old` (deleted in `new`).
    Removed(V),
    /// Key present in both `old` and `new` with unequal values.
    Changed {
        /// Value stored in `old`.
        old: V,
        /// Value stored in `new`.
        new: V,
    },
    /// Key present only in `new` (inserted in `new`).
    Added(V),
}

/// Direction / filter mode of a structural [`PamTree`] diff.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DiffMode {
    /// Full bidirectional delta emitting `Removed`, `Changed`, and `Added`.
    Symmetric,
    /// Asymmetric removals only (`dom(old) \ dom(new)`).
    LeftOnly,
    /// Asymmetric additions only (`dom(new) \ dom(old)`).
    RightOnly,
    /// Asymmetric upsert delta emitting `Added` and `Changed` entries from `new`.
    AddedOrChanged,
}

/// Observability counters recording `O(1)` shared-subtree skips during [`diff_by_budgeted`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct DiffStats {
    /// Number of subtrees skipped in `O(1)` via physical pointer equality (`a_ptr == b_ptr`).
    pub skipped_subtrees: u64,
    /// Total entries covered by skipped identical subtrees.
    pub skipped_entries: u64,
    /// Number of pivot entries directly compared across `old` and `new`.
    pub compared_entries: u64,
}

/// Persistent delta tree returned by [`diff`] / [`diff_by_budgeted`].
pub type DiffTree<K, V> = PamTree<K, DiffEntry<V>, SizeOnly>;

/// Combined delta tree and skip statistics returned by [`diff`] / [`diff_by_budgeted`].
pub type DiffOutput<K, V> = (DiffTree<K, V>, DiffStats);

type DiffTask<K, V, M> = SetTask<K, V, M, V, M, DiffEntry<V>>;

/// Options bundling comparator, mode, value equality, and stats for [`diff_by_budgeted`].
struct DiffCtx<'a, V, O> {
    ord: &'a O,
    mode: DiffMode,
    val_eq: &'a mut dyn FnMut(&V, &V) -> bool,
    stats: &'a mut DiffStats,
}

/// Computes the structural delta from `old` to `new` under comparator `ord`,
/// skipping physically shared identical subtrees in `O(1)` time.
pub fn diff_by_budgeted<K, V, M, O>(
    old: &PamTree<K, V, M>,
    new: &PamTree<K, V, M>,
    ord: &O,
    mode: DiffMode,
    mut val_eq: impl FnMut(&V, &V) -> bool,
    budget: &mut Option<&mut PamBudget>,
) -> Result<DiffOutput<K, V>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
    O: PamOrder<K>,
{
    let mut stats = DiffStats::default();
    let (ra, rb) = retain_root_pair(old.root, new.root);
    let mut ctx = DiffCtx {
        ord,
        mode,
        val_eq: &mut val_eq,
        stats: &mut stats,
    };
    let mut g = SetWorkGuard {
        tasks: vec![SetTask::Run { a: ra, b: rb }],
        results: Vec::new(),
        budget,
    };
    while let Some(task) = g.tasks.pop() {
        match task {
            SetTask::Run { a, b } => {
                step_diff_run(a, b, &mut ctx, &mut g.tasks, &mut g.results, g.budget)?;
            }
            SetTask::JoinWith { key, val } => {
                finish_join_task(Some((key, val)), &mut g.results, g.budget)?;
            }
            SetTask::Join2 => finish_join_task(None, &mut g.results, g.budget)?,
        }
    }
    Ok((PamTree::from_raw(g.finish()), stats))
}

/// Computes the structural delta from `old` to `new` under [`StdOrd`] and [`PartialEq`].
pub fn diff<K, V, M>(
    old: &PamTree<K, V, M>,
    new: &PamTree<K, V, M>,
    mode: DiffMode,
) -> Result<DiffOutput<K, V>, PamError>
where
    K: Ord + Clone,
    V: PartialEq + Clone,
    M: AugMonoid<K, V>,
{
    diff_by_budgeted(old, new, &StdOrd, mode, |a, b| a == b, &mut None)
}

/// Tests structural equality of two [`PamTree`]s, skipping shared subtrees in `O(1)`.
pub fn trees_equal_by<K, V, M, O>(
    a: &PamTree<K, V, M>,
    b: &PamTree<K, V, M>,
    ord: &O,
    mut val_eq: impl FnMut(&V, &V) -> bool,
) -> Result<(bool, DiffStats), PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
    O: PamOrder<K>,
{
    let mut stats = DiffStats::default();
    if a.len() != b.len() {
        return Ok((false, stats));
    }
    let (delta, st) = diff_by_budgeted(a, b, ord, DiffMode::Symmetric, &mut val_eq, &mut None)?;
    stats = st;
    Ok((delta.is_empty(), stats))
}

/// Applies a [`DiffMode::Symmetric`] delta produced by [`diff_by_budgeted`] to
/// `old`, reconstructing a tree equal to `new` in `O(|diff| log(|old|/|diff| + 1))`.
pub fn apply_diff_by_budgeted<K, V, M, O>(
    old: &PamTree<K, V, M>,
    delta: &PamTree<K, DiffEntry<V>, SizeOnly>,
    ord: &O,
    budget: &mut Option<&mut PamBudget>,
) -> Result<PamTree<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
    O: PamOrder<K>,
{
    let mut cur = old.share()?;
    for (k, entry) in delta.iter() {
        cur = match entry {
            DiffEntry::Removed(_) => cur.remove_by_budgeted(ord, k, budget)?.0,
            DiffEntry::Changed { new, .. } | DiffEntry::Added(new) => {
                cur.insert_by_budgeted(ord, k.clone(), new.clone(), budget)?
            }
        };
    }
    Ok(cur)
}

/// Applies a [`DiffMode::Symmetric`] delta under [`StdOrd`].
pub fn apply_diff<K, V, M>(
    old: &PamTree<K, V, M>,
    delta: &PamTree<K, DiffEntry<V>, SizeOnly>,
) -> Result<PamTree<K, V, M>, PamError>
where
    K: Ord + Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    apply_diff_by_budgeted(old, delta, &StdOrd, &mut None)
}

fn step_diff_run<K, V, M, O>(
    a: OptNode<K, V, M>,
    b: OptNode<K, V, M>,
    ctx: &mut DiffCtx<'_, V, O>,
    tasks: &mut Vec<DiffTask<K, V, M>>,
    results: &mut Vec<OptNode<K, DiffEntry<V>, SizeOnly>>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<(), PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
    O: PamOrder<K>,
{
    if a.is_none() && b.is_none() {
        results.push(None);
        return Ok(());
    }
    let Some(a_ptr) = a else {
        let emit = matches!(
            ctx.mode,
            DiffMode::Symmetric | DiffMode::RightOnly | DiffMode::AddedOrChanged
        );
        let out_res = if emit {
            map_entries_raw(b, |_, v| DiffEntry::Added(v.clone()), budget)
        } else {
            Ok(None)
        };
        release_opt(b, budget);
        results.push(out_res?);
        return Ok(());
    };
    let Some(b_ptr) = b else {
        let emit = matches!(ctx.mode, DiffMode::Symmetric | DiffMode::LeftOnly);
        let out_res = if emit {
            map_entries_raw(Some(a_ptr), |_, v| DiffEntry::Removed(v.clone()), budget)
        } else {
            Ok(None)
        };
        release_opt(Some(a_ptr), budget);
        results.push(out_res?);
        return Ok(());
    };
    if a_ptr == b_ptr {
        ctx.stats.skipped_subtrees = ctx.stats.skipped_subtrees.saturating_add(1);
        ctx.stats.skipped_entries = ctx
            .stats
            .skipped_entries
            .saturating_add(node_size(Some(a_ptr)));
        release_opt(Some(a_ptr), budget);
        release_opt(Some(b_ptr), budget);
        results.push(None);
        return Ok(());
    }
    step_diff_split(a_ptr, b_ptr, ctx, tasks, budget)
}

fn step_diff_split<K, V, M, O>(
    a_ptr: NodePtr<K, V, M>,
    b_ptr: NodePtr<K, V, M>,
    ctx: &mut DiffCtx<'_, V, O>,
    tasks: &mut Vec<DiffTask<K, V, M>>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<(), PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
    O: PamOrder<K>,
{
    let split_a = node_size(Some(a_ptr)) >= node_size(Some(b_ptr));
    let (other, pivot) = if split_a {
        (a_ptr, b_ptr)
    } else {
        (b_ptr, a_ptr)
    };
    let sp = split_around_pivot(other, pivot, ctx.ord, budget)?;
    ctx.stats.compared_entries = ctx.stats.compared_entries.saturating_add(1);
    // Push all 4 owned split subtrees onto `tasks` (protected by `SetWorkGuard`)
    // BEFORE calling user `val_eq`, so a panic in `val_eq` leaks zero nodes.
    let join_idx = tasks.len();
    tasks.push(SetTask::Join2);
    if split_a {
        tasks.push(SetTask::Run {
            a: sp.other_right,
            b: sp.pivot_right,
        });
        tasks.push(SetTask::Run {
            a: sp.other_left,
            b: sp.pivot_left,
        });
    } else {
        tasks.push(SetTask::Run {
            a: sp.pivot_right,
            b: sp.other_right,
        });
        tasks.push(SetTask::Run {
            a: sp.pivot_left,
            b: sp.other_left,
        });
    }
    if let Some(val) = classify_pivot_diff(split_a, sp.other_val, sp.pivot_val, ctx) {
        tasks[join_idx] = SetTask::JoinWith {
            key: sp.pivot_key,
            val,
        };
    }
    Ok(())
}

fn classify_pivot_diff<V, O>(
    split_a: bool,
    other_val: Option<V>,
    pivot_val: V,
    ctx: &mut DiffCtx<'_, V, O>,
) -> Option<DiffEntry<V>> {
    match other_val {
        Some(ov) => {
            let (old_v, new_v) = if split_a {
                (ov, pivot_val)
            } else {
                (pivot_val, ov)
            };
            match ctx.mode {
                DiffMode::Symmetric | DiffMode::AddedOrChanged => {
                    if (ctx.val_eq)(&old_v, &new_v) {
                        None
                    } else {
                        Some(DiffEntry::Changed {
                            old: old_v,
                            new: new_v,
                        })
                    }
                }
                DiffMode::LeftOnly | DiffMode::RightOnly => None,
            }
        }
        None => {
            if split_a {
                // Pivot came from `b` (`new`) and was absent from `a` (`old`).
                match ctx.mode {
                    DiffMode::Symmetric | DiffMode::RightOnly | DiffMode::AddedOrChanged => {
                        Some(DiffEntry::Added(pivot_val))
                    }
                    DiffMode::LeftOnly => None,
                }
            } else {
                // Pivot came from `a` (`old`) and was absent from `b` (`new`).
                match ctx.mode {
                    DiffMode::Symmetric | DiffMode::LeftOnly => Some(DiffEntry::Removed(pivot_val)),
                    DiffMode::RightOnly | DiffMode::AddedOrChanged => None,
                }
            }
        }
    }
}
