//! Persistent iterative three-region binary relational joins over `WB(3, 2)`
//! [`PamTree`] collections (`design/03-03 §3.5`).
//!
//! Provides:
//! - Full 15-form named relational catalog (`Join3Kind`) over all 27
//!   `(left_only, both, right_only)` [`Join3Policy`] triples,
//! - Owned homogeneous [`join3_owned_by_budgeted`] with Perceus `rc == 1`
//!   in-place node reuse, `O(1)` zero-copy unmatched subtree sharing, and
//!   `O(1)` pointer-identity subtree fast paths,
//! - Typed heterogeneous [`JoinEntry`] joins preserving outer key absence
//!   distinctly from stored `#none` values.

use crate::join::policy::scan_pair_for_earlier_region;
use crate::pam::PamTree;
use crate::pam_bulk::{SetTask, SetWorkGuard, finish_join_task, map_entries_raw};
use crate::pam_monoid::AugMonoid;
use crate::pam_node::{
    NodePtr, OptNode, OwnedNodePairGuard, node_ref, node_size, release_opt, retain_live_opt,
    unpack_unique_node,
};
use crate::pam_split::split_kv_owned;
use crate::pam_types::{
    Join3Policy, JoinRegion, PamBudget, PamError, PamOrder, RegionPolicy, StdOrd,
};

/// Strategy for combining values on keys present in both inputs during an
/// owned homogeneous [`join3_owned_by_budgeted`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SameKeyCombine {
    /// Always keep the left value (`idempotent`: allows `O(1)` shared subtree reuse).
    KeepLeft,
    /// Always keep the right value (`idempotent`: allows `O(1)` shared subtree reuse).
    KeepRight,
    /// Invoke the caller's custom combiner callback on every shared key.
    Custom,
}

/// Runtime options for [`join3_owned_by_budgeted`].
pub struct OwnedJoin3Opts<'a, K, V, O> {
    /// Key comparator.
    pub ord: &'a O,
    /// Three-region policy triple.
    pub policy: Join3Policy,
    /// Fast-path mode for shared subtrees on `Both` keys.
    pub combine_mode: SameKeyCombine,
    /// Value combiner invoked for `Both` keys when `policy.both == Keep` and
    /// `combine_mode == Custom`.
    pub on_both: &'a mut dyn FnMut(&K, &V, &V) -> V,
}

/// Owned persistent iterative three-region join over homogeneous [`PamTree`]s.
///
/// Runs in `O(m log(n/m + 1))` structural work, with:
/// - **Zero-copy `O(1)` subtree sharing** for unmatched kept subtrees,
/// - **Zero-copy `O(1)` pointer-identity skipping** when `a_ptr == b_ptr`
///   (`Drop`, `AssertEmpty`, or idempotent `KeepLeft`/`KeepRight`),
/// - **Perceus `rc == 1` in-place spine reuse** via owned splits and joins.
pub fn join3_owned_by_budgeted<K, V, M, O>(
    a: PamTree<K, V, M>,
    b: PamTree<K, V, M>,
    opts: &mut OwnedJoin3Opts<'_, K, V, O>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<PamTree<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
    O: PamOrder<K>,
{
    let a_raw = a.into_raw();
    let b_raw = b.into_raw();
    let mut g = SetWorkGuard {
        tasks: vec![SetTask::Run { a: a_raw, b: b_raw }],
        results: Vec::new(),
        budget,
    };
    while let Some(task) = g.tasks.pop() {
        let step = match task {
            SetTask::Run { a: ra, b: rb } => {
                step_owned_run(ra, rb, opts, &mut g.tasks, &mut g.results, g.budget)
            }
            SetTask::JoinWith { key, val } => {
                finish_join_task(Some((key, val)), &mut g.results, g.budget)
            }
            SetTask::Join2 => finish_join_task(None, &mut g.results, g.budget),
        };
        if let Err(err) = step {
            let final_err = match err {
                PamError::RegionNotEmpty { region } => {
                    match canonicalize_owned_err(&g.tasks, opts.ord, opts.policy, region) {
                        Ok(canon) => PamError::RegionNotEmpty { region: canon },
                        Err(cmp_err) => cmp_err,
                    }
                }
                other => other,
            };
            drop(g);
            return Err(final_err);
        }
    }
    Ok(PamTree::from_raw(g.finish()))
}

fn step_owned_run<K, V, M, O>(
    a: OptNode<K, V, M>,
    b: OptNode<K, V, M>,
    opts: &mut OwnedJoin3Opts<'_, K, V, O>,
    tasks: &mut Vec<SetTask<K, V, M, V, M, V>>,
    results: &mut Vec<OptNode<K, V, M>>,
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
        return finish_one_sided_owned(
            b,
            opts.policy.right_only,
            JoinRegion::RightOnly,
            results,
            budget,
        );
    };
    let Some(b_ptr) = b else {
        return finish_one_sided_owned(
            Some(a_ptr),
            opts.policy.left_only,
            JoinRegion::LeftOnly,
            results,
            budget,
        );
    };
    if a_ptr == b_ptr {
        return finish_identical_owned(a_ptr, b_ptr, opts, results, budget);
    }
    split_and_push_owned(a_ptr, b_ptr, opts, tasks, budget)
}

fn finish_one_sided_owned<K, V, M: AugMonoid<K, V>>(
    node: OptNode<K, V, M>,
    policy: RegionPolicy,
    region: JoinRegion,
    results: &mut Vec<OptNode<K, V, M>>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<(), PamError> {
    match policy {
        RegionPolicy::Keep => {
            results.push(node);
            Ok(())
        }
        RegionPolicy::Drop => {
            release_opt(node, budget);
            results.push(None);
            Ok(())
        }
        RegionPolicy::AssertEmpty => {
            release_opt(node, budget);
            Err(PamError::RegionNotEmpty { region })
        }
    }
}

fn finish_identical_owned<K, V, M, O>(
    a_ptr: NodePtr<K, V, M>,
    b_ptr: NodePtr<K, V, M>,
    opts: &mut OwnedJoin3Opts<'_, K, V, O>,
    results: &mut Vec<OptNode<K, V, M>>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<(), PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
    O: PamOrder<K>,
{
    match opts.policy.both {
        RegionPolicy::Drop => {
            release_opt(Some(a_ptr), budget);
            release_opt(Some(b_ptr), budget);
            results.push(None);
            Ok(())
        }
        RegionPolicy::AssertEmpty => {
            release_opt(Some(a_ptr), budget);
            release_opt(Some(b_ptr), budget);
            Err(PamError::RegionNotEmpty {
                region: JoinRegion::Both,
            })
        }
        RegionPolicy::Keep => match opts.combine_mode {
            SameKeyCombine::KeepLeft | SameKeyCombine::KeepRight => {
                release_opt(Some(b_ptr), budget);
                results.push(Some(a_ptr));
                Ok(())
            }
            SameKeyCombine::Custom => {
                let guard = OwnedNodePairGuard {
                    a: Some(a_ptr),
                    b: Some(b_ptr),
                    budget,
                };
                let mapped =
                    map_entries_raw(Some(a_ptr), |k, v| (opts.on_both)(k, v, v), guard.budget)?;
                drop(guard);
                results.push(mapped);
                Ok(())
            }
        },
    }
}

type UnpackedPivot<K, V, M> = (K, V, OptNode<K, V, M>, OptNode<K, V, M>);

fn unpack_pivot_owned<K, V, M>(
    pivot: NodePtr<K, V, M>,
    budget: &mut Option<&mut PamBudget>,
) -> UnpackedPivot<K, V, M>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    if crate::pam_node::is_unique_ptr(pivot) {
        let u = unpack_unique_node(pivot, budget);
        (u.key, u.val, u.left, u.right)
    } else {
        let (k, v, l, r) = {
            let n = node_ref(pivot);
            (n.key.clone(), n.val.clone(), n.left, n.right)
        };
        let lo = retain_live_opt(l);
        let ro = retain_live_opt(r);
        release_opt(Some(pivot), budget);
        (k, v, lo, ro)
    }
}

fn split_and_push_owned<K, V, M, O>(
    a_ptr: NodePtr<K, V, M>,
    b_ptr: NodePtr<K, V, M>,
    opts: &mut OwnedJoin3Opts<'_, K, V, O>,
    tasks: &mut Vec<SetTask<K, V, M, V, M, V>>,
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
    let (pk, pv, pl, pr) = unpack_pivot_owned(pivot, budget);
    let mut p_guard = OwnedNodePairGuard {
        a: pl,
        b: pr,
        budget,
    };
    let (ol, ov_kv, or) = split_kv_owned(Some(other), opts.ord, &pk, p_guard.budget)?;
    let (pl_o, pr_o) = (p_guard.a.take(), p_guard.b.take());
    drop(p_guard);

    let join_idx = tasks.len();
    tasks.push(SetTask::Join2);
    if split_a {
        tasks.push(SetTask::Run { a: or, b: pr_o });
        tasks.push(SetTask::Run { a: ol, b: pl_o });
    } else {
        tasks.push(SetTask::Run { a: pr_o, b: or });
        tasks.push(SetTask::Run { a: pl_o, b: ol });
    }
    let ov = ov_kv.map(|(_, v)| v);
    schedule_owned_pivot(split_a, pk, pv, ov, opts, tasks, join_idx)
}

fn schedule_owned_pivot<K, V, M, O>(
    split_a: bool,
    pk: K,
    pv: V,
    ov: Option<V>,
    opts: &mut OwnedJoin3Opts<'_, K, V, O>,
    tasks: &mut [SetTask<K, V, M, V, M, V>],
    join_idx: usize,
) -> Result<(), PamError>
where
    M: AugMonoid<K, V>,
{
    if let Some(other_v) = ov {
        let (va, vb) = if split_a {
            (other_v, pv)
        } else {
            (pv, other_v)
        };
        match opts.policy.both {
            RegionPolicy::Keep => {
                let val = match opts.combine_mode {
                    SameKeyCombine::KeepLeft => va,
                    SameKeyCombine::KeepRight => vb,
                    SameKeyCombine::Custom => (opts.on_both)(&pk, &va, &vb),
                };
                tasks[join_idx] = SetTask::JoinWith { key: pk, val };
                Ok(())
            }
            RegionPolicy::Drop => Ok(()),
            RegionPolicy::AssertEmpty => Err(PamError::RegionNotEmpty {
                region: JoinRegion::Both,
            }),
        }
    } else {
        let (pol, region) = if split_a {
            (opts.policy.right_only, JoinRegion::RightOnly)
        } else {
            (opts.policy.left_only, JoinRegion::LeftOnly)
        };
        match pol {
            RegionPolicy::Keep => {
                tasks[join_idx] = SetTask::JoinWith { key: pk, val: pv };
                Ok(())
            }
            RegionPolicy::Drop => Ok(()),
            RegionPolicy::AssertEmpty => Err(PamError::RegionNotEmpty { region }),
        }
    }
}

/// Owned homogeneous three-region join under [`StdOrd`] (keeps left value on
/// `Both` hits when `combine_mode == KeepLeft`).
pub fn join3_owned<K, V, M>(
    a: PamTree<K, V, M>,
    b: PamTree<K, V, M>,
    policy: Join3Policy,
    combine_mode: SameKeyCombine,
    mut on_both: impl FnMut(&K, &V, &V) -> V,
) -> Result<PamTree<K, V, M>, PamError>
where
    K: Ord + Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    let mut opts = OwnedJoin3Opts {
        ord: &StdOrd,
        policy,
        combine_mode,
        on_both: &mut on_both,
    };
    join3_owned_by_budgeted(a, b, &mut opts, &mut None)
}

/// Canonicalizes an `AssertEmpty` error against remaining pending subtrees of
/// an owned join in `LeftOnly < Both < RightOnly` priority order without
/// retaining input roots (preserving Perceus `rc == 1` reuse).
fn canonicalize_owned_err<K, V, M, O>(
    tasks: &[SetTask<K, V, M, V, M, V>],
    ord: &O,
    policy: Join3Policy,
    hit: JoinRegion,
) -> Result<JoinRegion, PamError>
where
    M: AugMonoid<K, V>,
    O: PamOrder<K>,
{
    if hit == JoinRegion::LeftOnly
        || (policy.left_only != RegionPolicy::AssertEmpty
            && (hit == JoinRegion::Both || policy.both != RegionPolicy::AssertEmpty))
    {
        return Ok(hit);
    }
    let mut best = hit;
    for task in tasks {
        let SetTask::Run { a, b } = task else {
            continue;
        };
        let r = scan_pair_for_earlier_region(*a, *b, ord, policy, best)?;
        if r == JoinRegion::LeftOnly {
            return Ok(JoinRegion::LeftOnly);
        }
        best = r;
    }
    Ok(best)
}
