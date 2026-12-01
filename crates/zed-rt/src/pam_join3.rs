//! Iterative `O(m log(n/m + 1))` heterogeneous intersection and three-region
//! relational join (`design/03-03 §3.5`) building block.
//!
//! Inner helpers accept `&mut dyn FnMut` callbacks to prevent closure
//! monomorphization bloat across distinct call sites.

use crate::pam_bulk::{
    SetTask, drain_set_tasks, finish_join_task, map_entries_raw, retain_root_pair,
    split_around_pivot,
};
use crate::pam_monoid::AugMonoid;
use crate::pam_node::{NodePtr, OptNode, node_size, release_opt};
use crate::pam_types::{Join3Policy, JoinRegion, PamBudget, PamError, PamOrder, RegionPolicy};

/// Iterative `O(m log(n/m + 1))` heterogeneous intersection.
pub(crate) fn intersect_with_raw<K, V1, M1, V2, M2, V3, M3, O>(
    a_root: OptNode<K, V1, M1>,
    b_root: OptNode<K, V2, M2>,
    ord: &O,
    combine: &mut dyn FnMut(&K, &V1, &V2) -> V3,
    budget: &mut Option<&mut PamBudget>,
) -> Result<OptNode<K, V3, M3>, PamError>
where
    K: Clone,
    V1: Clone,
    V2: Clone,
    V3: Clone,
    M1: AugMonoid<K, V1>,
    M2: AugMonoid<K, V2>,
    M3: AugMonoid<K, V3>,
    O: PamOrder<K>,
{
    let (ra, rb) = retain_root_pair(a_root, b_root);
    let mut tasks: Vec<SetTask<K, V1, M1, V2, M2, V3>> = vec![SetTask::Run { a: ra, b: rb }];
    let mut results: Vec<OptNode<K, V3, M3>> = Vec::new();
    while let Some(task) = tasks.pop() {
        let step = match task {
            SetTask::Run { a, b } => {
                step_intersect_run(a, b, ord, combine, &mut tasks, &mut results, budget)
            }
            SetTask::JoinWith { key, val } => {
                finish_join_task(Some((key, val)), &mut results, budget)
            }
            SetTask::Join2 => finish_join_task(None, &mut results, budget),
        };
        if let Err(err) = step {
            drain_set_tasks(tasks, results, budget);
            return Err(err);
        }
    }
    Ok(results.pop().flatten())
}

fn step_intersect_run<K, V1, M1, V2, M2, V3, M3, O>(
    a: OptNode<K, V1, M1>,
    b: OptNode<K, V2, M2>,
    ord: &O,
    combine: &mut dyn FnMut(&K, &V1, &V2) -> V3,
    tasks: &mut Vec<SetTask<K, V1, M1, V2, M2, V3>>,
    results: &mut Vec<OptNode<K, V3, M3>>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<(), PamError>
where
    K: Clone,
    V1: Clone,
    V2: Clone,
    V3: Clone,
    M1: AugMonoid<K, V1>,
    M2: AugMonoid<K, V2>,
    M3: AugMonoid<K, V3>,
    O: PamOrder<K>,
{
    let (Some(a_ptr), Some(b_ptr)) = (a, b) else {
        release_opt(a, budget);
        release_opt(b, budget);
        results.push(None);
        return Ok(());
    };
    if node_size(Some(a_ptr)) >= node_size(Some(b_ptr)) {
        let sp = split_around_pivot(a_ptr, b_ptr, ord, budget)?;
        match sp.other_val {
            Some(av) => {
                let val = combine(&sp.pivot_key, &av, &sp.pivot_val);
                tasks.push(SetTask::JoinWith {
                    key: sp.pivot_key,
                    val,
                });
            }
            None => tasks.push(SetTask::Join2),
        }
        tasks.push(SetTask::Run {
            a: sp.other_right,
            b: sp.pivot_right,
        });
        tasks.push(SetTask::Run {
            a: sp.other_left,
            b: sp.pivot_left,
        });
    } else {
        let sp = split_around_pivot(b_ptr, a_ptr, ord, budget)?;
        match sp.other_val {
            Some(bv) => {
                let val = combine(&sp.pivot_key, &sp.pivot_val, &bv);
                tasks.push(SetTask::JoinWith {
                    key: sp.pivot_key,
                    val,
                });
            }
            None => tasks.push(SetTask::Join2),
        }
        tasks.push(SetTask::Run {
            a: sp.pivot_right,
            b: sp.other_right,
        });
        tasks.push(SetTask::Run {
            a: sp.pivot_left,
            b: sp.other_left,
        });
    }
    Ok(())
}

/// Iterative three-region relational join (`design/03-03 §3.5`).
#[expect(
    clippy::too_many_arguments,
    reason = "three-region join requires two roots, comparator, policy, three region callbacks, and budget"
)]
pub(crate) fn join3_raw<K, V1, M1, V2, M2, V3, M3, O>(
    a_root: OptNode<K, V1, M1>,
    b_root: OptNode<K, V2, M2>,
    ord: &O,
    policy: Join3Policy,
    on_left: &mut dyn FnMut(&K, &V1) -> V3,
    on_both: &mut dyn FnMut(&K, &V1, &V2) -> V3,
    on_right: &mut dyn FnMut(&K, &V2) -> V3,
    budget: &mut Option<&mut PamBudget>,
) -> Result<OptNode<K, V3, M3>, PamError>
where
    K: Clone,
    V1: Clone,
    V2: Clone,
    V3: Clone,
    M1: AugMonoid<K, V1>,
    M2: AugMonoid<K, V2>,
    M3: AugMonoid<K, V3>,
    O: PamOrder<K>,
{
    let (ra, rb) = retain_root_pair(a_root, b_root);
    let mut tasks: Vec<SetTask<K, V1, M1, V2, M2, V3>> = vec![SetTask::Run { a: ra, b: rb }];
    let mut results: Vec<OptNode<K, V3, M3>> = Vec::new();
    while let Some(task) = tasks.pop() {
        let step = match task {
            SetTask::Run { a, b } => step_join3_run(
                a,
                b,
                ord,
                policy,
                on_left,
                on_both,
                on_right,
                &mut tasks,
                &mut results,
                budget,
            ),
            SetTask::JoinWith { key, val } => {
                finish_join_task(Some((key, val)), &mut results, budget)
            }
            SetTask::Join2 => finish_join_task(None, &mut results, budget),
        };
        if let Err(err) = step {
            drain_set_tasks(tasks, results, budget);
            if let PamError::RegionNotEmpty { region } = err {
                let canon = canonicalize_empty_region_err(a_root, b_root, ord, policy, region)?;
                return Err(PamError::RegionNotEmpty { region: canon });
            }
            return Err(err);
        }
    }
    Ok(results.pop().flatten())
}

/// Ensures `AssertEmpty` failures report the earliest forbidden region in
/// canonical priority order (`LeftOnly < Both < RightOnly`), independent of
/// tree pivot shapes (runs only on the error path in `O(m + n)` with zero allocs).
fn canonicalize_empty_region_err<K, V1, M1, V2, M2, O>(
    a_root: OptNode<K, V1, M1>,
    b_root: OptNode<K, V2, M2>,
    ord: &O,
    policy: Join3Policy,
    hit: JoinRegion,
) -> Result<JoinRegion, PamError>
where
    M1: AugMonoid<K, V1>,
    M2: AugMonoid<K, V2>,
    O: PamOrder<K>,
{
    if hit == JoinRegion::LeftOnly
        || (policy.left_only != RegionPolicy::AssertEmpty
            && (hit == JoinRegion::Both || policy.both != RegionPolicy::AssertEmpty))
    {
        return Ok(hit);
    }
    let mut ia = crate::pam_iter::PamIter::new(a_root);
    let mut ib = crate::pam_iter::PamIter::new(b_root);
    let mut ka = ia.next().map(|(k, _)| k);
    let mut kb = ib.next().map(|(k, _)| k);
    let mut has_both = false;
    while let (Some(a_key), Some(b_key)) = (ka, kb) {
        match ord.cmp_keys(a_key, b_key)? {
            std::cmp::Ordering::Less => {
                if policy.left_only == RegionPolicy::AssertEmpty {
                    return Ok(JoinRegion::LeftOnly);
                }
                ka = ia.next().map(|(k, _)| k);
            }
            std::cmp::Ordering::Equal => {
                has_both = true;
                ka = ia.next().map(|(k, _)| k);
                kb = ib.next().map(|(k, _)| k);
            }
            std::cmp::Ordering::Greater => {
                kb = ib.next().map(|(k, _)| k);
            }
        }
    }
    if ka.is_some() && policy.left_only == RegionPolicy::AssertEmpty {
        return Ok(JoinRegion::LeftOnly);
    }
    if has_both && policy.both == RegionPolicy::AssertEmpty {
        return Ok(JoinRegion::Both);
    }
    Ok(hit)
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal three-region join step threads region callbacks and explicit work stacks"
)]
fn step_join3_run<K, V1, M1, V2, M2, V3, M3, O>(
    a: OptNode<K, V1, M1>,
    b: OptNode<K, V2, M2>,
    ord: &O,
    policy: Join3Policy,
    on_left: &mut dyn FnMut(&K, &V1) -> V3,
    on_both: &mut dyn FnMut(&K, &V1, &V2) -> V3,
    on_right: &mut dyn FnMut(&K, &V2) -> V3,
    tasks: &mut Vec<SetTask<K, V1, M1, V2, M2, V3>>,
    results: &mut Vec<OptNode<K, V3, M3>>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<(), PamError>
where
    K: Clone,
    V1: Clone,
    V2: Clone,
    V3: Clone,
    M1: AugMonoid<K, V1>,
    M2: AugMonoid<K, V2>,
    M3: AugMonoid<K, V3>,
    O: PamOrder<K>,
{
    if a.is_none() && b.is_none() {
        results.push(None);
        return Ok(());
    }
    let Some(a_ptr) = a else {
        let out = handle_one_sided(
            b,
            policy.right_only,
            JoinRegion::RightOnly,
            on_right,
            budget,
        )?;
        results.push(out);
        return Ok(());
    };
    let Some(b_ptr) = b else {
        let out = handle_one_sided(
            Some(a_ptr),
            policy.left_only,
            JoinRegion::LeftOnly,
            on_left,
            budget,
        )?;
        results.push(out);
        return Ok(());
    };
    if node_size(Some(a_ptr)) >= node_size(Some(b_ptr)) {
        step_join3_split_a(a_ptr, b_ptr, ord, policy, on_both, on_right, tasks, budget)
    } else {
        step_join3_split_b(a_ptr, b_ptr, ord, policy, on_left, on_both, tasks, budget)
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "splits left tree around right pivot with region policies and explicit task stack"
)]
fn step_join3_split_a<K, V1, M1, V2, M2, V3, O>(
    a_ptr: NodePtr<K, V1, M1>,
    b_ptr: NodePtr<K, V2, M2>,
    ord: &O,
    policy: Join3Policy,
    on_both: &mut dyn FnMut(&K, &V1, &V2) -> V3,
    on_right: &mut dyn FnMut(&K, &V2) -> V3,
    tasks: &mut Vec<SetTask<K, V1, M1, V2, M2, V3>>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<(), PamError>
where
    K: Clone,
    V1: Clone,
    V2: Clone,
    M1: AugMonoid<K, V1>,
    M2: AugMonoid<K, V2>,
    O: PamOrder<K>,
{
    let sp = split_around_pivot(a_ptr, b_ptr, ord, budget)?;
    let push_res = match sp.other_val {
        Some(av) => push_region_task(
            policy.both,
            JoinRegion::Both,
            sp.pivot_key,
            &mut |k| on_both(k, &av, &sp.pivot_val),
            tasks,
        ),
        None => push_region_task(
            policy.right_only,
            JoinRegion::RightOnly,
            sp.pivot_key,
            &mut |k| on_right(k, &sp.pivot_val),
            tasks,
        ),
    };
    if let Err(err) = push_res {
        release_opt(sp.other_left, budget);
        release_opt(sp.other_right, budget);
        release_opt(sp.pivot_left, budget);
        release_opt(sp.pivot_right, budget);
        return Err(err);
    }
    tasks.push(SetTask::Run {
        a: sp.other_right,
        b: sp.pivot_right,
    });
    tasks.push(SetTask::Run {
        a: sp.other_left,
        b: sp.pivot_left,
    });
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "splits right tree around left pivot with region policies and explicit task stack"
)]
fn step_join3_split_b<K, V1, M1, V2, M2, V3, O>(
    a_ptr: NodePtr<K, V1, M1>,
    b_ptr: NodePtr<K, V2, M2>,
    ord: &O,
    policy: Join3Policy,
    on_left: &mut dyn FnMut(&K, &V1) -> V3,
    on_both: &mut dyn FnMut(&K, &V1, &V2) -> V3,
    tasks: &mut Vec<SetTask<K, V1, M1, V2, M2, V3>>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<(), PamError>
where
    K: Clone,
    V1: Clone,
    V2: Clone,
    M1: AugMonoid<K, V1>,
    M2: AugMonoid<K, V2>,
    O: PamOrder<K>,
{
    let sp = split_around_pivot(b_ptr, a_ptr, ord, budget)?;
    let push_res = match sp.other_val {
        Some(bv) => push_region_task(
            policy.both,
            JoinRegion::Both,
            sp.pivot_key,
            &mut |k| on_both(k, &sp.pivot_val, &bv),
            tasks,
        ),
        None => push_region_task(
            policy.left_only,
            JoinRegion::LeftOnly,
            sp.pivot_key,
            &mut |k| on_left(k, &sp.pivot_val),
            tasks,
        ),
    };
    if let Err(err) = push_res {
        release_opt(sp.pivot_left, budget);
        release_opt(sp.pivot_right, budget);
        release_opt(sp.other_left, budget);
        release_opt(sp.other_right, budget);
        return Err(err);
    }
    tasks.push(SetTask::Run {
        a: sp.pivot_right,
        b: sp.other_right,
    });
    tasks.push(SetTask::Run {
        a: sp.pivot_left,
        b: sp.other_left,
    });
    Ok(())
}

fn handle_one_sided<K, VIn, MIn, VOut, MOut>(
    node: OptNode<K, VIn, MIn>,
    policy: RegionPolicy,
    region: JoinRegion,
    f: &mut dyn FnMut(&K, &VIn) -> VOut,
    budget: &mut Option<&mut PamBudget>,
) -> Result<OptNode<K, VOut, MOut>, PamError>
where
    K: Clone,
    MIn: AugMonoid<K, VIn>,
    MOut: AugMonoid<K, VOut>,
{
    match policy {
        RegionPolicy::Drop => {
            release_opt(node, budget);
            Ok(None)
        }
        RegionPolicy::AssertEmpty => {
            release_opt(node, budget);
            Err(PamError::RegionNotEmpty { region })
        }
        RegionPolicy::Keep => {
            let res = map_entries_raw(node, |k, v| f(k, v), budget);
            release_opt(node, budget);
            res
        }
    }
}

fn push_region_task<K, V1, M1, V2, M2, V3>(
    policy: RegionPolicy,
    region: JoinRegion,
    key: K,
    make_val: &mut dyn FnMut(&K) -> V3,
    tasks: &mut Vec<SetTask<K, V1, M1, V2, M2, V3>>,
) -> Result<(), PamError>
where
    M1: AugMonoid<K, V1>,
    M2: AugMonoid<K, V2>,
{
    match policy {
        RegionPolicy::Keep => {
            let val = make_val(&key);
            tasks.push(SetTask::JoinWith { key, val });
            Ok(())
        }
        RegionPolicy::Drop => {
            tasks.push(SetTask::Join2);
            Ok(())
        }
        RegionPolicy::AssertEmpty => Err(PamError::RegionNotEmpty { region }),
    }
}
