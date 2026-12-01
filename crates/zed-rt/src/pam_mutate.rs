//! Direct iterative `WB(3, 2)` `insert` and `remove` with Perceus `rc == 1`
//! in-place reuse (zero heap allocations on unique updates and unique removals).

use std::cmp::Ordering;

use crate::pam_balance::wb_balance_owned;
use crate::pam_join::pop_min_owned;
use crate::pam_monoid::AugMonoid;
use crate::pam_node::{
    NodePtr, OptNode, OwnedNodePairGuard, alloc_node, is_unique_ptr, node_mut, node_ref,
    record_reuse_opt, refresh_node, release_opt, retain_live_opt, retain_live_ptr,
    unpack_unique_node,
};
use crate::pam_types::{MAX_WB_DEPTH, PamBudget, PamError, PamOrder};

type PathStep<K, V, M> = (NodePtr<K, V, M>, bool);
type FindPathResult<K, V, M> = (usize, usize, OptNode<K, V, M>);
pub(crate) type RemoveResult<K, V, M> = (OptNode<K, V, M>, Option<V>);

fn find_path<K, V, M, O>(
    first: NodePtr<K, V, M>,
    ord: &O,
    key: &K,
    path: &mut [PathStep<K, V, M>; MAX_WB_DEPTH],
) -> Result<FindPathResult<K, V, M>, PamError>
where
    M: AugMonoid<K, V>,
    O: PamOrder<K>,
{
    let mut depth = 0usize;
    let mut unique_prefix = 0usize;
    let mut still_unique = true;
    let mut cur = Some(first);
    while let Some(ptr) = cur {
        let n = node_ref(ptr);
        let cmp = ord.cmp_keys(key, &n.key)?;
        if cmp == Ordering::Equal {
            return Ok((depth, unique_prefix, Some(ptr)));
        }
        if still_unique {
            if is_unique_ptr(ptr) {
                unique_prefix += 1;
            } else {
                still_unique = false;
            }
        }
        let went_left = cmp == Ordering::Less;
        path[depth] = (ptr, went_left);
        depth += 1;
        cur = if went_left { n.left } else { n.right };
    }
    Ok((depth, unique_prefix, None))
}

#[inline]
fn take_step_slot<K, V, M: AugMonoid<K, V>>(
    (ptr, went_left): PathStep<K, V, M>,
) -> OptNode<K, V, M> {
    let n = node_mut(ptr);
    if went_left {
        n.left.take()
    } else {
        n.right.take()
    }
}

#[inline]
fn set_step_slot<K, V, M: AugMonoid<K, V>>(
    (ptr, went_left): PathStep<K, V, M>,
    child: OptNode<K, V, M>,
) {
    let n = node_mut(ptr);
    if went_left {
        n.left = child;
    } else {
        n.right = child;
    }
}

/// Inserts or updates `(key, val)` in owned `root`.
///
/// When the target key exists along an exclusively owned (`rc == 1`) path,
/// updates the value and ancestor summaries in place with **zero allocations**.
pub(crate) fn insert_owned<K, V, M, O>(
    root: OptNode<K, V, M>,
    ord: &O,
    key: K,
    val: V,
    budget: &mut Option<&mut PamBudget>,
) -> Result<NodePtr<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
    O: PamOrder<K>,
{
    let Some(first) = root else {
        return alloc_node(key, val, None, None, budget);
    };
    let mut path = [(first, false); MAX_WB_DEPTH];
    let (depth, unique_prefix, found_ptr) = {
        let mut guard = OwnedNodePairGuard {
            a: Some(first),
            b: OptNode::<K, V, M>::None,
            budget,
        };
        let res = find_path(first, ord, &key, &mut path)?;
        let _ = guard.a.take();
        res
    };
    let (child, rebalance) = match found_ptr {
        Some(ptr) if unique_prefix == depth && is_unique_ptr(ptr) => {
            update_unique_in_place(ptr, &path[..depth], val, budget);
            return Ok(first);
        }
        Some(ptr) => (replace_shared_found(first, ptr, val, budget)?, false),
        None => match alloc_node(key, val, None, None, budget) {
            Ok(p) => (p, true),
            Err(err) => {
                release_opt(Some(first), budget);
                return Err(err);
            }
        },
    };
    if depth == 0 {
        release_opt(Some(first), budget);
        return Ok(child);
    }
    rebuild_nonempty_path(
        first,
        &path[..depth],
        unique_prefix,
        child,
        rebalance,
        budget,
    )
}

fn update_unique_in_place<K, V, M: AugMonoid<K, V>>(
    found: NodePtr<K, V, M>,
    path: &[PathStep<K, V, M>],
    val: V,
    budget: &mut Option<&mut PamBudget>,
) {
    node_mut(found).val = val;
    refresh_node(found);
    record_reuse_opt(budget);
    for &(ptr, _) in path.iter().rev() {
        refresh_node(ptr);
        record_reuse_opt(budget);
    }
}

fn replace_shared_found<K: Clone, V, M: AugMonoid<K, V>>(
    first: NodePtr<K, V, M>,
    found: NodePtr<K, V, M>,
    val: V,
    budget: &mut Option<&mut PamBudget>,
) -> Result<NodePtr<K, V, M>, PamError> {
    let (existing_key, fl, fr) = {
        let n = node_ref(found);
        (
            n.key.clone(),
            retain_live_opt(n.left),
            retain_live_opt(n.right),
        )
    };
    match alloc_node(existing_key, val, fl, fr, budget) {
        Ok(p) => Ok(p),
        Err(err) => {
            release_opt(Some(first), budget);
            Err(err)
        }
    }
}

/// Removes `key` from owned `root`, returning `(new_root, Option<removed_val>)`.
///
/// Returns `(root, None)` with zero allocations when `key` is absent.
/// Reuses uniquely owned (`rc == 1`) nodes and rotations in place.
pub(crate) fn remove_owned<K, V, M, O>(
    root: OptNode<K, V, M>,
    ord: &O,
    key: &K,
    budget: &mut Option<&mut PamBudget>,
) -> Result<RemoveResult<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
    O: PamOrder<K>,
{
    let Some(first) = root else {
        return Ok((None, None));
    };
    let mut path = [(first, false); MAX_WB_DEPTH];
    let (depth, unique_prefix, found_ptr) = {
        let mut guard = OwnedNodePairGuard {
            a: Some(first),
            b: OptNode::<K, V, M>::None,
            budget,
        };
        let res = find_path(first, ord, key, &mut path)?;
        let _ = guard.a.take();
        res
    };
    let Some(target_ptr) = found_ptr else {
        return Ok((Some(first), None));
    };
    let target_unique = unique_prefix == depth && is_unique_ptr(target_ptr);
    let (removed_val, child) = if target_unique {
        if depth > 0 {
            let _ = take_step_slot(path[depth - 1]);
        }
        match remove_unique_target(target_ptr, budget) {
            Ok(pair) => pair,
            Err(err) => {
                if depth > 0 {
                    release_opt(Some(first), budget);
                }
                return Err(err);
            }
        }
    } else {
        match remove_shared_target(target_ptr, budget) {
            Ok(pair) => pair,
            Err(err) => {
                release_opt(Some(first), budget);
                return Err(err);
            }
        }
    };
    if depth == 0 {
        if !target_unique {
            release_opt(Some(first), budget);
        }
        return Ok((child, Some(removed_val)));
    }
    let next_root = rebuild_mutate_path(first, &path[..depth], unique_prefix, child, true, budget)?;
    Ok((next_root, Some(removed_val)))
}

fn remove_unique_target<K, V, M>(
    target_ptr: NodePtr<K, V, M>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<(V, OptNode<K, V, M>), PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    let (left_opt, right_opt) = {
        let n = node_ref(target_ptr);
        (n.left, n.right)
    };
    let (Some(_), Some(r_ptr)) = (left_opt, right_opt) else {
        let u = unpack_unique_node(target_ptr, budget);
        return Ok((u.val, u.left.or(u.right)));
    };
    node_mut(target_ptr).right = None;
    let (succ_k, succ_v, new_right) = match pop_min_owned(r_ptr, budget) {
        Ok(parts) => parts,
        Err(err) => {
            release_opt(Some(target_ptr), budget);
            return Err(err);
        }
    };
    let removed_val = {
        let m = node_mut(target_ptr);
        m.key = succ_k;
        let old_v = std::mem::replace(&mut m.val, succ_v);
        m.right = new_right;
        old_v
    };
    refresh_node(target_ptr);
    record_reuse_opt(budget);
    let balanced = wb_balance_owned(target_ptr, budget)?;
    Ok((removed_val, Some(balanced)))
}

fn remove_shared_target<K, V, M>(
    target_ptr: NodePtr<K, V, M>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<(V, OptNode<K, V, M>), PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    let (removed_val, left, right) = {
        let n = node_ref(target_ptr);
        (n.val.clone(), n.left, n.right)
    };
    let (Some(l_ptr), Some(r_ptr)) = (left, right) else {
        return Ok((removed_val, retain_live_opt(left.or(right))));
    };
    let owned_left = Some(retain_live_ptr(l_ptr));
    let owned_right = retain_live_ptr(r_ptr);
    let (succ_k, succ_v, new_right) = match pop_min_owned(owned_right, budget) {
        Ok(parts) => parts,
        Err(err) => {
            release_opt(owned_left, budget);
            return Err(err);
        }
    };
    let built = alloc_node(succ_k, succ_v, owned_left, new_right, budget)
        .and_then(|p| wb_balance_owned(p, budget))?;
    Ok((removed_val, Some(built)))
}

fn rebuild_nonempty_path<K, V, M>(
    first: NodePtr<K, V, M>,
    path: &[PathStep<K, V, M>],
    unique_prefix: usize,
    child: NodePtr<K, V, M>,
    rebalance: bool,
    budget: &mut Option<&mut PamBudget>,
) -> Result<NodePtr<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    Ok(
        rebuild_mutate_path(first, path, unique_prefix, Some(child), rebalance, budget)?
            .unwrap_or(child),
    )
}

fn rebuild_mutate_path<K, V, M>(
    first: NodePtr<K, V, M>,
    path: &[PathStep<K, V, M>],
    unique_prefix: usize,
    mut child: OptNode<K, V, M>,
    rebalance: bool,
    budget: &mut Option<&mut PamBudget>,
) -> Result<OptNode<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    let mut d = path.len();
    while d > unique_prefix {
        d -= 1;
        let step = path[d];
        child = match rebuild_cow_step(step, child, rebalance, budget) {
            Ok(p) => Some(p),
            Err(err) => {
                release_opt(Some(first), budget);
                return Err(err);
            }
        };
    }
    if unique_prefix == 0 {
        release_opt(Some(first), budget);
        return Ok(child);
    }
    let old_slot = take_step_slot(path[unique_prefix - 1]);
    release_opt(old_slot, budget);
    let mut u = unique_prefix;
    while u > 0 {
        u -= 1;
        let step = path[u];
        if u > 0 {
            let _ = take_step_slot(path[u - 1]);
        }
        set_step_slot(step, child);
        refresh_node(step.0);
        record_reuse_opt(budget);
        child = if rebalance {
            match wb_balance_owned(step.0, budget) {
                Ok(p) => Some(p),
                Err(err) => {
                    if u > 0 {
                        release_opt(Some(first), budget);
                    }
                    return Err(err);
                }
            }
        } else {
            Some(step.0)
        };
    }
    Ok(child)
}

fn rebuild_cow_step<K, V, M>(
    (ptr, went_left): PathStep<K, V, M>,
    child: OptNode<K, V, M>,
    rebalance: bool,
    budget: &mut Option<&mut PamBudget>,
) -> Result<NodePtr<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    let (k, v, sibling) = {
        let n = node_ref(ptr);
        let sib = if went_left { n.right } else { n.left };
        (n.key.clone(), n.val.clone(), retain_live_opt(sib))
    };
    let (l, r) = if went_left {
        (child, sibling)
    } else {
        (sibling, child)
    };
    let built = alloc_node(k, v, l, r, budget)?;
    if rebalance {
        wb_balance_owned(built, budget)
    } else {
        Ok(built)
    }
}
