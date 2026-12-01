//! Iterative `WB(3, 2)` `join`, `join2`, and `pop_min` primitives with Perceus
//! unique-prefix spine reuse and zero native recursion.

use std::cmp::Ordering;

use crate::pam_balance::wb_balance_owned;
use crate::pam_monoid::AugMonoid;
use crate::pam_node::{
    NodePtr, OptNode, alloc_node, is_unique_ptr, max_key_ref, min_key_ref, node_mut, node_ref,
    node_size, record_reuse_opt, refresh_node, release_opt, retain_live_opt, unpack_unique_node,
};
use crate::pam_types::{MAX_WB_DEPTH, PamBudget, PamError, PamOrder, WB_DELTA};

/// Joins two owned `WB(3, 2)` trees `left` and `right` around `(key, val)` in
/// `O(|log(w(L)/w(R))| + 1)` time iteratively with Perceus spine reuse.
pub(crate) fn join_owned<K, V, M>(
    left: OptNode<K, V, M>,
    key: K,
    val: V,
    right: OptNode<K, V, M>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<NodePtr<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    let lw = node_size(left) + 1;
    let rw = node_size(right) + 1;
    if lw > WB_DELTA * rw
        && let Some(l_ptr) = left
    {
        return join_heavy_side(l_ptr, key, val, right, rw, true, budget);
    }
    if rw > WB_DELTA * lw
        && let Some(r_ptr) = right
    {
        return join_heavy_side(r_ptr, key, val, left, lw, false, budget);
    }
    alloc_node(key, val, left, right, budget)
}

fn join_heavy_side<K, V, M>(
    heavy_ptr: NodePtr<K, V, M>,
    key: K,
    val: V,
    light: OptNode<K, V, M>,
    light_w: u64,
    heavy_is_left: bool,
    budget: &mut Option<&mut PamBudget>,
) -> Result<NodePtr<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    let mut spine = [heavy_ptr; MAX_WB_DEPTH];
    let (depth, unique_prefix, cur) =
        descend_join_spine(heavy_ptr, light_w, heavy_is_left, &mut spine);
    let bottom_inner = detach_or_retain_inner(&spine[..depth], unique_prefix, cur, heavy_is_left);
    let (nl, nr) = if heavy_is_left {
        (bottom_inner, light)
    } else {
        (light, bottom_inner)
    };
    let mut acc = match alloc_node(key, val, nl, nr, budget) {
        Ok(p) => p,
        Err(err) => {
            release_opt(Some(heavy_ptr), budget);
            return Err(err);
        }
    };
    let mut d = depth;
    while d > unique_prefix {
        d -= 1;
        acc = match rebuild_join_cow_step(spine[d], acc, heavy_is_left, budget) {
            Ok(p) => p,
            Err(err) => {
                release_opt(Some(heavy_ptr), budget);
                return Err(err);
            }
        };
    }
    if unique_prefix == 0 {
        release_opt(Some(heavy_ptr), budget);
        return Ok(acc);
    }
    if unique_prefix < depth {
        let p = node_mut(spine[unique_prefix - 1]);
        let old = if heavy_is_left {
            p.right.take()
        } else {
            p.left.take()
        };
        release_opt(old, budget);
    }
    rebuild_join_unique_prefix(
        heavy_ptr,
        &spine[..unique_prefix],
        acc,
        heavy_is_left,
        budget,
    )
}

fn descend_join_spine<K, V, M: AugMonoid<K, V>>(
    heavy_ptr: NodePtr<K, V, M>,
    light_w: u64,
    heavy_is_left: bool,
    spine: &mut [NodePtr<K, V, M>; MAX_WB_DEPTH],
) -> (usize, usize, OptNode<K, V, M>) {
    let mut depth = 0usize;
    let mut unique_prefix = 0usize;
    let mut still_unique = true;
    let mut cur = Some(heavy_ptr);
    while let Some(ptr) = cur {
        let n = node_ref(ptr);
        if n.size < WB_DELTA * light_w {
            break;
        }
        if still_unique {
            if is_unique_ptr(ptr) {
                unique_prefix += 1;
            } else {
                still_unique = false;
            }
        }
        spine[depth] = ptr;
        depth += 1;
        cur = if heavy_is_left { n.right } else { n.left };
    }
    (depth, unique_prefix, cur)
}

fn detach_or_retain_inner<K, V, M: AugMonoid<K, V>>(
    spine: &[NodePtr<K, V, M>],
    unique_prefix: usize,
    cur: OptNode<K, V, M>,
    heavy_is_left: bool,
) -> OptNode<K, V, M> {
    if unique_prefix == spine.len() {
        let last = node_mut(spine[spine.len() - 1]);
        if heavy_is_left {
            last.right = None;
        } else {
            last.left = None;
        }
        return cur;
    }
    retain_live_opt(cur)
}

fn rebuild_join_cow_step<K, V, M>(
    ptr: NodePtr<K, V, M>,
    acc: NodePtr<K, V, M>,
    heavy_is_left: bool,
    budget: &mut Option<&mut PamBudget>,
) -> Result<NodePtr<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    let (k, v, sibling) = {
        let n = node_ref(ptr);
        let sib = if heavy_is_left { n.left } else { n.right };
        (n.key.clone(), n.val.clone(), sib)
    };
    let sib = retain_live_opt(sibling);
    let (l, r) = if heavy_is_left {
        (sib, Some(acc))
    } else {
        (Some(acc), sib)
    };
    let built = alloc_node(k, v, l, r, budget)?;
    wb_balance_owned(built, budget)
}

fn rebuild_join_unique_prefix<K, V, M>(
    root_ptr: NodePtr<K, V, M>,
    spine: &[NodePtr<K, V, M>],
    mut acc: NodePtr<K, V, M>,
    heavy_is_left: bool,
    budget: &mut Option<&mut PamBudget>,
) -> Result<NodePtr<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    let mut d = spine.len();
    while d > 0 {
        d -= 1;
        let ptr = spine[d];
        if d > 0 {
            let parent = node_mut(spine[d - 1]);
            if heavy_is_left {
                parent.right = None;
            } else {
                parent.left = None;
            }
        }
        {
            let n = node_mut(ptr);
            if heavy_is_left {
                n.right = Some(acc);
            } else {
                n.left = Some(acc);
            }
        }
        refresh_node(ptr);
        record_reuse_opt(budget);
        acc = match wb_balance_owned(ptr, budget) {
            Ok(p) => p,
            Err(err) => {
                if d > 0 {
                    release_opt(Some(root_ptr), budget);
                }
                return Err(err);
            }
        };
    }
    Ok(acc)
}

pub(crate) type PopMinResult<K, V, M> = (K, V, OptNode<K, V, M>);

/// Removes and returns `(min_key, min_val, remaining_tree)` from an owned non-empty
/// tree `root_ptr`, reusing uniquely owned spine nodes with zero allocations.
pub(crate) fn pop_min_owned<K, V, M>(
    root_ptr: NodePtr<K, V, M>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<PopMinResult<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    let mut spine = [root_ptr; MAX_WB_DEPTH];
    let mut depth = 0usize;
    let mut unique_prefix = 0usize;
    let mut still_unique = true;
    let mut cur = root_ptr;
    while let Some(left_ptr) = node_ref(cur).left {
        if still_unique {
            if is_unique_ptr(cur) {
                unique_prefix += 1;
            } else {
                still_unique = false;
            }
        }
        spine[depth] = cur;
        depth += 1;
        cur = left_ptr;
    }
    let min_unique = still_unique && is_unique_ptr(cur);
    let (min_k, min_v, child) = if min_unique {
        if depth > 0 {
            node_mut(spine[depth - 1]).left = None;
        }
        let u = unpack_unique_node(cur, budget);
        (u.key, u.val, u.right)
    } else {
        let (k, v, r) = {
            let n = node_ref(cur);
            (n.key.clone(), n.val.clone(), n.right)
        };
        (k, v, retain_live_opt(r))
    };
    let rest = rebuild_pop_min_spine(
        root_ptr,
        &spine[..depth],
        unique_prefix,
        min_unique,
        child,
        budget,
    )?;
    Ok((min_k, min_v, rest))
}

fn rebuild_pop_min_spine<K, V, M>(
    root_ptr: NodePtr<K, V, M>,
    spine: &[NodePtr<K, V, M>],
    unique_prefix: usize,
    min_unique: bool,
    mut child: OptNode<K, V, M>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<OptNode<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    let mut d = spine.len();
    while d > unique_prefix {
        d -= 1;
        let ptr = spine[d];
        let (k, v, right) = {
            let n = node_ref(ptr);
            (n.key.clone(), n.val.clone(), n.right)
        };
        let right = retain_live_opt(right);
        let built = match alloc_node(k, v, child, right, budget)
            .and_then(|p| wb_balance_owned(p, budget))
        {
            Ok(p) => p,
            Err(err) => {
                release_opt(Some(root_ptr), budget);
                return Err(err);
            }
        };
        child = Some(built);
    }
    if unique_prefix == 0 {
        if !min_unique {
            release_opt(Some(root_ptr), budget);
        }
        return Ok(child);
    }
    if !min_unique {
        let old_shared = node_mut(spine[unique_prefix - 1]).left.take();
        release_opt(old_shared, budget);
    }
    let mut u = unique_prefix;
    while u > 0 {
        u -= 1;
        let ptr = spine[u];
        if u > 0 {
            node_mut(spine[u - 1]).left = None;
        }
        node_mut(ptr).left = child;
        refresh_node(ptr);
        record_reuse_opt(budget);
        child = match wb_balance_owned(ptr, budget) {
            Ok(p) => Some(p),
            Err(err) => {
                if u > 0 {
                    release_opt(Some(root_ptr), budget);
                }
                return Err(err);
            }
        };
    }
    Ok(child)
}

/// Joins two owned `WB(3, 2)` trees with `keys(left) < keys(right)` without a pivot.
pub(crate) fn join2_owned<K, V, M>(
    left: OptNode<K, V, M>,
    right: OptNode<K, V, M>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<OptNode<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    if left.is_none() {
        return Ok(right);
    }
    let Some(r_ptr) = right else {
        return Ok(left);
    };
    let (k, v, rest_right) = match pop_min_owned(r_ptr, budget) {
        Ok(parts) => parts,
        Err(err) => {
            release_opt(left, budget);
            return Err(err);
        }
    };
    join_owned(left, k, v, rest_right, budget).map(Some)
}

/// Verifies `keys(left) < pivot < keys(right)` (or `keys(left) < keys(right)` when
/// `pivot` is `None`) in `O(log n)` time before a public safe `join`/`join2`.
pub(crate) fn check_join_order<K, V, M: AugMonoid<K, V>, O: PamOrder<K>>(
    left: OptNode<K, V, M>,
    pivot: Option<&K>,
    right: OptNode<K, V, M>,
    ord: &O,
) -> Result<(), PamError> {
    let (l_max, r_min) = (max_key_ref(left), min_key_ref(right));
    if let Some(k) = pivot {
        if let Some(l) = l_max
            && ord.cmp_keys(l, k)? != Ordering::Less
        {
            return Err(PamError::UnsortedInput);
        }
        if let Some(r) = r_min
            && ord.cmp_keys(k, r)? != Ordering::Less
        {
            return Err(PamError::UnsortedInput);
        }
    } else if let (Some(l), Some(r)) = (l_max, r_min)
        && ord.cmp_keys(l, r)? != Ordering::Less
    {
        return Err(PamError::UnsortedInput);
    }
    Ok(())
}
