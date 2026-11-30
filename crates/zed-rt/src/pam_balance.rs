//! Weight-balanced (`WB(3, 2)`) single and double rotations with Perceus
//! `rc == 1` in-place reuse and OOM-safe copy-on-write fallback.

use crate::pam_monoid::AugMonoid;
use crate::pam_node::{
    NodePtr, alloc_node, is_unique_ptr, node_mut, node_ref, node_size, record_reuse_opt,
    refresh_node, release_opt, retain_live_opt,
};
use crate::pam_types::{PamBudget, PamError, WB_DELTA, WB_GAMMA};

/// Rebalances an exclusively owned (`rc == 1`) `PamNode` whose children differ
/// from `WB(3, 2)` balance by at most one join/insert/remove step.
///
/// Reuses uniquely owned (`rc == 1`) children in place with zero allocations.
pub(crate) fn wb_balance_owned<K, V, M>(
    ptr: NodePtr<K, V, M>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<NodePtr<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    let (left, right) = {
        let n = node_ref(ptr);
        (n.left, n.right)
    };
    let lw = node_size(left) + 1;
    let rw = node_size(right) + 1;
    if lw > WB_DELTA * rw
        && let Some(mut l_ptr) = left
    {
        let (ll_w, lr_w) = child_weights(l_ptr);
        if lr_w >= WB_GAMMA * ll_w
            && let Some(lr_ptr) = node_ref(l_ptr).right
        {
            node_mut(ptr).left = None;
            l_ptr = match rotate_left_owned(l_ptr, lr_ptr, budget) {
                Ok(p) => p,
                Err(err) => {
                    release_opt(Some(ptr), budget);
                    return Err(err);
                }
            };
            node_mut(ptr).left = Some(l_ptr);
            refresh_node(ptr);
        }
        return rotate_right_owned(ptr, l_ptr, budget);
    }
    if rw > WB_DELTA * lw
        && let Some(mut r_ptr) = right
    {
        let (rl_w, rr_w) = child_weights(r_ptr);
        if rl_w >= WB_GAMMA * rr_w
            && let Some(rl_ptr) = node_ref(r_ptr).left
        {
            node_mut(ptr).right = None;
            r_ptr = match rotate_right_owned(r_ptr, rl_ptr, budget) {
                Ok(p) => p,
                Err(err) => {
                    release_opt(Some(ptr), budget);
                    return Err(err);
                }
            };
            node_mut(ptr).right = Some(r_ptr);
            refresh_node(ptr);
        }
        return rotate_left_owned(ptr, r_ptr, budget);
    }
    Ok(ptr)
}

#[inline]
fn child_weights<K, V, M: AugMonoid<K, V>>(ptr: NodePtr<K, V, M>) -> (u64, u64) {
    let n = node_ref(ptr);
    (node_size(n.left) + 1, node_size(n.right) + 1)
}

fn rotate_right_owned<K, V, M>(
    y_ptr: NodePtr<K, V, M>,
    x_ptr: NodePtr<K, V, M>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<NodePtr<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    if is_unique_ptr(y_ptr) && is_unique_ptr(x_ptr) {
        let xr = node_ref(x_ptr).right;
        node_mut(y_ptr).left = xr;
        refresh_node(y_ptr);
        node_mut(x_ptr).right = Some(y_ptr);
        refresh_node(x_ptr);
        record_reuse_opt(budget);
        return Ok(x_ptr);
    }
    let (x_key, x_val, xl, xr) = {
        let xb = node_ref(x_ptr);
        (xb.key.clone(), xb.val.clone(), xb.left, xb.right)
    };
    let xl = retain_live_opt(xl);
    let xr = retain_live_opt(xr);
    let new_y = if is_unique_ptr(y_ptr) {
        node_mut(y_ptr).left = xr;
        refresh_node(y_ptr);
        record_reuse_opt(budget);
        y_ptr
    } else {
        let (yk, yv, yr) = {
            let yb = node_ref(y_ptr);
            (yb.key.clone(), yb.val.clone(), yb.right)
        };
        let yr = retain_live_opt(yr);
        match alloc_node(yk, yv, xr, yr, budget) {
            Ok(p) => p,
            Err(err) => {
                release_opt(xl, budget);
                release_opt(Some(y_ptr), budget);
                return Err(err);
            }
        }
    };
    let res = alloc_node(x_key, x_val, xl, Some(new_y), budget);
    if new_y == y_ptr {
        release_opt(Some(x_ptr), budget);
    } else {
        release_opt(Some(y_ptr), budget);
    }
    res
}

fn rotate_left_owned<K, V, M>(
    x_ptr: NodePtr<K, V, M>,
    y_ptr: NodePtr<K, V, M>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<NodePtr<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    if is_unique_ptr(x_ptr) && is_unique_ptr(y_ptr) {
        let yl = node_ref(y_ptr).left;
        node_mut(x_ptr).right = yl;
        refresh_node(x_ptr);
        node_mut(y_ptr).left = Some(x_ptr);
        refresh_node(y_ptr);
        record_reuse_opt(budget);
        return Ok(y_ptr);
    }
    let (y_key, y_val, yl, yr) = {
        let yb = node_ref(y_ptr);
        (yb.key.clone(), yb.val.clone(), yb.left, yb.right)
    };
    let yl = retain_live_opt(yl);
    let yr = retain_live_opt(yr);
    let new_x = if is_unique_ptr(x_ptr) {
        node_mut(x_ptr).right = yl;
        refresh_node(x_ptr);
        record_reuse_opt(budget);
        x_ptr
    } else {
        let (xk, xv, xl) = {
            let xb = node_ref(x_ptr);
            (xb.key.clone(), xb.val.clone(), xb.left)
        };
        let xl = retain_live_opt(xl);
        match alloc_node(xk, xv, xl, yl, budget) {
            Ok(p) => p,
            Err(err) => {
                release_opt(yr, budget);
                release_opt(Some(x_ptr), budget);
                return Err(err);
            }
        }
    };
    let res = alloc_node(y_key, y_val, Some(new_x), yr, budget);
    if new_x == x_ptr {
        release_opt(Some(y_ptr), budget);
    } else {
        release_opt(Some(x_ptr), budget);
    }
    res
}
