//! Iterative `WB(3, 2)` `split` (borrowed & Perceus-owned) and zero-allocation
//! `O(log n)` `range_summary` / `prefix_summary` queries.

use std::cmp::Ordering;

use crate::pam_join::join_owned;
use crate::pam_monoid::AugMonoid;
use crate::pam_node::{
    NodePtr, OptNode, is_unique_ptr, node_ref, node_summary_ref, release_opt, retain_live_opt,
    unpack_unique_node,
};
use crate::pam_types::{MAX_WB_DEPTH, PamBudget, PamError, PamOrder};

pub(crate) type SplitResult<K, V, M> = (OptNode<K, V, M>, Option<V>, OptNode<K, V, M>);
type OwnedSplitFrame<K, V, M> = (K, V, OptNode<K, V, M>);
type NodePair<K, V, M> = (OptNode<K, V, M>, OptNode<K, V, M>);

/// Splits a borrowed tree around `pivot`, returning owned `(less, Option<val>, greater)`.
pub(crate) fn split_borrowed<K, V, M>(
    root: OptNode<K, V, M>,
    ord: &dyn PamOrder<K>,
    pivot: &K,
    budget: &mut Option<&mut PamBudget>,
) -> Result<SplitResult<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    let Some(first) = root else {
        return Ok((None, None, None));
    };
    let mut left_frames = [first; MAX_WB_DEPTH];
    let mut left_len = 0usize;
    let mut right_frames = [first; MAX_WB_DEPTH];
    let mut right_len = 0usize;
    let mut cur = Some(first);
    let mut found: Option<V> = None;
    let (l_seed, r_seed) = loop {
        let Some(ptr) = cur else {
            break (None, None);
        };
        let n = node_ref(ptr);
        match ord.cmp_keys(pivot, &n.key)? {
            Ordering::Equal => {
                let l = retain_live_opt(n.left);
                let r = retain_live_opt(n.right);
                found = Some(n.val.clone());
                break (l, r);
            }
            Ordering::Less => {
                right_frames[right_len] = ptr;
                right_len += 1;
                cur = n.left;
            }
            Ordering::Greater => {
                left_frames[left_len] = ptr;
                left_len += 1;
                cur = n.right;
            }
        }
    };
    let l_out = match rejoin_borrowed_side(&left_frames[..left_len], l_seed, true, budget) {
        Ok(t) => t,
        Err(err) => {
            release_opt(r_seed, budget);
            return Err(err);
        }
    };
    let r_out = match rejoin_borrowed_side(&right_frames[..right_len], r_seed, false, budget) {
        Ok(t) => t,
        Err(err) => {
            release_opt(l_out, budget);
            return Err(err);
        }
    };
    Ok((l_out, found, r_out))
}

fn rejoin_borrowed_side<K, V, M>(
    frames: &[NodePtr<K, V, M>],
    mut acc: OptNode<K, V, M>,
    sibling_on_left: bool,
    budget: &mut Option<&mut PamBudget>,
) -> Result<OptNode<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    for &ptr in frames.iter().rev() {
        let (k, v, sib) = {
            let n = node_ref(ptr);
            let s = if sibling_on_left { n.left } else { n.right };
            (n.key.clone(), n.val.clone(), s)
        };
        let sib = retain_live_opt(sib);
        let (l, r) = if sibling_on_left {
            (sib, acc)
        } else {
            (acc, sib)
        };
        acc = Some(join_owned(l, k, v, r, budget)?);
    }
    Ok(acc)
}

/// Splits an owned tree around `pivot`, moving unique-prefix entries out without
/// cloning `K` or `V` and delegating any shared suffix to [`split_borrowed`].
pub(crate) fn split_owned<K, V, M>(
    root: OptNode<K, V, M>,
    ord: &dyn PamOrder<K>,
    pivot: &K,
    budget: &mut Option<&mut PamBudget>,
) -> Result<SplitResult<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    let Some(first) = root else {
        return Ok((None, None, None));
    };
    if !is_unique_ptr(first) {
        let res = split_borrowed(Some(first), ord, pivot, budget);
        release_opt(Some(first), budget);
        return res;
    }
    let mut left_owned: Vec<OwnedSplitFrame<K, V, M>> = Vec::new();
    let mut right_owned: Vec<OwnedSplitFrame<K, V, M>> = Vec::new();
    let mut cur = Some(first);
    let (l_seed, found, r_seed) = loop {
        let Some(ptr) = cur else {
            break (None, None, None);
        };
        if !is_unique_ptr(ptr) {
            let sub = split_borrowed(Some(ptr), ord, pivot, budget);
            release_opt(Some(ptr), budget);
            match sub {
                Ok(parts) => break parts,
                Err(err) => {
                    drain_owned_split_frames(left_owned, right_owned, budget);
                    return Err(err);
                }
            }
        }
        let cmp = match ord.cmp_keys(pivot, &node_ref(ptr).key) {
            Ok(c) => c,
            Err(err) => {
                release_opt(Some(ptr), budget);
                drain_owned_split_frames(left_owned, right_owned, budget);
                return Err(err);
            }
        };
        let u = unpack_unique_node(ptr, budget);
        match cmp {
            Ordering::Equal => break (u.left, Some(u.val), u.right),
            Ordering::Less => {
                right_owned.push((u.key, u.val, u.right));
                cur = u.left;
            }
            Ordering::Greater => {
                left_owned.push((u.key, u.val, u.left));
                cur = u.right;
            }
        }
    };
    let (l_out, r_out) =
        rejoin_owned_split_frames(left_owned, right_owned, l_seed, r_seed, budget)?;
    Ok((l_out, found, r_out))
}

fn rejoin_owned_split_frames<K, V, M>(
    mut left_owned: Vec<OwnedSplitFrame<K, V, M>>,
    mut right_owned: Vec<OwnedSplitFrame<K, V, M>>,
    mut l_acc: OptNode<K, V, M>,
    mut r_acc: OptNode<K, V, M>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<NodePair<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    while let Some((k, v, sib)) = left_owned.pop() {
        match join_owned(sib, k, v, l_acc, budget) {
            Ok(p) => l_acc = Some(p),
            Err(err) => {
                release_opt(r_acc, budget);
                drain_owned_split_frames(left_owned, right_owned, budget);
                return Err(err);
            }
        }
    }
    while let Some((k, v, sib)) = right_owned.pop() {
        match join_owned(r_acc, k, v, sib, budget) {
            Ok(p) => r_acc = Some(p),
            Err(err) => {
                release_opt(l_acc, budget);
                drain_owned_split_frames(left_owned, right_owned, budget);
                return Err(err);
            }
        }
    }
    Ok((l_acc, r_acc))
}

fn drain_owned_split_frames<K, V, M: AugMonoid<K, V>>(
    left: Vec<(K, V, OptNode<K, V, M>)>,
    right: Vec<(K, V, OptNode<K, V, M>)>,
    budget: &mut Option<&mut PamBudget>,
) {
    for (_, _, node) in left {
        release_opt(node, budget);
    }
    for (_, _, node) in right {
        release_opt(node, budget);
    }
}

#[inline]
fn combine_opt_left<K, V, M: AugMonoid<K, V>>(
    prefix: M::Summary,
    acc: Option<M::Summary>,
) -> Option<M::Summary> {
    Some(match acc {
        Some(prev) => M::combine(&prefix, &prev),
        None => prefix,
    })
}

#[inline]
fn combine_opt_right<K, V, M: AugMonoid<K, V>>(
    acc: Option<M::Summary>,
    suffix: M::Summary,
) -> Option<M::Summary> {
    Some(match acc {
        Some(prev) => M::combine(&prev, &suffix),
        None => suffix,
    })
}

/// Computes the exact associative monoid summary over all entries with
/// `lo <= key <= hi` in `O(log n)` time and **zero heap allocations**.
///
/// Preserves strict left-to-right combination order for non-commutative monoids.
pub(crate) fn range_summary_raw<K, V, M>(
    root: OptNode<K, V, M>,
    ord: &dyn PamOrder<K>,
    lo: &K,
    hi: &K,
) -> Result<M::Summary, PamError>
where
    M: AugMonoid<K, V>,
{
    if ord.cmp_keys(lo, hi)? == Ordering::Greater {
        return Ok(M::identity());
    }
    let mut cur = root;
    let lca = loop {
        let Some(ptr) = cur else {
            return Ok(M::identity());
        };
        let n = node_ref(ptr);
        if ord.cmp_keys(&n.key, lo)? == Ordering::Less {
            cur = n.right;
        } else if ord.cmp_keys(&n.key, hi)? == Ordering::Greater {
            cur = n.left;
        } else {
            break ptr;
        }
    };
    let lca_n = node_ref(lca);
    let left_acc = suffix_from_lo(lca_n.left, ord, lo)?;
    let mid = M::from_entry(&lca_n.key, &lca_n.val);
    let right_acc = prefix_to_hi(lca_n.right, ord, hi)?;
    let with_left = match left_acc {
        Some(l) => M::combine(&l, &mid),
        None => mid,
    };
    Ok(match right_acc {
        Some(r) => M::combine(&with_left, &r),
        None => with_left,
    })
}

/// Computes the exact associative monoid summary over all entries with
/// `key <= hi` in `O(log n)` time and **zero heap allocations**.
pub(crate) fn prefix_summary_raw<K, V, M>(
    root: OptNode<K, V, M>,
    ord: &dyn PamOrder<K>,
    hi: &K,
) -> Result<M::Summary, PamError>
where
    M: AugMonoid<K, V>,
{
    Ok(prefix_to_hi(root, ord, hi)?.unwrap_or_else(M::identity))
}

fn suffix_from_lo<K, V, M>(
    mut cur: OptNode<K, V, M>,
    ord: &dyn PamOrder<K>,
    lo: &K,
) -> Result<Option<M::Summary>, PamError>
where
    M: AugMonoid<K, V>,
{
    let mut acc: Option<M::Summary> = None;
    while let Some(ptr) = cur {
        let n = node_ref(ptr);
        match ord.cmp_keys(&n.key, lo)? {
            Ordering::Less => cur = n.right,
            Ordering::Equal => {
                let piece = entry_with_right::<K, V, M>(n);
                acc = combine_opt_left::<K, V, M>(piece, acc);
                break;
            }
            Ordering::Greater => {
                let piece = entry_with_right::<K, V, M>(n);
                acc = combine_opt_left::<K, V, M>(piece, acc);
                cur = n.left;
            }
        }
    }
    Ok(acc)
}

fn prefix_to_hi<K, V, M>(
    mut cur: OptNode<K, V, M>,
    ord: &dyn PamOrder<K>,
    hi: &K,
) -> Result<Option<M::Summary>, PamError>
where
    M: AugMonoid<K, V>,
{
    let mut acc: Option<M::Summary> = None;
    while let Some(ptr) = cur {
        let n = node_ref(ptr);
        match ord.cmp_keys(&n.key, hi)? {
            Ordering::Greater => cur = n.left,
            Ordering::Equal => {
                let piece = left_with_entry::<K, V, M>(n);
                acc = combine_opt_right::<K, V, M>(acc, piece);
                break;
            }
            Ordering::Less => {
                let piece = left_with_entry::<K, V, M>(n);
                acc = combine_opt_right::<K, V, M>(acc, piece);
                cur = n.right;
            }
        }
    }
    Ok(acc)
}

#[inline]
fn entry_with_right<K, V, M: AugMonoid<K, V>>(n: &crate::pam_node::PamNode<K, V, M>) -> M::Summary {
    let mid = M::from_entry(&n.key, &n.val);
    match node_summary_ref(n.right) {
        Some(r) => M::combine(&mid, r),
        None => mid,
    }
}

#[inline]
fn left_with_entry<K, V, M: AugMonoid<K, V>>(n: &crate::pam_node::PamNode<K, V, M>) -> M::Summary {
    let mid = M::from_entry(&n.key, &n.val);
    match node_summary_ref(n.left) {
        Some(l) => M::combine(l, &mid),
        None => mid,
    }
}
