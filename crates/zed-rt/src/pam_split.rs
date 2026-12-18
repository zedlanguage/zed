//! Iterative `WB(3, 2)` `split` (borrowed & Perceus-owned) and zero-allocation
//! `O(log n)` `range_summary` / `prefix_summary` queries.

use std::cmp::Ordering;

use crate::pam_join::join_owned;
use crate::pam_monoid::AugMonoid;
use crate::pam_node::{
    NodePtr, OptNode, PamBody, is_unique_ptr, node_ref, node_summary_ref, release_opt,
    retain_live_opt, retain_live_ptr, unpack_unique_node,
};
use crate::pam_types::{MAX_WB_DEPTH, PamBudget, PamError, PamOrder};

pub(crate) type SplitResult<K, V, M> = (OptNode<K, V, M>, Option<V>, OptNode<K, V, M>);
pub(crate) type SplitKvResult<K, V, M> = (OptNode<K, V, M>, Option<(K, V)>, OptNode<K, V, M>);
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
    let (l, kv, r) = split_kv_borrowed(root, ord, pivot, budget)?;
    Ok((l, kv.map(|(_, v)| v), r))
}

/// Splits a borrowed tree around `pivot`, preserving the stored `(K, V)` pair on a hit
/// and short-circuiting unchanged subtrees below the deepest cut without reallocating.
pub(crate) fn split_kv_borrowed<K, V, M>(
    root: OptNode<K, V, M>,
    ord: &dyn PamOrder<K>,
    pivot: &K,
    budget: &mut Option<&mut PamBudget>,
) -> Result<SplitKvResult<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    let Some(first) = root else {
        return Ok((None, None, None));
    };
    let (mut left_frames, mut right_frames) = ([first; MAX_WB_DEPTH], [first; MAX_WB_DEPTH]);
    let (mut left_len, mut right_len) = (0usize, 0usize);
    let (mut cur, mut found) = (Some(first), None);
    let (mut last_dir, mut run_len) = (None, 0usize);
    let (mut l_seed, mut r_seed) = loop {
        let Some(ptr) = cur else {
            break (None, None);
        };
        let n = node_ref(ptr);
        let dir = ord.cmp_keys(pivot, &n.key)?;
        match dir {
            Ordering::Equal => {
                let (left, right) = (n.left, n.right);
                found = Some((n.key.clone(), n.val.clone()));
                break (retain_live_opt(left), retain_live_opt(right));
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
        run_len = if last_dir == Some(dir) {
            run_len + 1
        } else {
            1
        };
        last_dir = Some(dir);
    };
    if found.is_none()
        && let Some(whole) = short_circuit_missed_split(
            first,
            &left_frames,
            &mut left_len,
            &right_frames,
            &mut right_len,
            last_dir,
            run_len,
            &mut l_seed,
            &mut r_seed,
        )
    {
        return Ok(whole);
    }
    let (l_out, r_out) = rejoin_borrowed_pair(
        &left_frames[..left_len],
        &right_frames[..right_len],
        l_seed,
        r_seed,
        budget,
    )?;
    Ok((l_out, found, r_out))
}

struct OwnedSplitGuard<'a, 'b, K, V, M: AugMonoid<K, V>> {
    cur: OptNode<K, V, M>,
    l_acc: OptNode<K, V, M>,
    r_acc: OptNode<K, V, M>,
    left: Vec<OwnedSplitFrame<K, V, M>>,
    right: Vec<OwnedSplitFrame<K, V, M>>,
    budget: &'a mut Option<&'b mut PamBudget>,
}

impl<K, V, M: AugMonoid<K, V>> Drop for OwnedSplitGuard<'_, '_, K, V, M> {
    fn drop(&mut self) {
        release_opt(self.cur.take(), self.budget);
        release_opt(self.l_acc.take(), self.budget);
        release_opt(self.r_acc.take(), self.budget);
        for (_, _, node) in std::mem::take(&mut self.left) {
            release_opt(node, self.budget);
        }
        for (_, _, node) in std::mem::take(&mut self.right) {
            release_opt(node, self.budget);
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal split suffix short-circuit trims unchanged frames without reallocating"
)]
fn short_circuit_missed_split<K, V, M: AugMonoid<K, V>>(
    first: NodePtr<K, V, M>,
    left_frames: &[NodePtr<K, V, M>; MAX_WB_DEPTH],
    left_len: &mut usize,
    right_frames: &[NodePtr<K, V, M>; MAX_WB_DEPTH],
    right_len: &mut usize,
    last_dir: Option<Ordering>,
    run_len: usize,
    l_seed: &mut OptNode<K, V, M>,
    r_seed: &mut OptNode<K, V, M>,
) -> Option<SplitKvResult<K, V, M>> {
    if *left_len == 0 {
        return Some((None, None, Some(retain_live_ptr(first))));
    }
    if *right_len == 0 {
        return Some((Some(retain_live_ptr(first)), None, None));
    }
    if last_dir == Some(Ordering::Greater) && run_len > 0 {
        let intact = left_frames[*left_len - run_len];
        *left_len -= run_len;
        *l_seed = Some(retain_live_ptr(intact));
    } else if last_dir == Some(Ordering::Less) && run_len > 0 {
        let intact = right_frames[*right_len - run_len];
        *right_len -= run_len;
        *r_seed = Some(retain_live_ptr(intact));
    }
    None
}

struct RejoinGuard<'a, 'b, K, V, M: AugMonoid<K, V>> {
    l_acc: OptNode<K, V, M>,
    r_acc: OptNode<K, V, M>,
    budget: &'a mut Option<&'b mut PamBudget>,
}

impl<K, V, M: AugMonoid<K, V>> Drop for RejoinGuard<'_, '_, K, V, M> {
    fn drop(&mut self) {
        release_opt(self.l_acc.take(), self.budget);
        release_opt(self.r_acc.take(), self.budget);
    }
}

fn rejoin_borrowed_pair<K, V, M>(
    left_frames: &[NodePtr<K, V, M>],
    right_frames: &[NodePtr<K, V, M>],
    l_seed: OptNode<K, V, M>,
    r_seed: OptNode<K, V, M>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<NodePair<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    let mut guard = RejoinGuard {
        l_acc: l_seed,
        r_acc: r_seed,
        budget,
    };
    for &ptr in left_frames.iter().rev() {
        let (k, v, sib) = {
            let n = node_ref(ptr);
            (n.key.clone(), n.val.clone(), n.left)
        };
        let acc = guard.l_acc.take();
        guard.l_acc = Some(join_owned(retain_live_opt(sib), k, v, acc, guard.budget)?);
    }
    for &ptr in right_frames.iter().rev() {
        let (k, v, sib) = {
            let n = node_ref(ptr);
            (n.key.clone(), n.val.clone(), n.right)
        };
        let acc = guard.r_acc.take();
        guard.r_acc = Some(join_owned(acc, k, v, retain_live_opt(sib), guard.budget)?);
    }
    Ok((guard.l_acc.take(), guard.r_acc.take()))
}

/// Splits an owned tree around `pivot`, moving unique-prefix entries out without
/// cloning `K` or `V` and delegating any shared suffix to [`split_kv_borrowed`].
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
    let (l, kv, r) = split_kv_owned(root, ord, pivot, budget)?;
    Ok((l, kv.map(|(_, v)| v), r))
}

/// Splits an owned tree around `pivot`, preserving the stored `(K, V)` pair on a hit.
pub(crate) fn split_kv_owned<K, V, M>(
    root: OptNode<K, V, M>,
    ord: &dyn PamOrder<K>,
    pivot: &K,
    budget: &mut Option<&mut PamBudget>,
) -> Result<SplitKvResult<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    let Some(first) = root else {
        return Ok((None, None, None));
    };
    let mut guard = OwnedSplitGuard {
        cur: Some(first),
        l_acc: None,
        r_acc: None,
        left: Vec::new(),
        right: Vec::new(),
        budget,
    };
    let found = loop {
        let Some(ptr) = guard.cur else {
            break None;
        };
        if !is_unique_ptr(ptr) {
            let (l_sub, kv, r_sub) = split_kv_borrowed(Some(ptr), ord, pivot, guard.budget)?;
            release_opt(guard.cur.take(), guard.budget);
            guard.l_acc = l_sub;
            guard.r_acc = r_sub;
            break kv;
        }
        let cmp = ord.cmp_keys(pivot, &node_ref(ptr).key)?;
        let _ = guard.cur.take();
        let u = unpack_unique_node(ptr, guard.budget);
        match cmp {
            Ordering::Equal => {
                guard.l_acc = u.left;
                guard.r_acc = u.right;
                break Some((u.key, u.val));
            }
            Ordering::Less => {
                guard.right.push((u.key, u.val, u.right));
                guard.cur = u.left;
            }
            Ordering::Greater => {
                guard.left.push((u.key, u.val, u.left));
                guard.cur = u.right;
            }
        }
    };
    while let Some((k, v, sib)) = guard.left.pop() {
        let acc = guard.l_acc.take();
        guard.l_acc = Some(join_owned(sib, k, v, acc, guard.budget)?);
    }
    while let Some((k, v, sib)) = guard.right.pop() {
        let acc = guard.r_acc.take();
        guard.r_acc = Some(join_owned(acc, k, v, sib, guard.budget)?);
    }
    Ok((guard.l_acc.take(), found, guard.r_acc.take()))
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
#[inline]
pub(crate) fn range_summary_raw<K, V, M, O>(
    root: OptNode<K, V, M>,
    ord: &O,
    lo: &K,
    hi: &K,
) -> Result<M::Summary, PamError>
where
    M: AugMonoid<K, V>,
    O: PamOrder<K> + ?Sized,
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
    let (lca_left, lca_right) = (lca_n.left, lca_n.right);
    let left_acc = suffix_from_lo(lca_left, ord, lo)?;
    let mid = M::from_entry(&lca_n.key, &lca_n.val);
    let right_acc = prefix_to_hi(lca_right, ord, hi)?;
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
#[inline]
pub(crate) fn prefix_summary_raw<K, V, M, O>(
    root: OptNode<K, V, M>,
    ord: &O,
    hi: &K,
) -> Result<M::Summary, PamError>
where
    M: AugMonoid<K, V>,
    O: PamOrder<K> + ?Sized,
{
    Ok(prefix_to_hi(root, ord, hi)?.unwrap_or_else(M::identity))
}

#[inline]
fn suffix_from_lo<K, V, M, O>(
    mut cur: OptNode<K, V, M>,
    ord: &O,
    lo: &K,
) -> Result<Option<M::Summary>, PamError>
where
    M: AugMonoid<K, V>,
    O: PamOrder<K> + ?Sized,
{
    let mut acc: Option<M::Summary> = None;
    while let Some(ptr) = cur {
        let n = node_ref(ptr);
        let (left, right) = (n.left, n.right);
        match ord.cmp_keys(&n.key, lo)? {
            Ordering::Less => cur = right,
            Ordering::Equal => {
                let piece = entry_with_right::<K, V, M>(n);
                acc = combine_opt_left::<K, V, M>(piece, acc);
                break;
            }
            Ordering::Greater => {
                let piece = entry_with_right::<K, V, M>(n);
                acc = combine_opt_left::<K, V, M>(piece, acc);
                cur = left;
            }
        }
    }
    Ok(acc)
}

#[inline]
fn prefix_to_hi<K, V, M, O>(
    mut cur: OptNode<K, V, M>,
    ord: &O,
    hi: &K,
) -> Result<Option<M::Summary>, PamError>
where
    M: AugMonoid<K, V>,
    O: PamOrder<K> + ?Sized,
{
    let mut acc: Option<M::Summary> = None;
    while let Some(ptr) = cur {
        let n = node_ref(ptr);
        let (left, right) = (n.left, n.right);
        match ord.cmp_keys(&n.key, hi)? {
            Ordering::Greater => cur = left,
            Ordering::Equal => {
                let piece = left_with_entry::<K, V, M>(n);
                acc = combine_opt_right::<K, V, M>(acc, piece);
                break;
            }
            Ordering::Less => {
                let piece = left_with_entry::<K, V, M>(n);
                acc = combine_opt_right::<K, V, M>(acc, piece);
                cur = right;
            }
        }
    }
    Ok(acc)
}

#[inline]
fn entry_with_right<K, V, M: AugMonoid<K, V>>(n: &PamBody<K, V, M>) -> M::Summary {
    let right = n.right;
    let mid = M::from_entry(&n.key, &n.val);
    match node_summary_ref(right) {
        Some(r) => M::combine(&mid, r),
        None => mid,
    }
}

#[inline]
fn left_with_entry<K, V, M: AugMonoid<K, V>>(n: &PamBody<K, V, M>) -> M::Summary {
    let left = n.left;
    let mid = M::from_entry(&n.key, &n.val);
    match node_summary_ref(left) {
        Some(l) => M::combine(l, &mid),
        None => mid,
    }
}
