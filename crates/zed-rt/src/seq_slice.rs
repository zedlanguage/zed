//! Low-level `O(log n)` iterative rank-split, prefix-take, and prefix-drop
//! primitives on `WB(3, 2)` PAM trees (borrowed structural sharing and owned
//! Perceus `rc == 1` spine reuse).

use crate::pam_join::join_owned;
use crate::pam_monoid::AugMonoid;
use crate::pam_node::{
    NodePtr, OptNode, is_unique_ptr, node_ref, node_size, release_opt, retain_live_opt,
    retain_live_ptr, unpack_unique_node,
};
use crate::pam_types::{MAX_WB_DEPTH, PamBudget, PamError};

type OwnedFrame<V, M> = (V, OptNode<(), V, M>);
pub(crate) type NodePair<V, M> = (OptNode<(), V, M>, OptNode<(), V, M>);

struct RankSplitGuard<'a, 'b, V, M: AugMonoid<(), V>> {
    cur: OptNode<(), V, M>,
    l_acc: OptNode<(), V, M>,
    r_acc: OptNode<(), V, M>,
    left: [Option<OwnedFrame<V, M>>; MAX_WB_DEPTH],
    left_len: usize,
    right: [Option<OwnedFrame<V, M>>; MAX_WB_DEPTH],
    right_len: usize,
    budget: &'a mut Option<&'b mut PamBudget>,
}

impl<V, M: AugMonoid<(), V>> Drop for RankSplitGuard<'_, '_, V, M> {
    fn drop(&mut self) {
        release_opt(self.cur.take(), self.budget);
        release_opt(self.l_acc.take(), self.budget);
        release_opt(self.r_acc.take(), self.budget);
        for slot in &mut self.left[..self.left_len] {
            if let Some((_, node)) = slot.take() {
                release_opt(node, self.budget);
            }
        }
        for slot in &mut self.right[..self.right_len] {
            if let Some((_, node)) = slot.take() {
                release_opt(node, self.budget);
            }
        }
    }
}

/// Splits a borrowed tree at `rank` (`0..rank`, `rank..len`) in `O(log n)` time.
pub(crate) fn split_at_rank_borrowed_raw<V, M>(
    root: OptNode<(), V, M>,
    rank: u64,
    budget: &mut Option<&mut PamBudget>,
) -> Result<NodePair<V, M>, PamError>
where
    V: Clone,
    M: AugMonoid<(), V>,
{
    let Some(first) = root else {
        return Ok((None, None));
    };
    let total = node_ref(first).size;
    if rank == 0 {
        return Ok((None, Some(retain_live_ptr(first))));
    }
    if rank >= total {
        return Ok((Some(retain_live_ptr(first)), None));
    }
    let (mut left_frames, mut right_frames) = ([first; MAX_WB_DEPTH], [first; MAX_WB_DEPTH]);
    let (mut left_len, mut right_len) = (0usize, 0usize);
    let (mut l_seed, mut r_seed) = (None, None);
    let (mut rem, mut cur) = (rank, Some(first));
    while let Some(ptr) = cur {
        if rem == 0 {
            r_seed = Some(retain_live_ptr(ptr));
            break;
        }
        let n = node_ref(ptr);
        if rem == n.size {
            l_seed = Some(retain_live_ptr(ptr));
            break;
        }
        let ls = node_size(n.left);
        if rem <= ls {
            right_frames[right_len] = ptr;
            right_len += 1;
            cur = n.left;
        } else {
            left_frames[left_len] = ptr;
            left_len += 1;
            rem -= ls + 1;
            cur = n.right;
        }
    }
    rejoin_borrowed_spines(
        &left_frames[..left_len],
        &right_frames[..right_len],
        l_seed,
        r_seed,
        budget,
    )
}

fn rejoin_borrowed_spines<V, M>(
    left_frames: &[NodePtr<(), V, M>],
    right_frames: &[NodePtr<(), V, M>],
    l_seed: OptNode<(), V, M>,
    r_seed: OptNode<(), V, M>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<NodePair<V, M>, PamError>
where
    V: Clone,
    M: AugMonoid<(), V>,
{
    let mut guard = RankSplitGuard {
        cur: None,
        l_acc: l_seed,
        r_acc: r_seed,
        left: [const { None }; MAX_WB_DEPTH],
        left_len: 0,
        right: [const { None }; MAX_WB_DEPTH],
        right_len: 0,
        budget,
    };
    for &ptr in left_frames.iter().rev() {
        let (val, left_sib) = {
            let n = node_ref(ptr);
            (n.val.clone(), n.left)
        };
        let acc = guard.l_acc.take();
        guard.l_acc = Some(join_owned(
            retain_live_opt(left_sib),
            (),
            val,
            acc,
            guard.budget,
        )?);
    }
    for &ptr in right_frames.iter().rev() {
        let (val, right_sib) = {
            let n = node_ref(ptr);
            (n.val.clone(), n.right)
        };
        let acc = guard.r_acc.take();
        guard.r_acc = Some(join_owned(
            acc,
            (),
            val,
            retain_live_opt(right_sib),
            guard.budget,
        )?);
    }
    Ok((guard.l_acc.take(), guard.r_acc.take()))
}

/// Splits an owned tree at `rank` in `O(log n)` time with Perceus `rc == 1` reuse.
pub(crate) fn split_at_rank_owned_raw<V, M>(
    root: OptNode<(), V, M>,
    rank: u64,
    budget: &mut Option<&mut PamBudget>,
) -> Result<NodePair<V, M>, PamError>
where
    V: Clone,
    M: AugMonoid<(), V>,
{
    let total = node_size(root);
    if rank == 0 {
        return Ok((None, root));
    }
    if rank >= total {
        return Ok((root, None));
    }
    let mut guard = RankSplitGuard {
        cur: root,
        l_acc: None,
        r_acc: None,
        left: [const { None }; MAX_WB_DEPTH],
        left_len: 0,
        right: [const { None }; MAX_WB_DEPTH],
        right_len: 0,
        budget,
    };
    let mut rem = rank;
    while let Some(ptr) = guard.cur {
        if rem == 0 {
            guard.r_acc = guard.cur.take();
            break;
        }
        if rem == node_ref(ptr).size {
            guard.l_acc = guard.cur.take();
            break;
        }
        if !is_unique_ptr(ptr) {
            let (l_sub, r_sub) = split_at_rank_borrowed_raw(Some(ptr), rem, guard.budget)?;
            release_opt(guard.cur.take(), guard.budget);
            guard.l_acc = l_sub;
            guard.r_acc = r_sub;
            break;
        }
        let ls = node_size(node_ref(ptr).left);
        let _ = guard.cur.take();
        let u = unpack_unique_node(ptr, guard.budget);
        if rem <= ls {
            guard.right[guard.right_len] = Some((u.val, u.right));
            guard.right_len += 1;
            guard.cur = u.left;
        } else {
            guard.left[guard.left_len] = Some((u.val, u.left));
            guard.left_len += 1;
            rem -= ls + 1;
            guard.cur = u.right;
        }
    }
    while guard.left_len > 0 {
        guard.left_len -= 1;
        if let Some((val, sib)) = guard.left[guard.left_len].take() {
            let acc = guard.l_acc.take();
            guard.l_acc = Some(join_owned(sib, (), val, acc, guard.budget)?);
        }
    }
    while guard.right_len > 0 {
        guard.right_len -= 1;
        if let Some((val, sib)) = guard.right[guard.right_len].take() {
            let acc = guard.r_acc.take();
            guard.r_acc = Some(join_owned(acc, (), val, sib, guard.budget)?);
        }
    }
    Ok((guard.l_acc.take(), guard.r_acc.take()))
}

/// Takes prefix `0..count` from a borrowed tree in `O(log n)` time.
pub(crate) fn take_borrowed_raw<V, M>(
    root: OptNode<(), V, M>,
    count: u64,
    budget: &mut Option<&mut PamBudget>,
) -> Result<OptNode<(), V, M>, PamError>
where
    V: Clone,
    M: AugMonoid<(), V>,
{
    let Some(first) = root else {
        return Ok(None);
    };
    let total = node_ref(first).size;
    if count == 0 {
        return Ok(None);
    }
    if count >= total {
        return Ok(Some(retain_live_ptr(first)));
    }
    let mut left_frames = [first; MAX_WB_DEPTH];
    let mut left_len = 0usize;
    let mut l_seed = None;
    let (mut rem, mut cur) = (count, Some(first));
    while let Some(ptr) = cur {
        let n = node_ref(ptr);
        if rem == n.size {
            l_seed = Some(retain_live_ptr(ptr));
            break;
        }
        let ls = node_size(n.left);
        if rem <= ls {
            cur = n.left;
        } else {
            left_frames[left_len] = ptr;
            left_len += 1;
            rem -= ls + 1;
            if rem == 0 {
                break;
            }
            cur = n.right;
        }
    }
    let (l_out, _) = rejoin_borrowed_spines(&left_frames[..left_len], &[], l_seed, None, budget)?;
    Ok(l_out)
}

/// Takes prefix `0..count` from an owned tree in `O(log n)` time, discarding
/// unused suffixes immediately and reusing unique spine nodes.
pub(crate) fn take_owned_raw<V, M>(
    root: OptNode<(), V, M>,
    count: u64,
    budget: &mut Option<&mut PamBudget>,
) -> Result<OptNode<(), V, M>, PamError>
where
    V: Clone,
    M: AugMonoid<(), V>,
{
    let total = node_size(root);
    if count == 0 {
        release_opt(root, budget);
        return Ok(None);
    }
    if count >= total {
        return Ok(root);
    }
    let mut guard = RankSplitGuard {
        cur: root,
        l_acc: None,
        r_acc: None,
        left: [const { None }; MAX_WB_DEPTH],
        left_len: 0,
        right: [const { None }; MAX_WB_DEPTH],
        right_len: 0,
        budget,
    };
    let mut rem = count;
    while let Some(ptr) = guard.cur {
        if rem == 0 {
            release_opt(guard.cur.take(), guard.budget);
            break;
        }
        if rem == node_ref(ptr).size {
            guard.l_acc = guard.cur.take();
            break;
        }
        if !is_unique_ptr(ptr) {
            let l_sub = take_borrowed_raw(Some(ptr), rem, guard.budget)?;
            release_opt(guard.cur.take(), guard.budget);
            guard.l_acc = l_sub;
            break;
        }
        let ls = node_size(node_ref(ptr).left);
        let _ = guard.cur.take();
        let u = unpack_unique_node(ptr, guard.budget);
        if rem <= ls {
            release_opt(u.right, guard.budget);
            guard.cur = u.left;
        } else {
            guard.left[guard.left_len] = Some((u.val, u.left));
            guard.left_len += 1;
            rem -= ls + 1;
            guard.cur = u.right;
        }
    }
    while guard.left_len > 0 {
        guard.left_len -= 1;
        if let Some((val, sib)) = guard.left[guard.left_len].take() {
            let acc = guard.l_acc.take();
            guard.l_acc = Some(join_owned(sib, (), val, acc, guard.budget)?);
        }
    }
    Ok(guard.l_acc.take())
}

/// Drops prefix `0..count` from a borrowed tree in `O(log n)` time.
pub(crate) fn drop_borrowed_raw<V, M>(
    root: OptNode<(), V, M>,
    count: u64,
    budget: &mut Option<&mut PamBudget>,
) -> Result<OptNode<(), V, M>, PamError>
where
    V: Clone,
    M: AugMonoid<(), V>,
{
    let Some(first) = root else {
        return Ok(None);
    };
    let total = node_ref(first).size;
    if count == 0 {
        return Ok(Some(retain_live_ptr(first)));
    }
    if count >= total {
        return Ok(None);
    }
    let mut right_frames = [first; MAX_WB_DEPTH];
    let mut right_len = 0usize;
    let mut r_seed = None;
    let (mut skip, mut cur) = (count, Some(first));
    while let Some(ptr) = cur {
        if skip == 0 {
            r_seed = Some(retain_live_ptr(ptr));
            break;
        }
        let n = node_ref(ptr);
        let ls = node_size(n.left);
        if skip <= ls {
            right_frames[right_len] = ptr;
            right_len += 1;
            cur = n.left;
        } else {
            skip -= ls + 1;
            cur = n.right;
        }
    }
    let (_, r_out) = rejoin_borrowed_spines(&[], &right_frames[..right_len], None, r_seed, budget)?;
    Ok(r_out)
}

/// Drops prefix `0..count` from an owned tree in `O(log n)` time, discarding
/// dropped subtrees immediately and reusing unique spine nodes.
pub(crate) fn drop_owned_raw<V, M>(
    root: OptNode<(), V, M>,
    count: u64,
    budget: &mut Option<&mut PamBudget>,
) -> Result<OptNode<(), V, M>, PamError>
where
    V: Clone,
    M: AugMonoid<(), V>,
{
    let total = node_size(root);
    if count == 0 {
        return Ok(root);
    }
    if count >= total {
        release_opt(root, budget);
        return Ok(None);
    }
    let mut guard = RankSplitGuard {
        cur: root,
        l_acc: None,
        r_acc: None,
        left: [const { None }; MAX_WB_DEPTH],
        left_len: 0,
        right: [const { None }; MAX_WB_DEPTH],
        right_len: 0,
        budget,
    };
    let mut skip = count;
    while let Some(ptr) = guard.cur {
        if skip == 0 {
            guard.r_acc = guard.cur.take();
            break;
        }
        if !is_unique_ptr(ptr) {
            let r_sub = drop_borrowed_raw(Some(ptr), skip, guard.budget)?;
            release_opt(guard.cur.take(), guard.budget);
            guard.r_acc = r_sub;
            break;
        }
        let ls = node_size(node_ref(ptr).left);
        let _ = guard.cur.take();
        let u = unpack_unique_node(ptr, guard.budget);
        if skip <= ls {
            guard.right[guard.right_len] = Some((u.val, u.right));
            guard.right_len += 1;
            guard.cur = u.left;
        } else {
            release_opt(u.left, guard.budget);
            skip -= ls + 1;
            guard.cur = u.right;
        }
    }
    while guard.right_len > 0 {
        guard.right_len -= 1;
        if let Some((val, sib)) = guard.right[guard.right_len].take() {
            let acc = guard.r_acc.take();
            guard.r_acc = Some(join_owned(acc, (), val, sib, guard.budget)?);
        }
    }
    Ok(guard.r_acc.take())
}
