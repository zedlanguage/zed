//! Iterative `O(n)` bottom-up `from_sorted`, `filter`, `map_reduce`, monoid
//! `prefix_scan`, and `design/03-03 §3.4` canonical float helpers for [`PamTree`].

use std::cmp::Ordering;

use crate::pam_join::{join_owned, join2_owned};
use crate::pam_monoid::{AugMonoid, CanonicalF64Sum};
use crate::pam_node::{
    NodePtr, NodeVecGuard, OptNode, alloc_node, node_ref, node_summary_ref, release_opt,
    retain_live_ptr,
};
use crate::pam_types::{PamBudget, PamError, PamOrder};

struct OptNodeGuard<'a, 'b, K, V, M: AugMonoid<K, V>> {
    node: OptNode<K, V, M>,
    budget: &'a mut Option<&'b mut PamBudget>,
}

impl<K, V, M: AugMonoid<K, V>> Drop for OptNodeGuard<'_, '_, K, V, M> {
    fn drop(&mut self) {
        release_opt(self.node.take(), self.budget);
    }
}

struct FilterGuard<'a, 'b, K, V, M: AugMonoid<K, V>> {
    built: Vec<(OptNode<K, V, M>, bool)>,
    budget: &'a mut Option<&'b mut PamBudget>,
}

impl<K, V, M: AugMonoid<K, V>> Drop for FilterGuard<'_, '_, K, V, M> {
    fn drop(&mut self) {
        for (node, _) in std::mem::take(&mut self.built) {
            release_opt(node, self.budget);
        }
    }
}

/// Iterative `O(n)` bottom-up exact-balanced `WB(3, 2)` tree builder that
/// verifies strictly ascending adjacent key order under `ord`.
pub(crate) fn from_sorted_checked_raw<K, V, M>(
    ord: &dyn PamOrder<K>,
    iter: &mut dyn ExactSizeIterator<Item = (K, V)>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<OptNode<K, V, M>, PamError>
where
    M: AugMonoid<K, V>,
{
    let root = from_sorted_raw(iter, budget)?;
    let mut guard = OptNodeGuard { node: root, budget };
    let mut prev: Option<&K> = None;
    for (k, _) in crate::pam_iter::PamIter::new(guard.node) {
        if let Some(p) = prev
            && ord.cmp_keys(p, k)? != Ordering::Less
        {
            return Err(PamError::UnsortedInput);
        }
        prev = Some(k);
    }
    Ok(guard.node.take())
}

/// Iterative `O(n)` bottom-up exact-balanced `WB(3, 2)` tree builder.
pub(crate) fn from_sorted_raw<K, V, M>(
    iter: &mut dyn ExactSizeIterator<Item = (K, V)>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<OptNode<K, V, M>, PamError>
where
    M: AugMonoid<K, V>,
{
    enum BuildStep<K, V> {
        Subtree(usize),
        TakeMid { right_len: usize },
        Combine(K, V),
    }
    let total = iter.len();
    if total == 0 {
        return Ok(None);
    }
    let mut steps: Vec<BuildStep<K, V>> = vec![BuildStep::Subtree(total)];
    let mut guard = NodeVecGuard {
        nodes: Vec::new(),
        budget,
    };
    while let Some(step) = steps.pop() {
        match step {
            BuildStep::Subtree(0) => guard.nodes.push(None),
            BuildStep::Subtree(len) => {
                let left_len = len / 2;
                let right_len = len - 1 - left_len;
                steps.push(BuildStep::TakeMid { right_len });
                steps.push(BuildStep::Subtree(left_len));
            }
            BuildStep::TakeMid { right_len } => {
                let (k, v) = iter.next().ok_or(PamError::UnsortedInput)?;
                steps.push(BuildStep::Combine(k, v));
                steps.push(BuildStep::Subtree(right_len));
            }
            BuildStep::Combine(k, v) => {
                let right = guard.nodes.pop().flatten();
                let left = guard.nodes.pop().flatten();
                let p = alloc_node(k, v, left, right, guard.budget)?;
                guard.nodes.push(Some(p));
            }
        }
    }
    Ok(guard.finish())
}

/// Iterative post-order tree reduction in `O(n)` work and `O(log n)` stack.
pub(crate) fn map_reduce_raw<K, V, M, R>(
    root: OptNode<K, V, M>,
    map_fn: &mut dyn FnMut(&K, &V) -> R,
    identity: R,
    combine: &mut dyn FnMut(R, R) -> R,
) -> R
where
    M: AugMonoid<K, V>,
{
    enum ReduceTask<K, V, M: AugMonoid<K, V>, R> {
        Visit(OptNode<K, V, M>),
        Merge(R),
    }
    let Some(first) = root else {
        return identity;
    };
    let mut tasks = vec![ReduceTask::Visit(Some(first))];
    let mut accs: Vec<Option<R>> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            ReduceTask::Visit(None) => accs.push(None),
            ReduceTask::Visit(Some(ptr)) => {
                let n = node_ref(ptr);
                let mid = map_fn(&n.key, &n.val);
                tasks.push(ReduceTask::Merge(mid));
                tasks.push(ReduceTask::Visit(n.right));
                tasks.push(ReduceTask::Visit(n.left));
            }
            ReduceTask::Merge(mid) => {
                let right = accs.pop().flatten();
                let left = accs.pop().flatten();
                let combined = match (left, right) {
                    (None, None) => mid,
                    (Some(l), None) => combine(l, mid),
                    (None, Some(r)) => combine(mid, r),
                    (Some(l), Some(r)) => {
                        let lm = combine(l, mid);
                        combine(lm, r)
                    }
                };
                accs.push(Some(combined));
            }
        }
    }
    accs.pop().flatten().unwrap_or(identity)
}

/// Iterative `O(n)` top-down+post-order inclusive or exclusive monoid prefix scan.
pub(crate) fn prefix_scan_raw<K, V, M, M2>(
    root: OptNode<K, V, M>,
    inclusive: bool,
    budget: &mut Option<&mut PamBudget>,
) -> Result<OptNode<K, M::Summary, M2>, PamError>
where
    K: Clone,
    M: AugMonoid<K, V>,
    M2: AugMonoid<K, M::Summary>,
{
    enum ScanTask<K, V, M: AugMonoid<K, V>> {
        Visit {
            node: OptNode<K, V, M>,
            prefix: M::Summary,
        },
        Build {
            key: K,
            val: M::Summary,
        },
    }
    let Some(first) = root else {
        return Ok(None);
    };
    let mut tasks = vec![ScanTask::Visit {
        node: Some(first),
        prefix: M::identity(),
    }];
    let mut guard = NodeVecGuard {
        nodes: Vec::new(),
        budget,
    };
    while let Some(task) = tasks.pop() {
        match task {
            ScanTask::Visit { node: None, .. } => guard.nodes.push(None),
            ScanTask::Visit {
                node: Some(ptr),
                prefix,
            } => {
                let n = node_ref(ptr);
                let excl_at_node = match node_summary_ref(n.left) {
                    Some(l_sum) => M::combine(&prefix, l_sum),
                    None => prefix.clone(),
                };
                let entry_sum = M::from_entry(&n.key, &n.val);
                let incl_at_node = M::combine(&excl_at_node, &entry_sum);
                let emitted = if inclusive {
                    incl_at_node.clone()
                } else {
                    excl_at_node
                };
                tasks.push(ScanTask::Build {
                    key: n.key.clone(),
                    val: emitted,
                });
                tasks.push(ScanTask::Visit {
                    node: n.right,
                    prefix: incl_at_node,
                });
                tasks.push(ScanTask::Visit {
                    node: n.left,
                    prefix,
                });
            }
            ScanTask::Build { key, val } => {
                let right = guard.nodes.pop().flatten();
                let left = guard.nodes.pop().flatten();
                let p = alloc_node(key, val, left, right, guard.budget)?;
                guard.nodes.push(Some(p));
            }
        }
    }
    Ok(guard.finish())
}

/// Iterative join-based `O(n)` filter with `O(log n)` stack space and
/// zero-allocation structural sharing for unchanged subtrees.
pub(crate) fn filter_raw<K, V, M>(
    root: OptNode<K, V, M>,
    pred: &mut dyn FnMut(&K, &V) -> bool,
    budget: &mut Option<&mut PamBudget>,
) -> Result<OptNode<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
{
    enum FilterTask<K, V, M: AugMonoid<K, V>> {
        Visit(OptNode<K, V, M>),
        Keep(NodePtr<K, V, M>),
        Drop,
    }
    let Some(first) = root else {
        return Ok(None);
    };
    let mut tasks = vec![FilterTask::Visit(Some(first))];
    let mut guard = FilterGuard {
        built: Vec::new(),
        budget,
    };
    while let Some(task) = tasks.pop() {
        match task {
            FilterTask::Visit(None) => guard.built.push((None, true)),
            FilterTask::Visit(Some(ptr)) => {
                let n = node_ref(ptr);
                if pred(&n.key, &n.val) {
                    tasks.push(FilterTask::Keep(ptr));
                } else {
                    tasks.push(FilterTask::Drop);
                }
                tasks.push(FilterTask::Visit(n.right));
                tasks.push(FilterTask::Visit(n.left));
            }
            FilterTask::Keep(orig) => {
                let len = guard.built.len();
                let same = len >= 2 && guard.built[len - 1].1 && guard.built[len - 2].1;
                if same {
                    let (right, _) = guard.built.pop().unwrap_or((None, true));
                    let (left, _) = guard.built.pop().unwrap_or((None, true));
                    release_opt(left, guard.budget);
                    release_opt(right, guard.budget);
                    guard.built.push((Some(retain_live_ptr(orig)), true));
                } else {
                    // Clone before popping children so unwind in Clone releases left/right via guard.
                    let n = node_ref(orig);
                    let (k, v) = (n.key.clone(), n.val.clone());
                    let (right, _) = guard.built.pop().unwrap_or((None, false));
                    let (left, _) = guard.built.pop().unwrap_or((None, false));
                    let p = join_owned(left, k, v, right, guard.budget)?;
                    guard.built.push((Some(p), false));
                }
            }
            FilterTask::Drop => {
                let (right, _) = guard.built.pop().unwrap_or((None, false));
                let (left, _) = guard.built.pop().unwrap_or((None, false));
                let opt = join2_owned(left, right, guard.budget)?;
                guard.built.push((opt, false));
            }
        }
    }
    Ok(guard.built.pop().and_then(|(node, _)| node))
}

/// Exact `design/03-03 §3.4` right-to-left binary-decomposition range sum over `[lo, hi]`.
pub(crate) fn range_canonical_f64_raw<K, V, M>(
    root: OptNode<K, V, M>,
    ord: &dyn PamOrder<K>,
    lo: &K,
    hi: &K,
    extract: &mut dyn FnMut(&K, &V) -> f64,
) -> Result<f64, PamError>
where
    M: AugMonoid<K, V>,
{
    if ord.cmp_keys(lo, hi)? == Ordering::Greater {
        return Ok(-0.0);
    }
    let mut acc = CanonicalF64Sum::new();
    let mut stack = Vec::new();
    let mut cur = root;
    while let Some(ptr) = cur {
        let n = node_ref(ptr);
        match ord.cmp_keys(&n.key, lo)? {
            Ordering::Less => cur = n.right,
            Ordering::Equal => {
                stack.push(ptr);
                break;
            }
            Ordering::Greater => {
                stack.push(ptr);
                cur = n.left;
            }
        }
    }
    while let Some(ptr) = stack.pop() {
        let n = node_ref(ptr);
        if ord.cmp_keys(&n.key, hi)? == Ordering::Greater {
            break;
        }
        acc.push(extract(&n.key, &n.val));
        let mut next = n.right;
        while let Some(r_ptr) = next {
            stack.push(r_ptr);
            next = node_ref(r_ptr).left;
        }
    }
    Ok(acc.finish())
}
