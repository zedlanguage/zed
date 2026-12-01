//! Iterative `O(n)` bottom-up `from_sorted`, `filter`, `map_reduce`, monoid
//! `prefix_scan`, and `design/03-03 §3.4` canonical float helpers for [`PamTree`].

use std::cmp::Ordering;

use crate::pam_join::{join_owned, join2_owned};
use crate::pam_monoid::{AugMonoid, CanonicalF64Sum};
use crate::pam_node::{
    NodePtr, OptNode, alloc_node, node_ref, node_summary_ref, release_opt, retain_live_ptr,
};
use crate::pam_types::{PamBudget, PamError, PamOrder};

pub(crate) fn drain_nodes<K, V, M: AugMonoid<K, V>>(
    nodes: Vec<OptNode<K, V, M>>,
    budget: &mut Option<&mut PamBudget>,
) {
    for node in nodes {
        release_opt(node, budget);
    }
}

/// Iterative `O(n)` bottom-up exact-balanced `WB(3, 2)` tree builder that
/// verifies strictly ascending adjacent key order under `ord`.
pub(crate) fn from_sorted_checked_raw<K, V, M, O>(
    ord: &O,
    iter: &mut dyn ExactSizeIterator<Item = (K, V)>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<OptNode<K, V, M>, PamError>
where
    M: AugMonoid<K, V>,
    O: PamOrder<K>,
{
    let root = from_sorted_raw(iter, budget)?;
    let mut prev: Option<&K> = None;
    for (k, _) in crate::pam_iter::PamIter::new(root) {
        if let Some(p) = prev
            && ord.cmp_keys(p, k)? != Ordering::Less
        {
            release_opt(root, budget);
            return Err(PamError::UnsortedInput);
        }
        prev = Some(k);
    }
    Ok(root)
}

/// Iterative `O(n)` bottom-up exact-balanced `WB(3, 2)` tree builder.
pub(crate) fn from_sorted_raw<K, V, M>(
    iter: &mut dyn ExactSizeIterator<Item = (K, V)>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<OptNode<K, V, M>, PamError>
where
    M: AugMonoid<K, V>,
{
    enum BuildStep {
        Subtree(usize),
        TakeMid,
        Combine,
    }
    let total = iter.len();
    if total == 0 {
        return Ok(None);
    }
    let mut steps = vec![BuildStep::Subtree(total)];
    let mut nodes: Vec<OptNode<K, V, M>> = Vec::new();
    let mut mids: Vec<(K, V)> = Vec::new();
    while let Some(step) = steps.pop() {
        match step {
            BuildStep::Subtree(0) => nodes.push(None),
            BuildStep::Subtree(1) => {
                if let Some((k, v)) = iter.next() {
                    match alloc_node(k, v, None, None, budget) {
                        Ok(p) => nodes.push(Some(p)),
                        Err(err) => {
                            drain_nodes(nodes, budget);
                            return Err(err);
                        }
                    }
                }
            }
            BuildStep::Subtree(len) => {
                let left_len = len / 2;
                let right_len = len - 1 - left_len;
                steps.push(BuildStep::Combine);
                steps.push(BuildStep::Subtree(right_len));
                steps.push(BuildStep::TakeMid);
                steps.push(BuildStep::Subtree(left_len));
            }
            BuildStep::TakeMid => mids.extend(iter.next()),
            BuildStep::Combine => {
                let right = nodes.pop().flatten();
                let left = nodes.pop().flatten();
                if let Some((k, v)) = mids.pop() {
                    match alloc_node(k, v, left, right, budget) {
                        Ok(p) => nodes.push(Some(p)),
                        Err(err) => {
                            drain_nodes(nodes, budget);
                            return Err(err);
                        }
                    }
                }
            }
        }
    }
    Ok(nodes.pop().flatten())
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
    let mut built: Vec<OptNode<K, M::Summary, M2>> = Vec::new();
    while let Some(task) = tasks.pop() {
        match task {
            ScanTask::Visit { node: None, .. } => built.push(None),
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
                let right = built.pop().flatten();
                let left = built.pop().flatten();
                match alloc_node(key, val, left, right, budget) {
                    Ok(p) => built.push(Some(p)),
                    Err(err) => {
                        drain_nodes(built, budget);
                        return Err(err);
                    }
                }
            }
        }
    }
    Ok(built.pop().flatten())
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
    let mut built: Vec<(OptNode<K, V, M>, bool)> = Vec::new();
    while let Some(task) = tasks.pop() {
        let step = match task {
            FilterTask::Visit(None) => {
                built.push((None, true));
                Ok(())
            }
            FilterTask::Visit(Some(ptr)) => {
                let n = node_ref(ptr);
                if pred(&n.key, &n.val) {
                    tasks.push(FilterTask::Keep(ptr));
                } else {
                    tasks.push(FilterTask::Drop);
                }
                tasks.push(FilterTask::Visit(n.right));
                tasks.push(FilterTask::Visit(n.left));
                Ok(())
            }
            FilterTask::Keep(orig) => {
                let (right, r_same) = built.pop().unwrap_or((None, true));
                let (left, l_same) = built.pop().unwrap_or((None, true));
                if l_same && r_same {
                    release_opt(left, budget);
                    release_opt(right, budget);
                    built.push((Some(retain_live_ptr(orig)), true));
                    Ok(())
                } else {
                    let n = node_ref(orig);
                    join_owned(left, n.key.clone(), n.val.clone(), right, budget)
                        .map(|p| built.push((Some(p), false)))
                }
            }
            FilterTask::Drop => {
                let (right, _) = built.pop().unwrap_or((None, false));
                let (left, _) = built.pop().unwrap_or((None, false));
                join2_owned(left, right, budget).map(|opt| built.push((opt, false)))
            }
        };
        if let Err(err) = step {
            for (node, _) in built {
                release_opt(node, budget);
            }
            return Err(err);
        }
    }
    Ok(built.pop().and_then(|(node, _)| node))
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
