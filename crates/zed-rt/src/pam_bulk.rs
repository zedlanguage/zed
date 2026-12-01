//! Iterative join-based `O(m log(n/m + 1))` set-theoretic bulk operations
//! (`union_with`, `difference`, `sym_diff`) and tree-isomorphic value mapping.

use crate::pam_join::{join_owned, join2_owned};
use crate::pam_monoid::AugMonoid;
use crate::pam_node::{
    NodePtr, NodeVecGuard, OptNode, OwnedNodePairGuard, alloc_node, node_ref, node_size,
    release_opt, retain_live_opt,
};
use crate::pam_split::split_borrowed;
use crate::pam_types::{PamBudget, PamError, PamOrder};

pub(crate) enum SetTask<K, V1, M1: AugMonoid<K, V1>, V2, M2: AugMonoid<K, V2>, VOut> {
    Run {
        a: OptNode<K, V1, M1>,
        b: OptNode<K, V2, M2>,
    },
    JoinWith {
        key: K,
        val: VOut,
    },
    Join2,
}

pub(crate) fn drain_set_tasks<K, V1, M1, V2, M2, VOut, MOut>(
    tasks: Vec<SetTask<K, V1, M1, V2, M2, VOut>>,
    results: Vec<OptNode<K, VOut, MOut>>,
    budget: &mut Option<&mut PamBudget>,
) where
    M1: AugMonoid<K, V1>,
    M2: AugMonoid<K, V2>,
    MOut: AugMonoid<K, VOut>,
{
    for r in results {
        release_opt(r, budget);
    }
    for task in tasks {
        if let SetTask::Run { a, b } = task {
            release_opt(a, budget);
            release_opt(b, budget);
        }
    }
}

pub(crate) fn finish_join_task<K, VOut, MOut>(
    key_val: Option<(K, VOut)>,
    results: &mut Vec<OptNode<K, VOut, MOut>>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<(), PamError>
where
    K: Clone,
    VOut: Clone,
    MOut: AugMonoid<K, VOut>,
{
    let right = results.pop().flatten();
    let left = results.pop().flatten();
    let merged = match key_val {
        Some((k, v)) => Some(join_owned(left, k, v, right, budget)?),
        None => join2_owned(left, right, budget)?,
    };
    results.push(merged);
    Ok(())
}

pub(crate) struct SplitPivotResult<K, VA, MA: AugMonoid<K, VA>, VB, MB: AugMonoid<K, VB>> {
    pub(crate) pivot_key: K,
    pub(crate) pivot_val: VB,
    pub(crate) pivot_left: OptNode<K, VB, MB>,
    pub(crate) pivot_right: OptNode<K, VB, MB>,
    pub(crate) other_left: OptNode<K, VA, MA>,
    pub(crate) other_val: Option<VA>,
    pub(crate) other_right: OptNode<K, VA, MA>,
}

/// Splits owned `other` around owned `pivot`'s root key, retains `pivot`'s children,
/// and releases both original handles (`other` and `pivot`) on both `Ok` and `Err`.
pub(crate) fn split_around_pivot<K, VA, MA, VB, MB, O>(
    other: NodePtr<K, VA, MA>,
    pivot: NodePtr<K, VB, MB>,
    ord: &O,
    budget: &mut Option<&mut PamBudget>,
) -> Result<SplitPivotResult<K, VA, MA, VB, MB>, PamError>
where
    K: Clone,
    VA: Clone,
    VB: Clone,
    MA: AugMonoid<K, VA>,
    MB: AugMonoid<K, VB>,
    O: PamOrder<K>,
{
    let guard = OwnedNodePairGuard {
        a: Some(other),
        b: Some(pivot),
        budget,
    };
    let (pk, pv, pl, pr) = {
        let n = node_ref(pivot);
        (n.key.clone(), n.val.clone(), n.left, n.right)
    };
    let (ol, opt_ov, or) = split_borrowed(Some(other), ord, &pk, guard.budget)?;
    let pl_o = retain_live_opt(pl);
    let pr_o = retain_live_opt(pr);
    drop(guard);
    Ok(SplitPivotResult {
        pivot_key: pk,
        pivot_val: pv,
        pivot_left: pl_o,
        pivot_right: pr_o,
        other_left: ol,
        other_val: opt_ov,
        other_right: or,
    })
}

pub(crate) type RootPair<K, V1, M1, V2, M2> = (OptNode<K, V1, M1>, OptNode<K, V2, M2>);

pub(crate) fn retain_root_pair<K, V1, M1, V2, M2>(
    a: OptNode<K, V1, M1>,
    b: OptNode<K, V2, M2>,
) -> RootPair<K, V1, M1, V2, M2>
where
    M1: AugMonoid<K, V1>,
    M2: AugMonoid<K, V2>,
{
    (retain_live_opt(a), retain_live_opt(b))
}

/// Iterative tree-isomorphic map over a borrowed `OptNode`.
pub(crate) fn map_entries_raw<K, VIn, MIn, VOut, MOut>(
    src: OptNode<K, VIn, MIn>,
    mut f: impl FnMut(&K, &VIn) -> VOut,
    budget: &mut Option<&mut PamBudget>,
) -> Result<OptNode<K, VOut, MOut>, PamError>
where
    K: Clone,
    MIn: AugMonoid<K, VIn>,
    MOut: AugMonoid<K, VOut>,
{
    enum MapTask<K, VIn, MIn: AugMonoid<K, VIn>, VOut> {
        Visit(OptNode<K, VIn, MIn>),
        Build { key: K, val: VOut },
    }
    let mut tasks = vec![MapTask::Visit(src)];
    let mut built = NodeVecGuard {
        nodes: Vec::new(),
        budget,
    };
    while let Some(task) = tasks.pop() {
        match task {
            MapTask::Visit(None) => built.nodes.push(None),
            MapTask::Visit(Some(ptr)) => {
                let n = node_ref(ptr);
                let (l, r) = (n.left, n.right);
                let key = n.key.clone();
                let val = f(&n.key, &n.val);
                tasks.push(MapTask::Build { key, val });
                tasks.push(MapTask::Visit(r));
                tasks.push(MapTask::Visit(l));
            }
            MapTask::Build { key, val } => {
                let right = built.nodes.pop().flatten();
                let left = built.nodes.pop().flatten();
                let p = alloc_node(key, val, left, right, built.budget)?;
                built.nodes.push(Some(p));
            }
        }
    }
    Ok(built.finish())
}

pub(crate) struct SetWorkGuard<'a, 'b, K, V1, M1, V2, M2, VOut, MOut>
where
    M1: AugMonoid<K, V1>,
    M2: AugMonoid<K, V2>,
    MOut: AugMonoid<K, VOut>,
{
    pub(crate) tasks: Vec<SetTask<K, V1, M1, V2, M2, VOut>>,
    pub(crate) results: Vec<OptNode<K, VOut, MOut>>,
    pub(crate) budget: &'a mut Option<&'b mut PamBudget>,
}

impl<K, V1, M1, V2, M2, VOut, MOut> SetWorkGuard<'_, '_, K, V1, M1, V2, M2, VOut, MOut>
where
    M1: AugMonoid<K, V1>,
    M2: AugMonoid<K, V2>,
    MOut: AugMonoid<K, VOut>,
{
    pub(crate) fn finish(mut self) -> OptNode<K, VOut, MOut> {
        let out = self.results.pop().flatten();
        let _ = std::mem::take(&mut self.tasks);
        let _ = std::mem::take(&mut self.results);
        out
    }
}

impl<K, V1, M1, V2, M2, VOut, MOut> Drop for SetWorkGuard<'_, '_, K, V1, M1, V2, M2, VOut, MOut>
where
    M1: AugMonoid<K, V1>,
    M2: AugMonoid<K, V2>,
    MOut: AugMonoid<K, VOut>,
{
    fn drop(&mut self) {
        let tasks = std::mem::take(&mut self.tasks);
        let results = std::mem::take(&mut self.results);
        drain_set_tasks(tasks, results, self.budget);
    }
}

/// Iterative `O(m log(n/m + 1))` union with custom collision combiner `combine(k, v_a, v_b)`.
pub(crate) fn union_with_raw<K, V, M, O>(
    a_root: OptNode<K, V, M>,
    b_root: OptNode<K, V, M>,
    ord: &O,
    mut combine: impl FnMut(&K, &V, &V) -> V,
    budget: &mut Option<&mut PamBudget>,
) -> Result<OptNode<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
    O: PamOrder<K>,
{
    let (ra, rb) = retain_root_pair(a_root, b_root);
    let mut g = SetWorkGuard {
        tasks: vec![SetTask::Run { a: ra, b: rb }],
        results: Vec::new(),
        budget,
    };
    while let Some(task) = g.tasks.pop() {
        match task {
            SetTask::Run { a, b } => {
                step_union_run(
                    a,
                    b,
                    ord,
                    &mut combine,
                    &mut g.tasks,
                    &mut g.results,
                    g.budget,
                )?;
            }
            SetTask::JoinWith { key, val } => {
                finish_join_task(Some((key, val)), &mut g.results, g.budget)?;
            }
            SetTask::Join2 => {}
        }
    }
    Ok(g.finish())
}

fn push_same_split_runs<K, V, M: AugMonoid<K, V>>(
    split_a: bool,
    other_left: OptNode<K, V, M>,
    other_right: OptNode<K, V, M>,
    pivot_left: OptNode<K, V, M>,
    pivot_right: OptNode<K, V, M>,
    tasks: &mut Vec<SetTask<K, V, M, V, M, V>>,
) {
    let ((ar, br), (al, bl)) = if split_a {
        ((other_right, pivot_right), (other_left, pivot_left))
    } else {
        ((pivot_right, other_right), (pivot_left, other_left))
    };
    tasks.push(SetTask::Run { a: ar, b: br });
    tasks.push(SetTask::Run { a: al, b: bl });
}

fn step_union_run<K, V, M, O>(
    a: OptNode<K, V, M>,
    b: OptNode<K, V, M>,
    ord: &O,
    combine: &mut impl FnMut(&K, &V, &V) -> V,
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
    let Some(a_ptr) = a else {
        results.push(b);
        return Ok(());
    };
    let Some(b_ptr) = b else {
        results.push(Some(a_ptr));
        return Ok(());
    };
    let split_a = node_size(Some(a_ptr)) >= node_size(Some(b_ptr));
    let (other, pivot) = if split_a {
        (a_ptr, b_ptr)
    } else {
        (b_ptr, a_ptr)
    };
    let sp = split_around_pivot(other, pivot, ord, budget)?;
    let join_idx = tasks.len();
    tasks.push(SetTask::Join2);
    push_same_split_runs(
        split_a,
        sp.other_left,
        sp.other_right,
        sp.pivot_left,
        sp.pivot_right,
        tasks,
    );
    let merged_val = match sp.other_val {
        Some(ov) if split_a => combine(&sp.pivot_key, &ov, &sp.pivot_val),
        Some(ov) => combine(&sp.pivot_key, &sp.pivot_val, &ov),
        None => sp.pivot_val,
    };
    tasks[join_idx] = SetTask::JoinWith {
        key: sp.pivot_key,
        val: merged_val,
    };
    Ok(())
}

/// Iterative `O(m log(n/m + 1))` symmetric difference (`(a \ b) ∪ (b \ a)`).
pub(crate) fn sym_diff_raw<K, V, M, O>(
    a_root: OptNode<K, V, M>,
    b_root: OptNode<K, V, M>,
    ord: &O,
    budget: &mut Option<&mut PamBudget>,
) -> Result<OptNode<K, V, M>, PamError>
where
    K: Clone,
    V: Clone,
    M: AugMonoid<K, V>,
    O: PamOrder<K>,
{
    let (ra, rb) = retain_root_pair(a_root, b_root);
    let mut g = SetWorkGuard {
        tasks: vec![SetTask::Run { a: ra, b: rb }],
        results: Vec::new(),
        budget,
    };
    while let Some(task) = g.tasks.pop() {
        match task {
            SetTask::Run { a, b } => {
                step_sym_diff_run(a, b, ord, &mut g.tasks, &mut g.results, g.budget)?;
            }
            SetTask::JoinWith { key, val } => {
                finish_join_task(Some((key, val)), &mut g.results, g.budget)?;
            }
            SetTask::Join2 => finish_join_task(None, &mut g.results, g.budget)?,
        }
    }
    Ok(g.finish())
}

fn step_sym_diff_run<K, V, M, O>(
    a: OptNode<K, V, M>,
    b: OptNode<K, V, M>,
    ord: &O,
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
    let Some(a_ptr) = a else {
        results.push(b);
        return Ok(());
    };
    let Some(b_ptr) = b else {
        results.push(Some(a_ptr));
        return Ok(());
    };
    if a_ptr == b_ptr {
        release_opt(Some(a_ptr), budget);
        release_opt(Some(b_ptr), budget);
        results.push(None);
        return Ok(());
    }
    let split_a = node_size(Some(a_ptr)) >= node_size(Some(b_ptr));
    let (other, pivot) = if split_a {
        (a_ptr, b_ptr)
    } else {
        (b_ptr, a_ptr)
    };
    let sp = split_around_pivot(other, pivot, ord, budget)?;
    if sp.other_val.is_some() {
        tasks.push(SetTask::Join2);
    } else {
        tasks.push(SetTask::JoinWith {
            key: sp.pivot_key,
            val: sp.pivot_val,
        });
    }
    push_same_split_runs(
        split_a,
        sp.other_left,
        sp.other_right,
        sp.pivot_left,
        sp.pivot_right,
        tasks,
    );
    Ok(())
}

/// Iterative `O(m log(n/m + 1))` difference (`a \ b`) supporting heterogeneous right trees.
pub(crate) fn difference_raw<K, V1, M1, V2, M2, O>(
    a_root: OptNode<K, V1, M1>,
    b_root: OptNode<K, V2, M2>,
    ord: &O,
    budget: &mut Option<&mut PamBudget>,
) -> Result<OptNode<K, V1, M1>, PamError>
where
    K: Clone,
    V1: Clone,
    V2: Clone,
    M1: AugMonoid<K, V1>,
    M2: AugMonoid<K, V2>,
    O: PamOrder<K>,
{
    let (ra, rb) = retain_root_pair(a_root, b_root);
    let mut g = SetWorkGuard {
        tasks: vec![SetTask::Run { a: ra, b: rb }],
        results: Vec::new(),
        budget,
    };
    while let Some(task) = g.tasks.pop() {
        match task {
            SetTask::Run { a, b } => {
                step_diff_run(a, b, ord, &mut g.tasks, &mut g.results, g.budget)?;
            }
            SetTask::JoinWith { key, val } => {
                finish_join_task(Some((key, val)), &mut g.results, g.budget)?;
            }
            SetTask::Join2 => finish_join_task(None, &mut g.results, g.budget)?,
        }
    }
    Ok(g.finish())
}

fn step_diff_run<K, V1, M1, V2, M2, O>(
    a: OptNode<K, V1, M1>,
    b: OptNode<K, V2, M2>,
    ord: &O,
    tasks: &mut Vec<SetTask<K, V1, M1, V2, M2, V1>>,
    results: &mut Vec<OptNode<K, V1, M1>>,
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
    let Some(a_ptr) = a else {
        release_opt(b, budget);
        results.push(None);
        return Ok(());
    };
    let Some(b_ptr) = b else {
        results.push(Some(a_ptr));
        return Ok(());
    };
    if node_size(Some(a_ptr)) >= node_size(Some(b_ptr)) {
        let sp = split_around_pivot(a_ptr, b_ptr, ord, budget)?;
        tasks.push(SetTask::Join2);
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
        if sp.other_val.is_some() {
            tasks.push(SetTask::Join2);
        } else {
            tasks.push(SetTask::JoinWith {
                key: sp.pivot_key,
                val: sp.pivot_val,
            });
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
