//! Parallel reductions directly over persistent `WB(3, 2)` [`Seq`] and
//! [`PamTree`] collections, exploiting cached [`AugMonoid`] subtree summaries
//! when valid and zero-clone borrowed element views otherwise.

#![forbid(unsafe_code)]

use crate::heartbeat::{HeartbeatScheduler, WorkerCtx, canonical_tree_split};
use crate::pam::PamTree;
use crate::pam_f64::ExactF64Sum;
use crate::pam_monoid::AugMonoid;
use crate::pam_node::{NodePtr, node_key_ref, node_ref, node_val_ref};
use crate::par_fold::{MAX_CANON_DEPTH, par_fold_map_ctx, try_par_fold_map_ctx};
use crate::par_fold_f64::{
    F64ReduceOp, par_fold_f64_canonical, par_fold_f64_compensated, par_fold_f64_exact,
};
use crate::seq::Seq;

/// Returns the total cached [`AugMonoid`] summary of `seq` in **`O(1)` time and
/// zero allocations** (`M::identity()` when empty).
#[inline]
#[must_use]
pub fn par_fold_seq_cached<V, M: AugMonoid<(), V>>(seq: &Seq<V, M>) -> M::Summary {
    seq.summary()
}

/// Returns the cached [`AugMonoid`] summary of `seq[start..end]` in **`O(log n)`
/// time and zero allocations**, exploiting `WB(3, 2)` subtree summaries
/// (`M::identity()` when `start >= end`).
#[inline]
#[must_use]
pub fn par_fold_seq_range_summary<V, M: AugMonoid<(), V>>(
    seq: &Seq<V, M>,
    start: u64,
    end: u64,
) -> M::Summary {
    seq.range_summary(start, end)
}

/// Returns the total cached [`AugMonoid`] summary of `tree` in **`O(1)` time
/// and zero allocations** (`M::identity()` when empty).
#[inline]
#[must_use]
pub fn par_fold_pam_cached<K, V, M: AugMonoid<K, V>>(tree: &PamTree<K, V, M>) -> M::Summary {
    tree.summary()
}

/// Returns the exact nearest-even IEEE-754 sum of a `Seq<f64, ExactF64Sum>` in
/// **`O(1)` time and zero allocations** directly from its cached 34-limb root
/// superaccumulator.
#[inline]
#[must_use]
pub fn par_fold_seq_exact_cached(seq: &Seq<f64, ExactF64Sum>) -> f64 {
    seq.summary().to_f64()
}

/// Reduces `seq` in parallel over `sched`, exploiting `WB(3, 2)` tree structure
/// and cached [`AugMonoid`] subtree summaries wherever `try_summary` returns
/// `Some(r)`.
///
/// - When `try_summary` accepts the root summary, returns immediately in **`O(1)`
///   time and zero heap allocations**.
/// - Otherwise iteratively prunes every qualifying `WB(3, 2)` subtree in `O(1)`
///   and reduces the surviving frontier in parallel on `sched` without cloning
///   element payloads or requiring `R: Clone`.
pub fn par_fold_seq<V, M, R, S, F, C>(
    sched: &HeartbeatScheduler,
    seq: &Seq<V, M>,
    identity: R,
    try_summary: &S,
    map: &F,
    combine: &C,
) -> R
where
    V: Sync,
    M: AugMonoid<(), V>,
    R: Send,
    S: Fn(&M::Summary, u64) -> Option<R>,
    F: Fn(&V) -> R + Sync,
    C: Fn(R, R) -> R + Sync,
{
    par_fold_pam(
        sched,
        &seq.tree,
        identity,
        try_summary,
        &|&(), v| map(v),
        combine,
    )
}

/// Reduces `tree` in parallel over `sched`, exploiting `WB(3, 2)` tree structure
/// and cached [`AugMonoid`] subtree summaries wherever `try_summary` returns
/// `Some(r)`.
pub fn par_fold_pam<K, V, M, R, S, F, C>(
    sched: &HeartbeatScheduler,
    tree: &PamTree<K, V, M>,
    identity: R,
    try_summary: &S,
    map: &F,
    combine: &C,
) -> R
where
    K: Sync,
    V: Sync,
    M: AugMonoid<K, V>,
    R: Send,
    S: Fn(&M::Summary, u64) -> Option<R>,
    F: Fn(&K, &V) -> R + Sync,
    C: Fn(R, R) -> R + Sync,
{
    let Some(root) = tree.root else {
        return identity;
    };
    let root_body = node_ref(root);
    if let Some(cached) = try_summary(&root_body.summary, root_body.size) {
        return cached;
    }
    let mut items = collect_pruned_frontier(root, try_summary);
    sched
        .scope(|ctx| reduce_frontier_ctx(ctx, &mut items, map, combine))
        .unwrap_or(identity)
}

/// Parallel map-reduce over all `(key, val)` entries of `tree` in ascending key
/// order on Zed's exact canonical tree without cloning keys or values.
pub fn par_fold_pam_map<K, V, M, R, F, C>(
    sched: &HeartbeatScheduler,
    tree: &PamTree<K, V, M>,
    identity: R,
    map: &F,
    combine: &C,
) -> R
where
    K: Sync,
    V: Sync,
    M: AugMonoid<K, V>,
    R: Send,
    F: Fn(&K, &V) -> R + Sync,
    C: Fn(R, R) -> R + Sync,
{
    if tree.is_empty() {
        return identity;
    }
    let refs: Vec<(&K, &V)> = tree.iter().collect();
    sched.scope(|ctx| par_fold_map_ctx(ctx, &refs, identity, &|&(k, v)| map(k, v), combine))
}

/// Parallel canonical binary-decomposition reduction over `seq` (`p = max 2^k < n`),
/// bit-identical to [`crate::par_fold_canonical_tree`] over the equivalent slice.
pub fn par_fold_seq_canonical<V, M, C>(
    sched: &HeartbeatScheduler,
    seq: &Seq<V, M>,
    identity: V,
    combine: &C,
) -> V
where
    V: Clone + Send + Sync,
    M: AugMonoid<(), V>,
    C: Fn(V, V) -> V + Sync,
{
    par_fold_seq_map(sched, seq, identity, &Clone::clone, combine)
}

/// Fused parallel canonical map-reduce over `seq` without cloning elements.
pub fn par_fold_seq_map<V, M, R, F, C>(
    sched: &HeartbeatScheduler,
    seq: &Seq<V, M>,
    identity: R,
    map: &F,
    combine: &C,
) -> R
where
    V: Sync,
    M: AugMonoid<(), V>,
    R: Send,
    F: Fn(&V) -> R + Sync,
    C: Fn(R, R) -> R + Sync,
{
    if seq.is_empty() {
        return identity;
    }
    let refs: Vec<&V> = seq.iter().collect();
    sched.scope(|ctx| par_fold_map_ctx(ctx, &refs, identity, &|&v| map(v), combine))
}

/// Fallible parallel canonical reduction over `seq` with strictly left-most
/// error and panic determinism across all worker counts and schedules.
pub fn try_par_fold_seq_canonical<V, M, R, E, F, C>(
    sched: &HeartbeatScheduler,
    seq: &Seq<V, M>,
    identity: R,
    map: &F,
    combine: &C,
) -> Result<R, E>
where
    V: Sync,
    M: AugMonoid<(), V>,
    R: Send,
    E: Send,
    F: Fn(&V) -> Result<R, E> + Sync,
    C: Fn(R, R) -> Result<R, E> + Sync,
{
    if seq.is_empty() {
        return Ok(identity);
    }
    let refs: Vec<&V> = seq.iter().collect();
    sched.scope(|ctx| try_par_fold_map_ctx(ctx, &refs, identity, &|&v| map(v), combine))
}

/// Parallel canonical `f64` reduction over any `Seq<f64, M>`, bit-identical to
/// [`par_fold_f64_canonical`] over `seq.to_vec()`.
#[must_use]
pub fn par_fold_seq_f64_canonical<M: AugMonoid<(), f64>>(
    sched: &HeartbeatScheduler,
    seq: &Seq<f64, M>,
    op: F64ReduceOp,
) -> Option<f64> {
    if seq.is_empty() {
        return op.empty_identity();
    }
    let vals: Vec<f64> = seq.iter().copied().collect();
    par_fold_f64_canonical(sched, &vals, op)
}

/// Parallel Neumaier compensated `f64` summation over any `Seq<f64, M>`,
/// bit-identical to [`par_fold_f64_compensated`] over `seq.to_vec()`.
#[must_use]
pub fn par_fold_seq_f64_compensated<M: AugMonoid<(), f64>>(
    sched: &HeartbeatScheduler,
    seq: &Seq<f64, M>,
) -> f64 {
    if seq.is_empty() {
        return -0.0;
    }
    let vals: Vec<f64> = seq.iter().copied().collect();
    par_fold_f64_compensated(sched, &vals)
}

/// Parallel exact 34-limb superaccumulator `f64` summation over any `Seq<f64, M>`.
///
/// For `Seq<f64, ExactF64Sum>`, prefer [`par_fold_seq_exact_cached`] for `O(1)`
/// zero-allocation lookup from the cached root summary.
#[must_use]
pub fn par_fold_seq_f64_exact<M: AugMonoid<(), f64>>(
    sched: &HeartbeatScheduler,
    seq: &Seq<f64, M>,
) -> f64 {
    if seq.is_empty() {
        return -0.0;
    }
    let vals: Vec<f64> = seq.iter().copied().collect();
    par_fold_f64_exact(sched, &vals)
}

enum PruneStep<K, V, M: AugMonoid<K, V>> {
    Visit(NodePtr<K, V, M>),
    EmitEntry(NodePtr<K, V, M>),
}

enum TreeWorkItem<'a, K, V, R> {
    Cached(R),
    Entry(&'a K, &'a V),
}

fn collect_pruned_frontier<'a, K, V, M, R, S>(
    root: NodePtr<K, V, M>,
    try_summary: &S,
) -> Vec<Option<TreeWorkItem<'a, K, V, R>>>
where
    M: AugMonoid<K, V>,
    S: Fn(&M::Summary, u64) -> Option<R>,
{
    let mut stack = vec![PruneStep::Visit(root)];
    let mut out = Vec::new();
    while let Some(step) = stack.pop() {
        match step {
            PruneStep::EmitEntry(ptr) => {
                out.push(Some(TreeWorkItem::Entry(
                    node_key_ref(ptr),
                    node_val_ref(ptr),
                )));
            }
            PruneStep::Visit(ptr) => {
                let n = node_ref(ptr);
                if let Some(cached) = try_summary(&n.summary, n.size) {
                    out.push(Some(TreeWorkItem::Cached(cached)));
                } else {
                    if let Some(r) = n.right {
                        stack.push(PruneStep::Visit(r));
                    }
                    stack.push(PruneStep::EmitEntry(ptr));
                    if let Some(l) = n.left {
                        stack.push(PruneStep::Visit(l));
                    }
                }
            }
        }
    }
    out
}

enum FrontierFrame<'a, 'b, K, V, R> {
    RightPending(&'a mut [Option<TreeWorkItem<'b, K, V, R>>]),
    LeftReady(Option<R>),
}

fn eval_frontier_leaf<K, V, R, F>(item: TreeWorkItem<'_, K, V, R>, map: &F) -> R
where
    F: Fn(&K, &V) -> R,
{
    match item {
        TreeWorkItem::Cached(r) => r,
        TreeWorkItem::Entry(k, v) => map(k, v),
    }
}

fn reduce_frontier_ctx<'b, K, V, R, F, C>(
    ctx: &WorkerCtx<'_>,
    slice: &mut [Option<TreeWorkItem<'b, K, V, R>>],
    map: &F,
    combine: &C,
) -> Option<R>
where
    K: Sync,
    V: Sync,
    R: Send,
    F: Fn(&K, &V) -> R + Sync,
    C: Fn(R, R) -> R + Sync,
{
    let mut frames: [Option<FrontierFrame<'_, 'b, K, V, R>>; MAX_CANON_DEPTH] =
        [const { None }; MAX_CANON_DEPTH];
    let mut sp = 0usize;
    let mut cur_slice = slice;
    loop {
        let mut cur_val = loop {
            if cur_slice.len() <= 1 {
                break cur_slice
                    .first_mut()
                    .and_then(Option::take)
                    .map(|item| eval_frontier_leaf(item, map));
            }
            let p = canonical_tree_split(cur_slice.len());
            let (left, right) = cur_slice.split_at_mut(p);
            if ctx.should_promote_coarse(right.len()) {
                let (lo, ro) = ctx.join_forced_promote(
                    |c| reduce_frontier_ctx(c, left, map, combine),
                    |c| reduce_frontier_ctx(c, right, map, combine),
                );
                break lo.zip(ro).map(|(l, r)| combine(l, r));
            }
            ctx.record_inline_join();
            frames[sp] = Some(FrontierFrame::RightPending(right));
            sp += 1;
            cur_slice = left;
        };
        loop {
            if sp == 0 {
                return cur_val;
            }
            sp -= 1;
            if let Some(frame) = frames[sp].take() {
                match frame {
                    FrontierFrame::LeftReady(left_val) => {
                        cur_val = left_val.zip(cur_val).map(|(l, r)| combine(l, r));
                    }
                    FrontierFrame::RightPending(right_slice) => {
                        frames[sp] = Some(FrontierFrame::LeftReady(cur_val));
                        sp += 1;
                        cur_slice = right_slice;
                        break;
                    }
                }
            }
        }
    }
}
