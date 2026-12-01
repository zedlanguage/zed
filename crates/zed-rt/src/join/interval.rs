//! Persistent `MaxEnd`-augmented PAM interval trees, output-sensitive
//! interval overlap joins, and canonical range-algebra set operations
//! (`union`, `intersection`, `difference`) in 100% safe Rust.

use std::cmp::Ordering;
use std::marker::PhantomData;

use crate::pam::PamTree;
use crate::pam_monoid::AugMonoid;
use crate::pam_node::{OptNode, node_ref, node_summary_ref};
use crate::pam_types::{PamBudget, PamError};

/// Closed or half-open interval boundary convention for overlap tests.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OverlapKind {
    /// Closed `[lo, hi]`: overlaps iff `lo1 <= hi2 && lo2 <= hi1`.
    Closed,
    /// Half-open `[lo, hi)`: non-empty iff `lo < hi`; overlaps iff `lo1 < hi2 && lo2 < hi1`.
    HalfOpen,
}

/// Returns `true` iff `[lo1, hi1]` and `[lo2, hi2]` overlap under `kind`.
#[inline]
#[must_use]
pub fn intervals_overlap<K: Ord>(lo1: &K, hi1: &K, lo2: &K, hi2: &K, kind: OverlapKind) -> bool {
    match kind {
        OverlapKind::Closed => lo1 <= hi1 && lo2 <= hi2 && lo1 <= hi2 && lo2 <= hi1,
        OverlapKind::HalfOpen => lo1 < hi1 && lo2 < hi2 && lo1 < hi2 && lo2 < hi1,
    }
}

/// Ordered key for an interval `[lo, hi]` with deterministic tie-breaker `id`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct IntervalKey<K> {
    /// Lower endpoint (primary sort key).
    pub lo: K,
    /// Upper endpoint (secondary sort key).
    pub hi: K,
    /// Deterministic tie-breaker distinguishing identical endpoint spans.
    pub id: u64,
}

impl<K> IntervalKey<K> {
    /// Creates an [`IntervalKey`].
    #[must_use]
    pub const fn new(lo: K, hi: K, id: u64) -> Self {
        Self { lo, hi, id }
    }
}

/// Associative augmentation monoid tracking the maximum upper endpoint `hi`
/// across every subtree of an [`IntervalTree`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct MaxEnd<K>(PhantomData<K>);

impl<K: Ord + Clone, V> AugMonoid<IntervalKey<K>, V> for MaxEnd<K> {
    type Summary = Option<K>;

    #[inline]
    fn identity() -> Option<K> {
        None
    }

    #[inline]
    fn from_entry(key: &IntervalKey<K>, _val: &V) -> Option<K> {
        Some(key.hi.clone())
    }

    #[inline]
    fn combine(left: &Option<K>, right: &Option<K>) -> Option<K> {
        match (left, right) {
            (None, r) => r.clone(),
            (l, None) => l.clone(),
            (Some(a), Some(b)) => Some(if a >= b { a.clone() } else { b.clone() }),
        }
    }
}

/// Persistent `WB(3, 2)` PAM interval tree augmented with [`MaxEnd`].
pub type IntervalTree<K, V> = PamTree<IntervalKey<K>, V, MaxEnd<K>>;

/// One matched pair emitted by an interval overlap join.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OverlapMatch<K, V1, V2> {
    /// Left interval key.
    pub left_key: IntervalKey<K>,
    /// Left associated value.
    pub left_val: V1,
    /// Right interval key.
    pub right_key: IntervalKey<K>,
    /// Right associated value.
    pub right_val: V2,
    /// Exact intersection lower endpoint `max(left.lo, right.lo)`.
    pub overlap_lo: K,
    /// Exact intersection upper endpoint `min(left.hi, right.hi)`.
    pub overlap_hi: K,
}

/// Queries all intervals in `tree` overlapping `[lo, hi]` under `kind` in
/// output-sensitive `O(k + log n)` time using iterative [`MaxEnd`] pruning.
pub fn query_overlaps<'a, K: Ord + Clone, V>(
    tree: &'a IntervalTree<K, V>,
    lo: &K,
    hi: &K,
    kind: OverlapKind,
    out: &mut Vec<(&'a IntervalKey<K>, &'a V)>,
) {
    if !is_nonempty_interval(lo, hi, kind) {
        return;
    }
    let Some(root) = tree.root else {
        return;
    };
    let mut stack = vec![(root, false)];
    while let Some((ptr, emit_self)) = stack.pop() {
        let n = node_ref(ptr);
        if emit_self {
            out.push((&n.key, &n.val));
            continue;
        }
        if !subtree_can_overlap(Some(ptr), lo, kind) {
            continue;
        }
        // Push right, then self, then left so pop visits left -> self -> right (exact ascending key order).
        let can_right = match kind {
            OverlapKind::Closed => n.key.lo <= *hi,
            OverlapKind::HalfOpen => n.key.lo < *hi,
        };
        if can_right
            && let Some(r) = n.right
            && subtree_can_overlap(Some(r), lo, kind)
        {
            stack.push((r, false));
        }
        if intervals_overlap(&n.key.lo, &n.key.hi, lo, hi, kind) {
            stack.push((ptr, true));
        }
        if let Some(l) = n.left
            && subtree_can_overlap(Some(l), lo, kind)
        {
            stack.push((l, false));
        }
    }
}

/// Overlap join between two [`IntervalTree`]s.
///
/// Automatically dispatches to `O(m log n + k)` [`MaxEnd`]-pruned probing when
/// one side is significantly smaller (`min * 16 < max`), and to an `O(n + m + k)`
/// iterative plane-sweep when sizes are comparable.
pub fn interval_overlap_join<K, V1, V2>(
    left: &IntervalTree<K, V1>,
    right: &IntervalTree<K, V2>,
    kind: OverlapKind,
) -> Vec<OverlapMatch<K, V1, V2>>
where
    K: Ord + Clone,
    V1: Clone,
    V2: Clone,
{
    let (nl, nr) = (left.len(), right.len());
    if nl == 0 || nr == 0 {
        return Vec::new();
    }
    if nl.saturating_mul(16) < nr {
        return probe_left_into_right(left, right, kind);
    }
    if nr.saturating_mul(16) < nl {
        return probe_right_into_left(left, right, kind);
    }
    sweep_overlap_join(left, right, kind)
}

fn probe_left_into_right<K, V1, V2>(
    left: &IntervalTree<K, V1>,
    right: &IntervalTree<K, V2>,
    kind: OverlapKind,
) -> Vec<OverlapMatch<K, V1, V2>>
where
    K: Ord + Clone,
    V1: Clone,
    V2: Clone,
{
    let mut out = Vec::new();
    let mut hits = Vec::new();
    for (lk, lv) in left.iter() {
        hits.clear();
        query_overlaps(right, &lk.lo, &lk.hi, kind, &mut hits);
        for &(rk, rv) in &hits {
            out.push(make_overlap_match(lk, lv, rk, rv));
        }
    }
    out
}

fn probe_right_into_left<K, V1, V2>(
    left: &IntervalTree<K, V1>,
    right: &IntervalTree<K, V2>,
    kind: OverlapKind,
) -> Vec<OverlapMatch<K, V1, V2>>
where
    K: Ord + Clone,
    V1: Clone,
    V2: Clone,
{
    let mut out = Vec::new();
    let mut hits = Vec::new();
    for (rk, rv) in right.iter() {
        hits.clear();
        query_overlaps(left, &rk.lo, &rk.hi, kind, &mut hits);
        for &(lk, lv) in &hits {
            out.push(make_overlap_match(lk, lv, rk, rv));
        }
    }
    out.sort_by(|a, b| {
        a.left_key
            .cmp(&b.left_key)
            .then_with(|| a.right_key.cmp(&b.right_key))
    });
    out
}

/// Iterative two-stream plane-sweep overlap join in `O(n + m + k)` for bounded
/// active overlap sets (deterministic `(left_key, right_key)` order).
fn sweep_overlap_join<K, V1, V2>(
    left: &IntervalTree<K, V1>,
    right: &IntervalTree<K, V2>,
    kind: OverlapKind,
) -> Vec<OverlapMatch<K, V1, V2>>
where
    K: Ord + Clone,
    V1: Clone,
    V2: Clone,
{
    let mut il = left.iter();
    let mut ir = right.iter();
    let mut next_l = il.next();
    let mut next_r = ir.next();
    let mut active_l: Vec<(&IntervalKey<K>, &V1)> = Vec::new();
    let mut active_r: Vec<(&IntervalKey<K>, &V2)> = Vec::new();
    let mut out = Vec::new();

    loop {
        if let Some((lk, lv)) = next_l
            && next_r.is_none_or(|(rk, _)| lk.lo <= rk.lo)
        {
            next_l = il.next();
            if is_nonempty_interval(&lk.lo, &lk.hi, kind) {
                prune_expired(&mut active_r, &lk.lo, kind);
                for &(rk, rv) in &active_r {
                    if intervals_overlap(&lk.lo, &lk.hi, &rk.lo, &rk.hi, kind) {
                        out.push(make_overlap_match(lk, lv, rk, rv));
                    }
                }
                active_l.push((lk, lv));
            }
        } else if let Some((rk, rv)) = next_r {
            next_r = ir.next();
            if is_nonempty_interval(&rk.lo, &rk.hi, kind) {
                prune_expired(&mut active_l, &rk.lo, kind);
                for &(lk, lv) in &active_l {
                    if intervals_overlap(&lk.lo, &lk.hi, &rk.lo, &rk.hi, kind) {
                        out.push(make_overlap_match(lk, lv, rk, rv));
                    }
                }
                active_r.push((rk, rv));
            }
        } else {
            break;
        }
    }
    out.sort_by(|a, b| {
        a.left_key
            .cmp(&b.left_key)
            .then_with(|| a.right_key.cmp(&b.right_key))
    });
    out
}

fn prune_expired<K: Ord, V>(
    active: &mut Vec<(&IntervalKey<K>, &V)>,
    cur_lo: &K,
    kind: OverlapKind,
) {
    active.retain(|(k, _)| match kind {
        OverlapKind::Closed => k.hi >= *cur_lo,
        OverlapKind::HalfOpen => k.hi > *cur_lo,
    });
}

fn make_overlap_match<K: Ord + Clone, V1: Clone, V2: Clone>(
    lk: &IntervalKey<K>,
    lv: &V1,
    rk: &IntervalKey<K>,
    rv: &V2,
) -> OverlapMatch<K, V1, V2> {
    let overlap_lo = if lk.lo >= rk.lo {
        lk.lo.clone()
    } else {
        rk.lo.clone()
    };
    let overlap_hi = if lk.hi <= rk.hi {
        lk.hi.clone()
    } else {
        rk.hi.clone()
    };
    OverlapMatch {
        left_key: lk.clone(),
        left_val: lv.clone(),
        right_key: rk.clone(),
        right_val: rv.clone(),
        overlap_lo,
        overlap_hi,
    }
}

#[inline]
fn is_nonempty_interval<K: Ord>(lo: &K, hi: &K, kind: OverlapKind) -> bool {
    match kind {
        OverlapKind::Closed => lo <= hi,
        OverlapKind::HalfOpen => lo < hi,
    }
}

#[inline]
fn subtree_can_overlap<K: Ord + Clone, V>(
    node: OptNode<IntervalKey<K>, V, MaxEnd<K>>,
    lo: &K,
    kind: OverlapKind,
) -> bool {
    match node_summary_ref::<IntervalKey<K>, V, MaxEnd<K>>(node) {
        Some(Some(max_hi)) => match kind {
            OverlapKind::Closed => max_hi >= lo,
            OverlapKind::HalfOpen => max_hi > lo,
        },
        _ => false,
    }
}

/// Canonicalizes a slice of half-open `[lo, hi)` intervals into disjoint,
/// sorted, coalesced intervals stored in a `MaxEnd`-augmented [`IntervalTree`].
pub fn canonical_half_open_ranges<K: Ord + Clone>(
    spans: &[(K, K)],
    budget: &mut Option<&mut PamBudget>,
) -> Result<IntervalTree<K, ()>, PamError> {
    let mut valid: Vec<(K, K)> = spans.iter().filter(|(lo, hi)| lo < hi).cloned().collect();
    valid.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    let mut merged: Vec<(IntervalKey<K>, ())> = Vec::new();
    for (lo, hi) in valid {
        if let Some((last, _)) = merged.last_mut()
            && lo <= last.hi
        {
            if hi > last.hi {
                last.hi = hi;
            }
            continue;
        }
        let id = merged.len() as u64;
        merged.push((IntervalKey::new(lo, hi, id), ()));
    }
    PamTree::from_sorted_budgeted(merged, budget)
}

/// Exact `O(n + m)` range-algebra intersection of two canonical half-open interval trees.
pub fn range_algebra_intersect<K: Ord + Clone>(
    a: &IntervalTree<K, ()>,
    b: &IntervalTree<K, ()>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<IntervalTree<K, ()>, PamError> {
    let mut ia = a.iter();
    let mut ib = b.iter();
    let mut cur_a = ia.next().map(|(k, _)| k);
    let mut cur_b = ib.next().map(|(k, _)| k);
    let mut out: Vec<(IntervalKey<K>, ())> = Vec::new();
    while let (Some(ka), Some(kb)) = (cur_a, cur_b) {
        let lo = if ka.lo >= kb.lo { &ka.lo } else { &kb.lo };
        let hi = if ka.hi <= kb.hi { &ka.hi } else { &kb.hi };
        if lo < hi {
            let id = out.len() as u64;
            out.push((IntervalKey::new(lo.clone(), hi.clone(), id), ()));
        }
        match ka.hi.cmp(&kb.hi) {
            Ordering::Less => cur_a = ia.next().map(|(k, _)| k),
            Ordering::Greater => cur_b = ib.next().map(|(k, _)| k),
            Ordering::Equal => {
                cur_a = ia.next().map(|(k, _)| k);
                cur_b = ib.next().map(|(k, _)| k);
            }
        }
    }
    PamTree::from_sorted_budgeted(out, budget)
}

/// Exact `O(n + m)` range-algebra union (coalesced) of two canonical half-open interval trees.
pub fn range_algebra_union<K: Ord + Clone>(
    a: &IntervalTree<K, ()>,
    b: &IntervalTree<K, ()>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<IntervalTree<K, ()>, PamError> {
    let mut ia = a.iter();
    let mut ib = b.iter();
    let mut cur_a = ia.next().map(|(k, _)| k);
    let mut cur_b = ib.next().map(|(k, _)| k);
    let mut out: Vec<(IntervalKey<K>, ())> = Vec::new();
    loop {
        let next = match (cur_a, cur_b) {
            (Some(ka), Some(kb)) if ka.lo <= kb.lo => {
                cur_a = ia.next().map(|(k, _)| k);
                ka
            }
            (Some(_), Some(kb)) | (None, Some(kb)) => {
                cur_b = ib.next().map(|(k, _)| k);
                kb
            }
            (Some(ka), None) => {
                cur_a = ia.next().map(|(k, _)| k);
                ka
            }
            (None, None) => break,
        };
        if let Some((last, _)) = out.last_mut()
            && next.lo <= last.hi
        {
            if next.hi > last.hi {
                last.hi = next.hi.clone();
            }
            continue;
        }
        let id = out.len() as u64;
        out.push((IntervalKey::new(next.lo.clone(), next.hi.clone(), id), ()));
    }
    PamTree::from_sorted_budgeted(out, budget)
}

/// Exact `O(n + m)` range-algebra difference (`a \ b`) of two canonical half-open interval trees.
pub fn range_algebra_difference<K: Ord + Clone>(
    a: &IntervalTree<K, ()>,
    b: &IntervalTree<K, ()>,
    budget: &mut Option<&mut PamBudget>,
) -> Result<IntervalTree<K, ()>, PamError> {
    let mut ib = b.iter();
    let mut cur_b = ib.next().map(|(k, _)| k);
    let mut out: Vec<(IntervalKey<K>, ())> = Vec::new();
    for (ka, _) in a.iter() {
        let mut lo = ka.lo.clone();
        while let Some(kb) = cur_b {
            if kb.hi <= lo {
                cur_b = ib.next().map(|(k, _)| k);
                continue;
            }
            if kb.lo >= ka.hi {
                break;
            }
            if kb.lo > lo {
                let id = out.len() as u64;
                out.push((IntervalKey::new(lo.clone(), kb.lo.clone(), id), ()));
            }
            if kb.hi >= ka.hi {
                lo = ka.hi.clone();
                break;
            }
            lo = kb.hi.clone();
            cur_b = ib.next().map(|(k, _)| k);
        }
        if lo < ka.hi {
            let id = out.len() as u64;
            out.push((IntervalKey::new(lo, ka.hi.clone(), id), ()));
        }
    }
    PamTree::from_sorted_budgeted(out, budget)
}
