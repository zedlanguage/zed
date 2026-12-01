//! Full 15-form three-region relational join catalog (`design/03-03 §3.5`),
//! typed [`JoinEntry`] joins, and canonical `AssertEmpty` priority ordering.

use std::cmp::Ordering;

use crate::pam::PamTree;
use crate::pam_iter::PamIter;
use crate::pam_monoid::{AugMonoid, SizeOnly};
use crate::pam_node::OptNode;
use crate::pam_types::{
    Join3Policy, JoinRegion, PamBudget, PamError, PamOrder, RegionPolicy, StdOrd,
};

/// Value discriminant emitted by typed heterogeneous three-region joins.
///
/// Explicitly separates outer key absence (`LeftOnly` / `RightOnly`) from
/// present entries whose stored value happens to be `None` (`Both(v1, None)`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum JoinEntry<V1, V2> {
    /// Key present only in the left input (`dom(A) \ dom(B)`).
    LeftOnly(V1),
    /// Key present in both inputs (`dom(A) ∩ dom(B)`).
    Both(V1, V2),
    /// Key present only in the right input (`dom(B) \ dom(A)`).
    RightOnly(V2),
}

/// Named classification of all 15 meaningful three-region join triples
/// (`design/03-03 §3.5`), plus [`Self::Degenerate`] for the remaining 12 triples.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Join3Kind {
    /// `(#drop, #keep, #drop)` — keys in both inputs.
    Inner,
    /// `(#assertEmpty, #keep, #assertEmpty)` — exact keyspace equality (`zip`).
    Zip,
    /// `(#assertEmpty, #keep, #drop)` — foreign-key inner (`dom(A) ⊆ dom(B)`).
    ForeignKeyInner,
    /// `(#drop, #keep, #assertEmpty)` — right foreign-key inner (`dom(B) ⊆ dom(A)`).
    RightForeignKeyInner,
    /// `(#keep, #keep, #drop)` — left outer join.
    Left,
    /// `(#keep, #keep, #assertEmpty)` — asserted left join (`dom(B) ⊆ dom(A)`).
    AssertedLeft,
    /// `(#drop, #keep, #keep)` — right outer join.
    Right,
    /// `(#assertEmpty, #keep, #keep)` — asserted right join (`dom(A) ⊆ dom(B)`).
    AssertedRight,
    /// `(#keep, #keep, #keep)` — full outer join.
    Outer,
    /// `(#keep, #drop, #drop)` — left anti-join (`A \ B`).
    LeftAnti,
    /// `(#drop, #drop, #keep)` — right anti-join (`B \ A`).
    RightAnti,
    /// `(#keep, #drop, #assertEmpty)` — subset difference (`dom(B) ⊆ dom(A)`, keep `A \ B`).
    LeftDiffSubset,
    /// `(#assertEmpty, #drop, #keep)` — right subset difference (`dom(A) ⊆ dom(B)`, keep `B \ A`).
    RightDiffSubset,
    /// `(#keep, #drop, #keep)` — symmetric difference (`(A \ B) ∪ (B \ A)`).
    SymmetricDiff,
    /// `(#keep, #assertEmpty, #keep)` — disjoint union (`A ⊎ B`).
    DisjointUnion,
    /// One of the 12 degenerate triples (keeps nothing, forces an operand empty, or ignores one operand).
    Degenerate,
}

impl Join3Kind {
    /// All 15 meaningful relational join kinds in canonical catalog order.
    pub const ALL_MEANINGFUL: [Self; 15] = [
        Self::Inner,
        Self::Zip,
        Self::ForeignKeyInner,
        Self::RightForeignKeyInner,
        Self::Left,
        Self::AssertedLeft,
        Self::Right,
        Self::AssertedRight,
        Self::Outer,
        Self::LeftAnti,
        Self::RightAnti,
        Self::LeftDiffSubset,
        Self::RightDiffSubset,
        Self::SymmetricDiff,
        Self::DisjointUnion,
    ];
}

/// Constructs the [`Join3Policy`] for any of the 15 meaningful [`Join3Kind`]s.
#[must_use]
pub const fn policy_for_kind(kind: Join3Kind) -> Join3Policy {
    use RegionPolicy::{AssertEmpty as AE, Drop as D, Keep as K};
    let (l, b, r) = match kind {
        Join3Kind::Inner => (D, K, D),
        Join3Kind::Zip => (AE, K, AE),
        Join3Kind::ForeignKeyInner => (AE, K, D),
        Join3Kind::RightForeignKeyInner => (D, K, AE),
        Join3Kind::Left => (K, K, D),
        Join3Kind::AssertedLeft => (K, K, AE),
        Join3Kind::Right => (D, K, K),
        Join3Kind::AssertedRight => (AE, K, K),
        Join3Kind::Outer => (K, K, K),
        Join3Kind::LeftAnti => (K, D, D),
        Join3Kind::RightAnti => (D, D, K),
        Join3Kind::LeftDiffSubset => (K, D, AE),
        Join3Kind::RightDiffSubset => (AE, D, K),
        Join3Kind::SymmetricDiff => (K, D, K),
        Join3Kind::DisjointUnion => (K, AE, K),
        Join3Kind::Degenerate => (D, D, D),
    };
    Join3Policy {
        left_only: l,
        both: b,
        right_only: r,
    }
}

/// Classifies any [`Join3Policy`] triple into its [`Join3Kind`].
#[must_use]
pub const fn classify_join3(policy: Join3Policy) -> Join3Kind {
    use RegionPolicy::{AssertEmpty as AE, Drop as D, Keep as K};
    match (policy.left_only, policy.both, policy.right_only) {
        (D, K, D) => Join3Kind::Inner,
        (AE, K, AE) => Join3Kind::Zip,
        (AE, K, D) => Join3Kind::ForeignKeyInner,
        (D, K, AE) => Join3Kind::RightForeignKeyInner,
        (K, K, D) => Join3Kind::Left,
        (K, K, AE) => Join3Kind::AssertedLeft,
        (D, K, K) => Join3Kind::Right,
        (AE, K, K) => Join3Kind::AssertedRight,
        (K, K, K) => Join3Kind::Outer,
        (K, D, D) => Join3Kind::LeftAnti,
        (D, D, K) => Join3Kind::RightAnti,
        (K, D, AE) => Join3Kind::LeftDiffSubset,
        (AE, D, K) => Join3Kind::RightDiffSubset,
        (K, D, K) => Join3Kind::SymmetricDiff,
        (K, AE, K) => Join3Kind::DisjointUnion,
        _ => Join3Kind::Degenerate,
    }
}

/// Typed heterogeneous three-region join returning [`JoinEntry<V1, V2>`] so
/// missing keys are never conflated with stored `None` values.
pub fn join3_entries_by_budgeted<K, V1, M1, V2, M2, O>(
    a: &PamTree<K, V1, M1>,
    b: &PamTree<K, V2, M2>,
    ord: &O,
    policy: Join3Policy,
    budget: &mut Option<&mut PamBudget>,
) -> Result<PamTree<K, JoinEntry<V1, V2>, SizeOnly>, PamError>
where
    K: Clone,
    V1: Clone,
    V2: Clone,
    M1: AugMonoid<K, V1>,
    M2: AugMonoid<K, V2>,
    O: PamOrder<K>,
{
    PamTree::join3_by_budgeted(
        a,
        b,
        ord,
        policy,
        |_, v1| JoinEntry::LeftOnly(v1.clone()),
        |_, v1, v2| JoinEntry::Both(v1.clone(), v2.clone()),
        |_, v2| JoinEntry::RightOnly(v2.clone()),
        budget,
    )
}

/// Typed heterogeneous three-region join under [`StdOrd`].
pub fn join3_entries<K, V1, M1, V2, M2>(
    a: &PamTree<K, V1, M1>,
    b: &PamTree<K, V2, M2>,
    policy: Join3Policy,
) -> Result<PamTree<K, JoinEntry<V1, V2>, SizeOnly>, PamError>
where
    K: Ord + Clone,
    V1: Clone,
    V2: Clone,
    M1: AugMonoid<K, V1>,
    M2: AugMonoid<K, V2>,
{
    join3_entries_by_budgeted(a, b, &StdOrd, policy, &mut None)
}

pub(crate) fn scan_pair_for_earlier_region<K, V1, M1, V2, M2, O>(
    a: OptNode<K, V1, M1>,
    b: OptNode<K, V2, M2>,
    ord: &O,
    policy: Join3Policy,
    hit: JoinRegion,
) -> Result<JoinRegion, PamError>
where
    M1: AugMonoid<K, V1>,
    M2: AugMonoid<K, V2>,
    O: PamOrder<K>,
{
    let mut ia = PamIter::new(a);
    let mut ib = PamIter::new(b);
    let mut ka = ia.next().map(|(k, _)| k);
    let mut kb = ib.next().map(|(k, _)| k);
    let mut has_both = false;
    while let (Some(ak), Some(bk)) = (ka, kb) {
        match ord.cmp_keys(ak, bk)? {
            Ordering::Less => {
                if policy.left_only == RegionPolicy::AssertEmpty {
                    return Ok(JoinRegion::LeftOnly);
                }
                ka = ia.next().map(|(k, _)| k);
            }
            Ordering::Equal => {
                has_both = true;
                ka = ia.next().map(|(k, _)| k);
                kb = ib.next().map(|(k, _)| k);
            }
            Ordering::Greater => kb = ib.next().map(|(k, _)| k),
        }
    }
    if ka.is_some() && policy.left_only == RegionPolicy::AssertEmpty {
        return Ok(JoinRegion::LeftOnly);
    }
    if has_both && policy.both == RegionPolicy::AssertEmpty {
        return Ok(JoinRegion::Both);
    }
    Ok(hit)
}

/// Canonicalizes an `AssertEmpty` error against two borrowed PAM roots in
/// deterministic `LeftOnly < Both < RightOnly` priority order.
pub fn canonicalize_region_error_by<K, V1, M1, V2, M2, O>(
    a: &PamTree<K, V1, M1>,
    b: &PamTree<K, V2, M2>,
    ord: &O,
    policy: Join3Policy,
    hit: JoinRegion,
) -> Result<JoinRegion, PamError>
where
    M1: AugMonoid<K, V1>,
    M2: AugMonoid<K, V2>,
    O: PamOrder<K>,
{
    if hit == JoinRegion::LeftOnly
        || (policy.left_only != RegionPolicy::AssertEmpty
            && (hit == JoinRegion::Both || policy.both != RegionPolicy::AssertEmpty))
    {
        return Ok(hit);
    }
    scan_pair_for_earlier_region(a.root, b.root, ord, policy, hit)
}
