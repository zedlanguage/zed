//! Core static join algebra types: 3-region policy catalog, n-way join
//! shapes, structural diff modes, region presence lattice, and framed BLAKE3
//! hashing helpers (`design/03-03 §3.5`, `design/04-01 §3.2`).

use zed_hash::Hasher;
use zed_span::Span;
use zed_types::TypeId;

use crate::order::SeqOrderFact;

/// Venn region discriminant of a binary three-region relational join.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum JoinRegion {
    /// Keys present only in the left input (`dom(A) \ dom(B)`).
    LeftOnly,
    /// Keys present in both inputs (`dom(A) ∩ dom(B)`).
    Both,
    /// Keys present only in the right input (`dom(B) \ dom(A)`).
    RightOnly,
}

impl JoinRegion {
    /// Returns the human-readable name of this Venn region.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::LeftOnly => "left-only (dom(A) \\ dom(B))",
            Self::Both => "both (dom(A) & dom(B))",
            Self::RightOnly => "right-only (dom(B) \\ dom(A))",
        }
    }
}

/// Handling policy for one Venn region in [`Join3Policy`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RegionPolicy {
    /// Emit entries falling in this region.
    Keep,
    /// Omit entries falling in this region.
    Drop,
    /// Require this region to be empty (statically discharged or runtime `#assertEmpty`).
    AssertEmpty,
}

impl RegionPolicy {
    pub(crate) const fn hash_tag(self) -> u8 {
        match self {
            Self::Keep => 1,
            Self::Drop => 2,
            Self::AssertEmpty => 3,
        }
    }
}

/// Three-region relational join policy triple `(left_only, both, right_only)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Join3Policy {
    /// Policy for `dom(A) \ dom(B)`.
    pub left_only: RegionPolicy,
    /// Policy for `dom(A) ∩ dom(B)`.
    pub both: RegionPolicy,
    /// Policy for `dom(B) \ dom(A)`.
    pub right_only: RegionPolicy,
}

impl Join3Policy {
    /// Constructs a policy triple from explicit region policies.
    #[must_use]
    pub const fn new(
        left_only: RegionPolicy,
        both: RegionPolicy,
        right_only: RegionPolicy,
    ) -> Self {
        Self {
            left_only,
            both,
            right_only,
        }
    }

    /// `(#drop, #keep, #drop)` — inner join.
    #[must_use]
    pub const fn inner_join() -> Self {
        Self::new(RegionPolicy::Drop, RegionPolicy::Keep, RegionPolicy::Drop)
    }

    /// `(#assertEmpty, #keep, #assertEmpty)` — exact keyspace equality (`zip`).
    #[must_use]
    pub const fn zip() -> Self {
        Self::new(
            RegionPolicy::AssertEmpty,
            RegionPolicy::Keep,
            RegionPolicy::AssertEmpty,
        )
    }

    /// `(#assertEmpty, #keep, #drop)` — foreign-key inner (`dom(A) ⊆ dom(B)`).
    #[must_use]
    pub const fn foreign_key_inner() -> Self {
        Self::new(
            RegionPolicy::AssertEmpty,
            RegionPolicy::Keep,
            RegionPolicy::Drop,
        )
    }

    /// `(#drop, #keep, #assertEmpty)` — right foreign-key inner (`dom(B) ⊆ dom(A)`).
    #[must_use]
    pub const fn right_foreign_key_inner() -> Self {
        Self::new(
            RegionPolicy::Drop,
            RegionPolicy::Keep,
            RegionPolicy::AssertEmpty,
        )
    }

    /// `(#keep, #keep, #drop)` — left outer join.
    #[must_use]
    pub const fn left_join() -> Self {
        Self::new(RegionPolicy::Keep, RegionPolicy::Keep, RegionPolicy::Drop)
    }

    /// `(#keep, #keep, #assertEmpty)` — asserted left join (`dom(B) ⊆ dom(A)`).
    #[must_use]
    pub const fn asserted_left_join() -> Self {
        Self::new(
            RegionPolicy::Keep,
            RegionPolicy::Keep,
            RegionPolicy::AssertEmpty,
        )
    }

    /// `(#drop, #keep, #keep)` — right outer join.
    #[must_use]
    pub const fn right_join() -> Self {
        Self::new(RegionPolicy::Drop, RegionPolicy::Keep, RegionPolicy::Keep)
    }

    /// `(#assertEmpty, #keep, #keep)` — asserted right join (`dom(A) ⊆ dom(B)`).
    #[must_use]
    pub const fn asserted_right_join() -> Self {
        Self::new(
            RegionPolicy::AssertEmpty,
            RegionPolicy::Keep,
            RegionPolicy::Keep,
        )
    }

    /// `(#keep, #keep, #keep)` — full outer join.
    #[must_use]
    pub const fn outer_join() -> Self {
        Self::new(RegionPolicy::Keep, RegionPolicy::Keep, RegionPolicy::Keep)
    }

    /// `(#keep, #drop, #drop)` — left anti-join (`A \ B`).
    #[must_use]
    pub const fn left_anti_join() -> Self {
        Self::new(RegionPolicy::Keep, RegionPolicy::Drop, RegionPolicy::Drop)
    }

    /// `(#drop, #drop, #keep)` — right anti-join (`B \ A`).
    #[must_use]
    pub const fn right_anti_join() -> Self {
        Self::new(RegionPolicy::Drop, RegionPolicy::Drop, RegionPolicy::Keep)
    }

    /// `(#keep, #drop, #assertEmpty)` — subset difference (`dom(B) ⊆ dom(A)`, keep `A \ B`).
    #[must_use]
    pub const fn left_diff_subset() -> Self {
        Self::new(
            RegionPolicy::Keep,
            RegionPolicy::Drop,
            RegionPolicy::AssertEmpty,
        )
    }

    /// `(#assertEmpty, #drop, #keep)` — right subset difference (`dom(A) ⊆ dom(B)`, keep `B \ A`).
    #[must_use]
    pub const fn right_diff_subset() -> Self {
        Self::new(
            RegionPolicy::AssertEmpty,
            RegionPolicy::Drop,
            RegionPolicy::Keep,
        )
    }

    /// `(#keep, #drop, #keep)` — symmetric difference.
    #[must_use]
    pub const fn symmetric_diff() -> Self {
        Self::new(RegionPolicy::Keep, RegionPolicy::Drop, RegionPolicy::Keep)
    }

    /// `(#keep, #assertEmpty, #keep)` — disjoint union (`⊎`).
    #[must_use]
    pub const fn disjoint_union() -> Self {
        Self::new(
            RegionPolicy::Keep,
            RegionPolicy::AssertEmpty,
            RegionPolicy::Keep,
        )
    }

    /// Classifies this policy into one of the 15 meaningful named joins or [`Join3Kind::Degenerate`].
    #[must_use]
    pub const fn classify(self) -> Join3Kind {
        use RegionPolicy::{AssertEmpty as AE, Drop as D, Keep as K};
        match (self.left_only, self.both, self.right_only) {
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
}

/// Named classification of all 15 meaningful three-region joins (`design/03-03 §3.5`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Join3Kind {
    /// `(#drop, #keep, #drop)`
    Inner,
    /// `(#assertEmpty, #keep, #assertEmpty)`
    Zip,
    /// `(#assertEmpty, #keep, #drop)`
    ForeignKeyInner,
    /// `(#drop, #keep, #assertEmpty)`
    RightForeignKeyInner,
    /// `(#keep, #keep, #drop)`
    Left,
    /// `(#keep, #keep, #assertEmpty)`
    AssertedLeft,
    /// `(#drop, #keep, #keep)`
    Right,
    /// `(#assertEmpty, #keep, #keep)`
    AssertedRight,
    /// `(#keep, #keep, #keep)`
    Outer,
    /// `(#keep, #drop, #drop)`
    LeftAnti,
    /// `(#drop, #drop, #keep)`
    RightAnti,
    /// `(#keep, #drop, #assertEmpty)`
    LeftDiffSubset,
    /// `(#assertEmpty, #drop, #keep)`
    RightDiffSubset,
    /// `(#keep, #drop, #keep)`
    SymmetricDiff,
    /// `(#keep, #assertEmpty, #keep)`
    DisjointUnion,
    /// One of the 12 degenerate triples.
    Degenerate,
}

/// Static occupancy classification of a Venn region after domain reasoning.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RegionPresence {
    /// Statically proved empty (`P_r == never`).
    Empty,
    /// May be empty or non-empty at runtime (`G_r == never && P_r != never`).
    Maybe,
    /// Statically guaranteed non-empty (`G_r != never`).
    Guaranteed,
}

impl RegionPresence {
    pub(crate) const fn hash_tag(self) -> u8 {
        match self {
            Self::Empty => 0,
            Self::Maybe => 1,
            Self::Guaranteed => 2,
        }
    }
}

/// Absence marker used in outer joins when a side may lack a key.
///
/// Follows `design/03-03 §3.5`: if the value type already inhabits `#none`,
/// outer absence uses `#notFound` so stored `#none` and absent keys stay distinct.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AbsenceTag {
    /// Outer absence eliminated statically (missing region is provably empty).
    Omitted,
    /// Standard `#none` absence atom (value type is disjoint from `#none`).
    NoneAtom,
    /// Outer `#notFound` atom (value type already inhabits `#none`).
    NotFoundAtom,
}

impl AbsenceTag {
    pub(crate) const fn hash_tag(self) -> u8 {
        match self {
            Self::Omitted => 0,
            Self::NoneAtom => 1,
            Self::NotFoundAtom => 2,
        }
    }
}

/// N-way relational join semantics over `k >= 2` inputs.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NWayJoinKind {
    /// Keys present in every input (`⋂ dom(R_i)`).
    Inner,
    /// Exact keyspace equality across all inputs (`dom(R_0) == ... == dom(R_{k-1})`).
    Zip,
    /// All keys of input 0, with optional absence on inputs `1..k`.
    LeftOuter,
    /// Union of all keys `⋃ dom(R_i)`, with optional absence on any non-guaranteed input.
    FullOuter,
    /// Pairwise disjoint union (`dom(R_i) ∩ dom(R_j) == ∅` for all `i != j`).
    DisjointUnion,
}

impl NWayJoinKind {
    pub(crate) const fn hash_tag(self) -> u8 {
        match self {
            Self::Inner => 1,
            Self::Zip => 2,
            Self::LeftOuter => 3,
            Self::FullOuter => 4,
            Self::DisjointUnion => 5,
        }
    }
}

/// Tuple layout of an n-way join (`design/03-03 §3.5` flat chains vs explicit nesting).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NWayJoinShape {
    /// Flat chain `A.join(B).join(C)` producing flat `(V_0, V_1, ..., V_{k-1})`.
    Flat,
    /// Right-parenthesized `A.join((B.join(C)))` producing `(V_0, (V_1, V_2))`.
    NestedRight,
}

impl NWayJoinShape {
    pub(crate) const fn hash_tag(self) -> u8 {
        match self {
            Self::Flat => 1,
            Self::NestedRight => 2,
        }
    }
}

/// Direction / filter mode of a static `diff` operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DiffMode {
    /// Full structural delta (`#removed(V_a) | #changed(V_a, V_b) | #added(V_b)`).
    Symmetric,
    /// Removals only (`dom(old) \ dom(new) -> V_a`).
    LeftOnly,
    /// Additions only (`dom(new) \ dom(old) -> V_b`).
    RightOnly,
    /// Upsert delta (`Added` and `Changed` entries with value type `V_b`).
    AddedOrChanged,
}

impl DiffMode {
    pub(crate) const fn hash_tag(self) -> u8 {
        match self {
            Self::Symmetric => 1,
            Self::LeftOnly => 2,
            Self::RightOnly => 3,
            Self::AddedOrChanged => 4,
        }
    }
}

/// Static operand descriptor passed into join / diff checkers.
#[derive(Clone, Debug)]
pub struct JoinInput {
    /// Static type of the collection/morphism/range operand.
    pub ty: TypeId,
    /// Statically proven sequence/collection order fact.
    pub order: SeqOrderFact,
    /// Source span of this operand expression.
    pub span: Span,
}

impl JoinInput {
    /// Creates a [`JoinInput`] with explicit type, order fact, and span.
    #[must_use]
    pub const fn new(ty: TypeId, order: SeqOrderFact, span: Span) -> Self {
        Self { ty, order, span }
    }
}

pub(crate) fn write_policy(h: &mut Hasher, p: Join3Policy) {
    h.write_u8(p.left_only.hash_tag());
    h.write_u8(p.both.hash_tag());
    h.write_u8(p.right_only.hash_tag());
}

pub(crate) fn write_type_id(h: &mut Hasher, ty: TypeId) {
    h.write_u32(ty.0);
}
