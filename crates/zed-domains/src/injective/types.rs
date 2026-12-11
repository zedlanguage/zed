//! Public data types for Zed's fixed spec-versioned 10-entry algebraic
//! injectivity witness catalog (`R3-02a`).

use zed_num::{Int, Rat};

use crate::interval::Interval;
use crate::product::IntDomain;
use crate::refusal::DomainRefusal;

/// Spec-versioned identifier of the fixed 10-entry injectivity witness catalog.
pub const INJECTIVITY_CATALOG_VERSION: u32 = 2;

/// One of the ten normative entries in Zed's fixed injectivity witness catalog.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CatalogEntry {
    /// Entry 1: `k -> k` or constant-tagged injection `k -> #tag(k)`.
    Identity = 1,
    /// Entry 2: coordinate tupling, permutation, and re-association.
    TuplePermute = 2,
    /// Entry 3: componentwise product `(a, b) -> (f(a), g(b))` of injective maps.
    ComponentProduct = 3,
    /// Entry 4: widening `k -> (g(k, v), k)` retaining an injective residue.
    WideningResidue = 4,
    /// Entry 5: strictly monotone integer/rational arithmetic, powers, or piecewise maps.
    StrictMonotone = 5,
    /// Entry 6: contiguous Euclidean modulo `k -> (a * k + b) mod p` on a window of length `<= p`.
    ContiguousMod = 6,
    /// Entry 7: Euclidean affine packing `(i, j) -> i * W + j` or unpacking `(idx div W, idx mod W)`.
    EuclideanPackUnpack = 7,
    /// Entry 8: full-column-rank integer affine map `k -> A * k + b` (`rank(A) == d`).
    FullColumnRankAffine = 8,
    /// Entry 9: verified `@injective` function or proven / `#transactional` `unique` field.
    VerifiedFacet = 9,
    /// Entry 10: GF(2)-linear bit-swizzle or two-level affine+XOR bijection (`W <= 64`).
    BitSwizzleAffine = 10,
}

impl CatalogEntry {
    /// Returns the 1-based spec catalog number (`1..=10`).
    #[must_use]
    pub const fn number(self) -> u8 {
        self as u8
    }
}

/// Push–pull edge invertibility tier derived from an injectivity witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum EdgeInvertibility {
    /// Tier 1: closed-form `O(1)` bijection `φ`, `φ^{-1}`.
    Bijective,
    /// Tier 2: injective with analytic inverse or monotone `O(log n)` bisection.
    Injective,
    /// Tier 3: non-injective with statically bounded finite preimage.
    FinitelyInvertible,
    /// Tier 4: general widening or data-dependent preimage (backlinked).
    Backlinked,
}

impl EdgeInvertibility {
    /// Compositional meet (weakest tier along a chain of edges).
    #[must_use]
    pub const fn meet(self, other: Self) -> Self {
        match (self, other) {
            (Self::Backlinked, _) | (_, Self::Backlinked) => Self::Backlinked,
            (Self::FinitelyInvertible, _) | (_, Self::FinitelyInvertible) => {
                Self::FinitelyInvertible
            }
            (Self::Injective, _) | (_, Self::Injective) => Self::Injective,
            (Self::Bijective, Self::Bijective) => Self::Bijective,
        }
    }
}

/// Evidence grade of a `@injective` or `unique` facet claim (Catalog Entry 9).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FacetProofGrade {
    /// Kernel specification axiom.
    Axiom,
    /// Exhaustively enumerated over its entire finite domain.
    CheckedExhaustive,
    /// Mechanically proved and rechecked by `zed-verify`.
    Proved,
    /// Checked only on a finite bounded instance (below proof grade).
    Bounded,
    /// Sampled property test obligation (below proof grade).
    Obligated,
    /// Explicit `@assume` waiver (below proof grade).
    Assumed,
    /// Unchecked / unknown.
    Unknown,
}

impl FacetProofGrade {
    /// Returns `true` iff this grade meets proof grade (`Axiom | CheckedExhaustive | Proved`).
    #[must_use]
    pub const fn is_proof_grade(self) -> bool {
        matches!(self, Self::Axiom | Self::CheckedExhaustive | Self::Proved)
    }
}

/// Abstract domain of a single source key coordinate.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum KeyDomain {
    /// Exact integer domain (`Interval × Congruence × Option<FiniteSet>`).
    Int(IntDomain),
    /// Exact rational domain (unbounded when `singleton` is `None`).
    Rat {
        /// Exact singleton rational value when statically pinned.
        singleton: Option<Rat>,
    },
    /// Opaque finite domain with known exact cardinality (`bool` = 2, `()` = 1, `Never` = 0).
    Finite(usize),
    /// Opaque unbounded domain (e.g. `Utf8String`).
    Unbounded,
    /// Nested product key domain.
    Tuple(Vec<KeyDomain>),
}

impl KeyDomain {
    /// Returns `true` when this domain contains zero values.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        match self {
            Self::Finite(0) => true,
            Self::Tuple(elems) => elems.iter().any(Self::is_empty),
            Self::Int(_) | Self::Rat { .. } | Self::Finite(_) | Self::Unbounded => false,
        }
    }

    /// Returns `true` when this domain contains at most one value.
    #[must_use]
    pub fn is_singleton(&self) -> bool {
        match self {
            Self::Int(id) => id.interval().as_singleton().is_some(),
            Self::Rat { singleton } => singleton.is_some(),
            Self::Finite(n) => *n <= 1,
            Self::Unbounded => false,
            Self::Tuple(elems) => elems.iter().all(Self::is_singleton),
        }
    }
}

/// Concrete witness value used in verified [`CollisionCounterexample`]s.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum WitnessVal {
    /// Exact integer value.
    Int(Int),
    /// Exact rational value.
    Rat(Rat),
    /// Distinct symbolic member `#idx` of a non-numeric domain.
    OpaqueIdx(u64),
    /// Tagged atom `#tag(payload)`.
    Tag {
        /// Interned/numeric tag identifier.
        tag_id: u32,
        /// Payload value.
        payload: Box<WitnessVal>,
    },
    /// Positional tuple value.
    Tuple(Vec<WitnessVal>),
    /// Invariant opaque value (confirmed independent of differing coordinates).
    OpaqueVal,
}

/// One guarded branch of a piecewise integer key map (Catalog Entry 5).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct PieceBranch {
    /// Guarded integer interval on which `expr` applies.
    pub domain: Interval,
    /// Pure key expression active on `domain`.
    pub expr: KeyExpr,
}

/// Pure algebraic key-mapping IR over source key coordinates `0..d`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum KeyExpr {
    /// Source key coordinate `k_j`.
    Coord(u32),
    /// Integer constant.
    ConstInt(Int),
    /// Rational constant.
    ConstRat(Rat),
    /// Constant atom tag `#tag`.
    ConstTag(u32),
    /// Constant-tagged injection `#tag(inner)`.
    Tag {
        /// Interned/numeric tag identifier.
        tag_id: u32,
        /// Wrapped payload expression.
        inner: Box<KeyExpr>,
    },
    /// Tuple constructor `(e0, e1, ...)`.
    Tuple(Vec<KeyExpr>),
    /// Integer affine combination `offset + Σ coeff_j * k_j`.
    IntLinear {
        /// `(coord, coeff)` terms.
        terms: Vec<(u32, Int)>,
        /// Constant offset.
        offset: Int,
    },
    /// Rational affine combination `offset + Σ coeff_j * k_j`.
    RatLinear {
        /// `(coord, coeff)` terms.
        terms: Vec<(u32, Rat)>,
        /// Constant offset.
        offset: Rat,
    },
    /// Integer power `k_coord ^ exp`.
    IntPow {
        /// Source coordinate.
        coord: u32,
        /// Non-negative integer exponent.
        exp: u32,
    },
    /// Euclidean modulo `inner mod modulus` (`modulus > 0`).
    Mod {
        /// Dividend expression.
        inner: Box<KeyExpr>,
        /// Positive modulus.
        modulus: Int,
    },
    /// Euclidean floor division `inner div divisor` (`divisor > 0`).
    Div {
        /// Dividend expression.
        inner: Box<KeyExpr>,
        /// Positive divisor.
        divisor: Int,
    },
    /// Piecewise map over disjoint integer intervals of `coord`.
    Piecewise {
        /// Switched coordinate.
        coord: u32,
        /// Disjoint branches.
        branches: Vec<PieceBranch>,
    },
    /// Call to a declared `@injective` function (Catalog Entry 9).
    VerifiedCall {
        /// Target callable identifier (`DefId.0` or numeric ID).
        target_id: u32,
        /// Argument key expressions.
        args: Vec<KeyExpr>,
        /// Proof grade of the `@injective` claim.
        grade: FacetProofGrade,
        /// Whether the callee is also known bijective.
        bijective: bool,
    },
    /// Projection of a struct field carrying a `unique` constraint (Catalog Entry 9).
    UniqueField {
        /// Field identifier.
        field_id: u32,
        /// Coordinate holding the receiver record/struct.
        receiver_coord: u32,
        /// Proof grade of the `unique` claim.
        grade: FacetProofGrade,
        /// True for `#transactional` store unique constraints surfacing `| #collision`.
        transactional: bool,
    },
    /// GF(2)-linear bit-swizzle or two-level affine+XOR map (Catalog Entry 10).
    BitSwizzle {
        /// Source integer coordinate.
        coord: u32,
        /// Inner bit width `1..=64`.
        width_bits: u8,
        /// Column basis masks over GF(2) (`basis_masks[j]` = image of `1 << j`).
        basis_masks: Vec<u64>,
        /// Optional outer integer affine `(stride, offset)` applied to `coord div 2^width_bits`.
        outer_affine: Option<(Int, Int)>,
    },
    /// Non-catalog or value-dependent subexpression `g(k, v)`.
    Opaque {
        /// True when the expression reads the collection entry value `v`.
        depends_on_value: bool,
        /// Source key coordinates referenced inside this opaque subexpression.
        depends_on_coords: Vec<u32>,
    },
}

/// Structural witness metadata recorded inside an [`InjectivityWitness`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum WitnessDetail {
    /// Entry 1: bare identity (or trivial empty/singleton domain).
    Identity,
    /// Entry 1: tagged injection `#tag(inner)`.
    Tagged {
        /// Tag identifier.
        tag_id: u32,
    },
    /// Entry 2: coordinate permutation/re-association.
    Permutation {
        /// Output coordinate sequence referencing input indices.
        order: Vec<u32>,
    },
    /// Entry 3: componentwise product over disjoint coordinate partitions.
    ComponentProduct {
        /// Number of independent coordinate groups.
        groups: usize,
    },
    /// Entry 4: widening retaining an injective residue alongside extra fields.
    Residue {
        /// Total flattened output width.
        output_arity: usize,
    },
    /// Entry 5: strictly monotone integer affine `a * k + b`.
    MonotoneIntAffine {
        /// Nonzero slope `a`.
        slope: Int,
        /// Offset `b`.
        offset: Int,
    },
    /// Entry 5: strictly monotone rational affine `a * k + b`.
    MonotoneRatAffine {
        /// Nonzero slope `a`.
        slope: Rat,
        /// Offset `b`.
        offset: Rat,
    },
    /// Entry 5: strictly monotone integer power `k ^ exp`.
    MonotonePower {
        /// Exponent.
        exp: u32,
    },
    /// Entry 5: piecewise strictly monotone map on disjoint intervals with disjoint images.
    PiecewiseMonotone {
        /// Number of active disjoint branches.
        branch_count: usize,
    },
    /// Entry 6: contiguous Euclidean modulo on window of length `<= modulus`.
    ContiguousMod {
        /// Positive modulus `p`.
        modulus: Int,
    },
    /// Entry 7: Euclidean packing with stride `W`.
    EuclideanStride {
        /// Outer stride `W`.
        stride: Int,
    },
    /// Entry 7: Euclidean unpacking `(idx div W, idx mod W)`.
    EuclideanUnpack {
        /// Positive divisor `W`.
        divisor: Int,
    },
    /// Entry 8: full-column-rank integer affine map `A * k + b`.
    AffineRank {
        /// Proved column rank `d`.
        rank: usize,
        /// Number of linear output rows `m >= d`.
        rows: usize,
    },
    /// Entry 9: verified `@injective` function call.
    VerifiedCall {
        /// Target callable identifier.
        target_id: u32,
        /// Proof grade backing the claim.
        grade: FacetProofGrade,
    },
    /// Entry 9: proven or `#transactional` `unique` field projection.
    UniqueField {
        /// Field identifier.
        field_id: u32,
        /// Proof grade backing the claim.
        grade: FacetProofGrade,
        /// Whether `#transactional` runtime `| #collision` is required.
        transactional: bool,
    },
    /// Entry 10: GF(2)-linear bit-swizzle with verified exact inverse basis masks
    /// and optional two-level outer affine stride/offset `(stride, offset)`.
    BitSwizzle {
        /// Bit width `1..=64`.
        width_bits: u8,
        /// Forward GF(2) column basis masks.
        basis_masks: Vec<u64>,
        /// Exact inverse GF(2) column basis masks.
        inverse_masks: Vec<u64>,
        /// Optional two-level outer affine `(stride, offset)` for `stride * (k div 2^W) + offset + B(k mod 2^W)`.
        outer_affine: Option<(Int, Int)>,
    },
}

/// Verified witness proving a key map is injective over its declared domain.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct InjectivityWitness {
    /// Spec catalog version ([`INJECTIVITY_CATALOG_VERSION`]).
    pub catalog_version: u32,
    /// Catalog entry discharging injectivity.
    pub entry: CatalogEntry,
    /// Push–pull invertibility tier of the remap edge.
    pub invertibility: EdgeInvertibility,
    /// True iff a `#transactional` unique constraint requires surfacing `| #collision`.
    pub requires_collision_atom: bool,
    /// Child witnesses for composite entries.
    pub sub_witnesses: Vec<InjectivityWitness>,
    /// Exact entry-specific parameters for certificate hashing and replay.
    pub detail: WitnessDetail,
}

impl InjectivityWitness {
    /// Returns `true` iff this witness proves an integer/rational-affine map
    /// (Entries 1-identity, 2, affine 5, 7, 8, affine Entry 3 products, or
    /// diagonal-identity Entry 10) safe for linear stride-stepping passes.
    ///
    /// Returns `false` whenever Entry 10 carries non-diagonal XOR masks so
    /// downstream passes never apply linear stride stepping to XOR swizzles.
    #[must_use]
    pub fn is_affine(&self) -> bool {
        let mut stack = vec![self];
        while let Some(w) = stack.pop() {
            match &w.detail {
                WitnessDetail::Identity
                | WitnessDetail::Permutation { .. }
                | WitnessDetail::MonotoneIntAffine { .. }
                | WitnessDetail::MonotoneRatAffine { .. }
                | WitnessDetail::EuclideanStride { .. }
                | WitnessDetail::EuclideanUnpack { .. }
                | WitnessDetail::AffineRank { .. } => {}
                WitnessDetail::MonotonePower { exp } if *exp == 1 => {}
                WitnessDetail::ComponentProduct { .. } => {
                    stack.extend(w.sub_witnesses.iter());
                }
                WitnessDetail::BitSwizzle {
                    width_bits,
                    basis_masks,
                    outer_affine,
                    ..
                } => {
                    let diag_ok =
                        super::bit_swizzle::is_diagonal_identity_basis(*width_bits, basis_masks);
                    let stride_ok = outer_affine.as_ref().is_none_or(|(stride, _)| {
                        *stride == Int::from(2u64).pow(u32::from(*width_bits))
                    });
                    if !diag_ok || !stride_ok {
                        return false;
                    }
                }
                WitnessDetail::Tagged { .. }
                | WitnessDetail::Residue { .. }
                | WitnessDetail::MonotonePower { .. }
                | WitnessDetail::PiecewiseMonotone { .. }
                | WitnessDetail::ContiguousMod { .. }
                | WitnessDetail::VerifiedCall { .. }
                | WitnessDetail::UniqueField { .. } => return false,
            }
        }
        true
    }
}

/// Verified concrete collision pair (`first_key != second_key`, same output).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CollisionCounterexample {
    /// First distinct input key inside the declared domain.
    pub first_key: WitnessVal,
    /// Second distinct input key inside the declared domain.
    pub second_key: WitnessVal,
    /// Identical output key produced for both input keys.
    pub shared_output: WitnessVal,
    /// Nearest catalog entry that failed.
    pub nearest_entry: CatalogEntry,
    /// Plain-English explanation of the collision.
    pub reason: String,
}

/// Deterministic structural refusal when injectivity cannot be proved or refuted
/// inside the 10-entry tractable catalog.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct InjectivityRefusal {
    /// Nearest catalog entry that the key map failed to match.
    pub nearest_entry: CatalogEntry,
    /// Underlying [`DomainRefusal`] when a relational/bit-width boundary fired.
    pub domain_refusal: Option<DomainRefusal>,
    /// Plain-English explanation of why the catalog refused the map.
    pub reason: String,
    /// Actionable repair hint.
    pub repair_hint: &'static str,
}

/// Result of checking a key map against the fixed 10-entry injectivity catalog.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum InjectivityOutcome {
    /// Mathematically proved injective over `domains`.
    Proven(InjectivityWitness),
    /// Verified concrete counterexample proving non-injectivity on `domains`.
    Collision(CollisionCounterexample),
    /// Deterministically refused outside the 10-entry tractable catalog.
    Refused(InjectivityRefusal),
}
