//! Canonical ZIR prefix-scan descriptors, algebraic combiner algebra,
//! tupled multi-accumulator monoids, BLAKE3 content addressing, validation,
//! Blelloch / tree-scan RVSDG lowering, and certified reference evaluation
//! (`design/03-core-calculus-and-semantics/03-collections-and-remapping.md` §3.4,
//! `design/05-compilation-and-runtime/03-optimization-and-certs.md` §5, `R3-02b2`).

use zed_hash::Digest;

pub use crate::scan_eval::{
    AffineElem, ExtInt, FsmMap, SemiringMatrix, affine_identity, apply_affine, apply_fsm,
    apply_matrix, blelloch_scan_monoid, compose_affine, compose_fsm, compose_matrix, fsm_identity,
    matrix_identity, sequential_scan_monoid,
};
pub use crate::scan_hash::{
    SCAN_LOWER_HASH_TAG, SCAN_PLAN_HASH_TAG, compute_scan_lowered_digest, compute_scan_plan_digest,
};
pub use crate::scan_lower::{BlellochPhase, ScanLoweredIr, lower_scan_plan_to_zir};
pub use crate::scan_validate::{
    MAX_FSM_STATES, MAX_MATRIX_DIM, ScanError, canonical_monoid_identity,
    is_exact_associative_monoid, is_valid_monoid_pair, is_valid_semiring_carrier,
    validate_scan_plan,
};

/// Prefix-scan output alignment (`Inclusive` vs `Exclusive`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ScanDirection {
    /// `y[i] = z (+) x[0] (+) ... (+) x[i]` (`len(y) == n`).
    Inclusive,
    /// `y[i] = z (+) x[0] (+) ... (+) x[i - 1]` (`len(y) == n`, `y[0] = z`).
    Exclusive,
}

impl ScanDirection {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::Inclusive => 1,
            Self::Exclusive => 2,
        }
    }
}

/// Scalar/collection carrier of a single scan accumulator slot.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ScanScalarCarrier {
    /// Arbitrary-precision exact integer.
    Int,
    /// Exact canonical rational.
    Rat,
    /// Boolean.
    Bool,
    /// IEEE 754 binary64 (non-associative for `+`/`*`).
    F64,
    /// IEEE 754 binary32 (non-associative for `+`/`*`).
    F32,
    /// UTF-8 string (`++`).
    Str,
    /// Raw byte sequence (`++`).
    Bytes,
    /// Persistent homogeneous array (`++`).
    Array,
}

impl ScanScalarCarrier {
    /// Returns `true` for exact (non-IEEE) carriers whose operations never round.
    #[must_use]
    pub const fn is_exact(self) -> bool {
        !matches!(self, Self::F64 | Self::F32)
    }

    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::Int => 1,
            Self::Rat => 2,
            Self::Bool => 3,
            Self::F64 => 4,
            Self::F32 => 5,
            Self::Str => 6,
            Self::Bytes => 7,
            Self::Array => 8,
        }
    }
}

/// Binary monoid operator over a [`ScanScalarCarrier`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ScanMonoidOp {
    /// Addition (`+`).
    Add,
    /// Multiplication (`*`).
    Mul,
    /// Minimum (`min`).
    Min,
    /// Maximum (`max`).
    Max,
    /// Logical conjunction (`&&`).
    And,
    /// Logical disjunction (`||`).
    Or,
    /// Logical exclusive-or (`xor`).
    Xor,
    /// Two's-complement bitwise AND (`&`, identity `-1`).
    BitAnd,
    /// Bitwise OR (`|`, identity `0`).
    BitOr,
    /// Bitwise XOR (`^`, identity `0`).
    BitXor,
    /// Sequence concatenation (`++`).
    Concat,
}

impl ScanMonoidOp {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::Add => 1,
            Self::Mul => 2,
            Self::Min => 3,
            Self::Max => 4,
            Self::And => 5,
            Self::Or => 6,
            Self::Xor => 7,
            Self::BitAnd => 8,
            Self::BitOr => 9,
            Self::BitXor => 10,
            Self::Concat => 11,
        }
    }
}

/// Closed exact semiring `(oplus, otimes)` supporting affine and matrix prefix scans
/// (`design/03-core-calculus-and-semantics/03-collections-and-remapping.md` §3.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ScanSemiring {
    /// Standard arithmetic semiring `(+, *)` over exact `Int` or `Rat`.
    AddMul,
    /// Tropical max-plus semiring `(max, +)` (Kadane's maximum subarray).
    MaxAdd,
    /// Tropical min-plus semiring `(min, +)` (shortest-path / min prefix).
    MinAdd,
    /// Bottleneck lattice semiring `(max, min)`.
    MaxMin,
    /// Boolean semiring `(||, &&)`.
    OrAnd,
}

impl ScanSemiring {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::AddMul => 1,
            Self::MaxAdd => 2,
            Self::MinAdd => 3,
            Self::MaxMin => 4,
            Self::OrAnd => 5,
        }
    }
}

/// Explicit identity element `z` of a scan monoid.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ScanIdentity {
    /// Exact integer `0`.
    IntZero,
    /// Exact integer `1`.
    IntOne,
    /// Exact integer `-1` (two's-complement `BitAnd` identity).
    IntMinusOne,
    /// Exact rational `0r`.
    RatZero,
    /// Exact rational `1r`.
    RatOne,
    /// Boolean `true`.
    BoolTrue,
    /// Boolean `false`.
    BoolFalse,
    /// IEEE `-0.0` (unique additive identity).
    FloatNegZero,
    /// IEEE `1.0`.
    FloatOne,
    /// IEEE `+inf` (identity for IEEE 754-2019 `minimum`).
    FloatPosInf,
    /// IEEE `-inf` (identity for IEEE 754-2019 `maximum`).
    FloatNegInf,
    /// Empty UTF-8 string `""`.
    EmptyStr,
    /// Empty byte sequence.
    EmptyBytes,
    /// Empty array `[]`.
    EmptyArray,
    /// Identity pair `(1_otimes, 0_oplus)` of an affine-composition monoid over `semiring`.
    AffineIdentity(ScanSemiring),
    /// Identity matrix `I_dim` over `semiring`.
    MatrixIdentity {
        /// State dimension `k` (`1 <= k <= MAX_MATRIX_DIM`).
        dim: u8,
        /// Underlying exact semiring.
        semiring: ScanSemiring,
    },
    /// Identity transition function `id_S: [0, 1, ..., states - 1]` for `ScanFSM`.
    FsmIdentity {
        /// Cardinality of finite state space `S`.
        states: u32,
    },
    /// Component-wise product identity for a tupled multi-accumulator scan.
    Tuple(Vec<Self>),
    /// No finite identity exists (e.g., `Int` `Min`/`Max` without explicit seed).
    NoIdentity,
}

/// Single synthesized algebraic combiner over one scalar, affine, matrix, or
/// finite-state accumulator representation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AtomicCombiner {
    /// Direct binary monoid `y_i = y_{i-1} op g(x_i)`.
    DirectMonoid {
        /// Binary monoid operator.
        op: ScanMonoidOp,
        /// Element/accumulator carrier.
        carrier: ScanScalarCarrier,
    },
    /// Semiring-affine recurrence `s_i = a_i otimes s_{i-1} oplus b_i` lifted
    /// to the associative pair-composition monoid `(a_2, b_2) o (a_1, b_1)`.
    AffineLinear {
        /// Exact semiring `(oplus, otimes)`.
        semiring: ScanSemiring,
        /// Exact scalar carrier (`Int`, `Rat`, or `Bool`).
        carrier: ScanScalarCarrier,
    },
    /// Coupled `dim`-variable linear recurrence `v_i = A_i * v_{i-1} + b_i`
    /// lifted to `(dim + 1) x (dim + 1)` homogeneous semiring matrix multiplication.
    MatrixAffine {
        /// Exact semiring `(oplus, otimes)`.
        semiring: ScanSemiring,
        /// Exact scalar carrier.
        carrier: ScanScalarCarrier,
        /// Number of coupled state variables (`1 <= dim <= MAX_MATRIX_DIM`).
        dim: u8,
    },
    /// Finite-state accumulator (`ScanFSM`) lifted to associative transition-table
    /// composition `f_2 o f_1: S -> S` (`1 <= states <= MAX_FSM_STATES`).
    FiniteStateMap {
        /// Number of distinct states `|S|`.
        states: u32,
    },
    /// Non-associative or opaque recurrence requiring canonical-tree or sequential evaluation.
    SequentialFallback {
        /// Primary accumulator carrier.
        carrier: ScanScalarCarrier,
    },
}

/// One accumulator slot inside a tupled multi-accumulator combiner.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ScanCombineSlot {
    /// Zero-based slot index within the tupled state.
    pub slot_index: u32,
    /// Carrier of this slot's output value.
    pub carrier: ScanScalarCarrier,
    /// Synthesized atomic combiner for this slot.
    pub combiner: AtomicCombiner,
    /// Explicit identity element for this slot.
    pub identity: ScanIdentity,
    /// Earlier slot indices referenced by this slot's step recurrence (must be acyclic).
    pub depends_on_slots: Vec<u32>,
}

/// Complete associative (or fallback) combiner descriptor for a ZIR prefix scan.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum AssociativeCombiner {
    /// Single-accumulator scan combiner.
    Single(AtomicCombiner),
    /// Fused multi-accumulator tupled product monoid `(slot_0, ..., slot_{k-1})`.
    Tupled(Vec<ScanCombineSlot>),
}

impl AssociativeCombiner {
    /// Returns the number of top-level accumulator slots (`1` for `Single`, `slots.len()` for `Tupled`).
    #[must_use]
    pub const fn arity(&self) -> usize {
        match self {
            Self::Single(_) => 1,
            Self::Tupled(slots) => slots.len(),
        }
    }
}

/// Lowering and execution strategy selected for a [`ScanPlan`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ScanExecutionStrategy {
    /// Two-pass parallel Blelloch up-sweep/down-sweep prefix scan (`O(n)` work, `O(log n)` span).
    BlellochParallel,
    /// Deterministic canonical balanced binary-decomposition prefix tree (bit-identical floats).
    CanonicalTreeScan,
    /// Strict sequential left-to-right scan (`O(n)` work, `O(n)` span).
    SequentialLeftToRight,
}

impl ScanExecutionStrategy {
    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::BlellochParallel => 1,
            Self::CanonicalTreeScan => 2,
            Self::SequentialLeftToRight => 3,
        }
    }
}

/// Proven algebraic and monotonicity properties attached to a [`ScanPlan`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct ScanAlgebraicProof {
    /// `true` iff the lifted combiner is bit-for-bit associative.
    pub associative: bool,
    /// `true` iff the combiner is commutative.
    pub commutative: bool,
    /// `true` iff the combiner is idempotent (`op(x, x) == x`).
    pub idempotent: bool,
    /// `true` iff an explicit finite identity element exists (`identity != NoIdentity`).
    pub has_identity: bool,
    /// `true` iff consecutive scan outputs are statically proven non-decreasing (`y[i] <= y[i+1]`).
    pub monotone_non_decreasing: bool,
    /// `true` iff consecutive scan outputs are statically proven strictly increasing (`y[i] < y[i+1]`).
    pub strictly_increasing: bool,
}

/// Content-addressed canonical ZIR descriptor for a prefix scan operation.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ScanPlan {
    /// Inclusive or exclusive prefix-scan alignment.
    pub direction: ScanDirection,
    /// Synthesized associative (single or tupled) combiner.
    pub combiner: AssociativeCombiner,
    /// Selected execution strategy (`BlellochParallel`, `CanonicalTreeScan`, `SequentialLeftToRight`).
    pub strategy: ScanExecutionStrategy,
    /// Explicit monoid identity (or `NoIdentity`).
    pub identity: ScanIdentity,
    /// Verified algebraic and monotonicity proof flags.
    pub proof: ScanAlgebraicProof,
    /// Framed BLAKE3-256 digest (`Domain::Zir`) over all semantic fields.
    pub digest: Digest,
}

impl ScanPlan {
    /// Constructs a [`ScanPlan`] with its canonical framed BLAKE3 digest.
    #[must_use]
    pub fn new(
        direction: ScanDirection,
        combiner: AssociativeCombiner,
        strategy: ScanExecutionStrategy,
        identity: ScanIdentity,
        proof: ScanAlgebraicProof,
    ) -> Self {
        let mut plan = Self {
            direction,
            combiner,
            strategy,
            identity,
            proof,
            digest: Digest::from_bytes([0; 32]),
        };
        plan.digest = plan.compute_digest();
        plan
    }

    /// Recomputes the canonical framed BLAKE3 digest of this plan.
    #[must_use]
    pub fn compute_digest(&self) -> Digest {
        compute_scan_plan_digest(self)
    }

    /// Returns `true` iff [`Self::digest`] matches [`Self::compute_digest`].
    #[must_use]
    pub fn verify_digest(&self) -> bool {
        self.digest == self.compute_digest()
    }

    /// Returns the number of fused accumulator slots.
    #[must_use]
    pub const fn accumulator_arity(&self) -> usize {
        self.combiner.arity()
    }

    /// Returns `true` iff this plan executes in `O(log n)` parallel span
    /// (`BlellochParallel` or `CanonicalTreeScan`).
    #[must_use]
    pub const fn is_parallelizable(&self) -> bool {
        matches!(
            self.strategy,
            ScanExecutionStrategy::BlellochParallel | ScanExecutionStrategy::CanonicalTreeScan
        )
    }
}
