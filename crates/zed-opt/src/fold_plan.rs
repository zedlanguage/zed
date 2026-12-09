//! Canonical [`FoldPlan`]s: algebraic combiner classification ([`MonoidOp`] over a
//! [`FoldCarrier`]), explicit identity descriptors ([`FoldIdentity`]), reduction
//! policies ([`FoldPolicy`]), automatic policy selection from carrier algebra and
//! [`Determinism`] guarantees, and deterministic framed BLAKE3 plan digests.
//!
//! Follows `design/03-core-calculus-and-semantics/03-collections-and-remapping.md`
//! §3.4: exact carriers reduce with any association, IEEE floats default to the
//! canonical balanced binary-decomposition tree, Neumaier compensation and exact
//! superaccumulation are explicit opt-ins for `f64` addition, and arbitrary
//! reassociation of IEEE operations requires an explicit nondeterminism opt-in.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_hash::{Digest, Domain, Hasher};

/// Element carrier of a reduction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FoldCarrier {
    /// Arbitrary-precision exact integer.
    Int,
    /// Exact canonical rational.
    Rat,
    /// Boolean.
    Bool,
    /// IEEE 754 binary64.
    F64,
    /// IEEE 754 binary32.
    F32,
    /// UTF-8 string.
    Str,
    /// Raw byte sequence.
    Bytes,
    /// Homogeneous persistent array.
    Array,
}

impl FoldCarrier {
    /// Returns `true` for exact (non-IEEE) carriers whose operations never round.
    #[must_use]
    pub const fn is_exact(self) -> bool {
        !matches!(self, Self::F64 | Self::F32)
    }

    const fn tag(self) -> u8 {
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

/// Binary combiner of a reduction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum MonoidOp {
    /// Addition (`+`).
    Add,
    /// Multiplication (`*`).
    Mul,
    /// Boolean conjunction (`&&`).
    And,
    /// Boolean disjunction (`||`).
    Or,
    /// Unbounded two's-complement bitwise AND.
    BitAnd,
    /// Bitwise OR.
    BitOr,
    /// Bitwise XOR.
    BitXor,
    /// Sequence concatenation (`++`).
    Concat,
    /// Minimum (IEEE 754-2019 `minimum` for floats: NaN-propagating, `-0.0 < +0.0`).
    Min,
    /// Maximum (IEEE 754-2019 `maximum` for floats: NaN-propagating, `-0.0 < +0.0`).
    Max,
}

impl MonoidOp {
    const fn tag(self) -> u8 {
        match self {
            Self::Add => 1,
            Self::Mul => 2,
            Self::And => 3,
            Self::Or => 4,
            Self::BitAnd => 5,
            Self::BitOr => 6,
            Self::BitXor => 7,
            Self::Concat => 8,
            Self::Min => 9,
            Self::Max => 10,
        }
    }
}

/// Explicit identity element `z` of a monoid (returned on empty input).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FoldIdentity {
    /// Integer `0`.
    IntZero,
    /// Integer `1`.
    IntOne,
    /// Integer `-1` (infinite leading one bits).
    IntMinusOne,
    /// Rational `0r`.
    RatZero,
    /// Rational `1r`.
    RatOne,
    /// Boolean `true`.
    BoolTrue,
    /// Boolean `false`.
    BoolFalse,
    /// IEEE `-0.0` (unique additive identity).
    FloatNegZero,
    /// IEEE `1.0`.
    FloatOne,
    /// Empty string `""`.
    EmptyStr,
    /// Empty byte sequence.
    EmptyBytes,
    /// Empty array `[]`.
    EmptyArray,
    /// No identity exists: empty input yields the `#empty` failure atom.
    NoIdentity,
}

impl FoldIdentity {
    const fn tag(self) -> u8 {
        match self {
            Self::IntZero => 1,
            Self::IntOne => 2,
            Self::IntMinusOne => 3,
            Self::RatZero => 4,
            Self::RatOne => 5,
            Self::BoolTrue => 6,
            Self::BoolFalse => 7,
            Self::FloatNegZero => 8,
            Self::FloatOne => 9,
            Self::EmptyStr => 10,
            Self::EmptyBytes => 11,
            Self::EmptyArray => 12,
            Self::NoIdentity => 13,
        }
    }
}

/// Reduction evaluation policy.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FoldPolicy {
    /// Canonical balanced binary-decomposition tree (bit-identical on any schedule).
    CanonicalTree,
    /// Neumaier compensated `(sum, err)` pairs on the canonical tree (`f64` `+` only).
    CompensatedFloat,
    /// Exact superaccumulator rounded once to nearest-even (`f64` `+` only).
    ExactAccumulator,
    /// Strict sequential left-to-right evaluation.
    LeftToRight,
    /// Arbitrary reassociation and reordering (requires associativity and commutativity).
    UnorderedAssociative,
}

impl FoldPolicy {
    const fn tag(self) -> u8 {
        match self {
            Self::CanonicalTree => 1,
            Self::CompensatedFloat => 2,
            Self::ExactAccumulator => 3,
            Self::LeftToRight => 4,
            Self::UnorderedAssociative => 5,
        }
    }
}

/// Determinism contract a reduction must honor.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Determinism {
    /// Results must be bit-identical across every schedule and core count.
    #[default]
    BitIdentical,
    /// Explicit opt-in permitting schedule-dependent IEEE rounding.
    Nondeterministic,
}

/// Policy request supplied by the source program or an optimization pass.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum PolicyRequest {
    /// Select automatically from carrier algebra and determinism (`Default` policy).
    #[default]
    Auto,
    /// Use exactly this policy (validated against the combiner).
    Explicit(FoldPolicy),
}

/// Algebraic laws satisfied by a combiner over its carrier.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AlgebraicProps {
    /// `op(op(a, b), c) == op(a, op(b, c))` bit-for-bit.
    pub associative: bool,
    /// `op(a, b) == op(b, a)` bit-for-bit.
    pub commutative: bool,
    /// `op(a, a) == a`.
    pub idempotent: bool,
    /// The operation never rounds.
    pub exact: bool,
}

/// Classified combiner: operation, carrier, identity, and algebraic laws.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct MonoidSpec {
    /// Binary combiner.
    pub op: MonoidOp,
    /// Element carrier.
    pub carrier: FoldCarrier,
    /// Exact identity descriptor.
    pub identity: FoldIdentity,
    /// Algebraic laws of `op` over `carrier`.
    pub props: AlgebraicProps,
}

/// Which operand position the running accumulator occupies in `op`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AccumulatorSide {
    /// `acc' = op(acc, x)` (left fold in sequence order).
    #[default]
    Left,
    /// `acc' = op(x, acc)` (right fold: sequence order reversed for non-commutative ops).
    Right,
}

/// Canonical reduction plan.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FoldPlan {
    /// Classified combiner.
    pub spec: MonoidSpec,
    /// Selected evaluation policy.
    pub policy: FoldPolicy,
    /// Accumulator operand position.
    pub side: AccumulatorSide,
    /// `true` when the initial accumulator is provably the identity element.
    pub init_is_identity: bool,
}

/// Errors produced while classifying combiners or validating policies.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum FoldPlanError {
    /// The operation is not a monoid over the carrier.
    #[error("{op:?} is not a supported monoid over {carrier:?}")]
    UnsupportedCombiner {
        /// Requested operation.
        op: MonoidOp,
        /// Requested carrier.
        carrier: FoldCarrier,
    },
    /// An explicit policy is invalid for the combiner or determinism contract.
    #[error("policy {policy:?} rejected for {op:?} over {carrier:?}: {reason}")]
    PolicyRejected {
        /// Rejected policy.
        policy: FoldPolicy,
        /// Combiner operation.
        op: MonoidOp,
        /// Combiner carrier.
        carrier: FoldCarrier,
        /// Plain-language reason.
        reason: &'static str,
    },
    /// An executor was invoked on a plan over a different carrier.
    #[error("executor expects {expected:?} but plan carrier is {found:?}")]
    CarrierMismatch {
        /// Carrier required by the executor.
        expected: FoldCarrier,
        /// Carrier recorded in the plan.
        found: FoldCarrier,
    },
}

const fn props(
    associative: bool,
    commutative: bool,
    idempotent: bool,
    exact: bool,
) -> AlgebraicProps {
    AlgebraicProps {
        associative,
        commutative,
        idempotent,
        exact,
    }
}

fn identity_for(op: MonoidOp, carrier: FoldCarrier) -> Option<FoldIdentity> {
    use FoldCarrier as C;
    use FoldIdentity as I;
    let id = match (op, carrier) {
        (MonoidOp::Add, C::Int) | (MonoidOp::BitOr | MonoidOp::BitXor, C::Int) => I::IntZero,
        (MonoidOp::Add, C::Rat) => I::RatZero,
        (MonoidOp::Add, C::F64 | C::F32) => I::FloatNegZero,
        (MonoidOp::Mul, C::Int) => I::IntOne,
        (MonoidOp::Mul, C::Rat) => I::RatOne,
        (MonoidOp::Mul, C::F64 | C::F32) => I::FloatOne,
        (MonoidOp::BitAnd, C::Int) => I::IntMinusOne,
        (MonoidOp::And, C::Bool) => I::BoolTrue,
        (MonoidOp::Or, C::Bool) => I::BoolFalse,
        (MonoidOp::Concat, C::Str) => I::EmptyStr,
        (MonoidOp::Concat, C::Bytes) => I::EmptyBytes,
        (MonoidOp::Concat, C::Array) => I::EmptyArray,
        (MonoidOp::Min | MonoidOp::Max, C::Int | C::Rat | C::F64 | C::F32 | C::Str | C::Bytes) => {
            I::NoIdentity
        }
        _ => return None,
    };
    Some(id)
}

/// Classifies `op` over `carrier` into a [`MonoidSpec`] with its exact identity
/// and algebraic laws, or rejects non-monoid combinations.
pub fn classify_monoid(op: MonoidOp, carrier: FoldCarrier) -> Result<MonoidSpec, FoldPlanError> {
    let identity =
        identity_for(op, carrier).ok_or(FoldPlanError::UnsupportedCombiner { op, carrier })?;
    let exact = carrier.is_exact();
    let laws = match op {
        // IEEE `+`/`*` are commutative but not associative; exact carriers are both.
        MonoidOp::Add | MonoidOp::Mul => props(exact, true, false, exact),
        MonoidOp::BitXor => props(true, true, false, true),
        MonoidOp::And | MonoidOp::Or | MonoidOp::BitAnd | MonoidOp::BitOr => {
            props(true, true, true, true)
        }
        MonoidOp::Concat => props(true, false, false, true),
        // IEEE 754-2019 `minimum`/`maximum` select an operand (never round) and
        // are associative, commutative, and idempotent (NaN is absorbing).
        MonoidOp::Min | MonoidOp::Max => props(true, true, true, true),
    };
    Ok(MonoidSpec {
        op,
        carrier,
        identity,
        props: laws,
    })
}

/// Selects the automatic (`Default`) policy for `spec` under `determinism`:
/// exact associative commutative combiners reduce in any order, IEEE
/// arithmetic reassociates only under an explicit nondeterminism opt-in, and
/// everything else uses the canonical balanced tree.
#[must_use]
pub const fn auto_policy(spec: &MonoidSpec, determinism: Determinism) -> FoldPolicy {
    let p = spec.props;
    let reorder_safe =
        (p.associative && p.exact) || matches!(determinism, Determinism::Nondeterministic);
    if p.commutative && reorder_safe {
        FoldPolicy::UnorderedAssociative
    } else {
        FoldPolicy::CanonicalTree
    }
}

/// Validates an explicit `policy` against `spec` and `determinism`.
pub const fn validate_policy(
    spec: &MonoidSpec,
    policy: FoldPolicy,
    determinism: Determinism,
) -> Result<(), FoldPlanError> {
    let f64_add = matches!(spec.op, MonoidOp::Add) && matches!(spec.carrier, FoldCarrier::F64);
    let reason = match policy {
        FoldPolicy::CanonicalTree | FoldPolicy::LeftToRight => None,
        FoldPolicy::CompensatedFloat | FoldPolicy::ExactAccumulator if !f64_add => {
            Some("compensated and exact accumulation apply only to f64 addition")
        }
        FoldPolicy::CompensatedFloat | FoldPolicy::ExactAccumulator => None,
        FoldPolicy::UnorderedAssociative if !spec.props.commutative => {
            Some("unordered reduction requires a commutative combiner")
        }
        FoldPolicy::UnorderedAssociative
            if !(spec.props.associative && spec.props.exact)
                && matches!(determinism, Determinism::BitIdentical) =>
        {
            Some("unordered IEEE reassociation violates the bit-identical determinism contract")
        }
        FoldPolicy::UnorderedAssociative => None,
    };
    match reason {
        None => Ok(()),
        Some(reason) => Err(FoldPlanError::PolicyRejected {
            policy,
            op: spec.op,
            carrier: spec.carrier,
            reason,
        }),
    }
}

impl FoldPlan {
    /// Builds a validated plan for `op` over `carrier`.
    pub fn new(
        op: MonoidOp,
        carrier: FoldCarrier,
        request: PolicyRequest,
        determinism: Determinism,
    ) -> Result<Self, FoldPlanError> {
        let spec = classify_monoid(op, carrier)?;
        let policy = match request {
            PolicyRequest::Auto => auto_policy(&spec, determinism),
            PolicyRequest::Explicit(p) => {
                validate_policy(&spec, p, determinism)?;
                p
            }
        };
        Ok(Self {
            spec,
            policy,
            side: AccumulatorSide::Left,
            init_is_identity: true,
        })
    }

    /// Builds a validated plan, deriving identity and laws from the supplied operation and carrier.
    pub fn from_spec(
        spec: MonoidSpec,
        request: PolicyRequest,
        determinism: Determinism,
    ) -> Result<Self, FoldPlanError> {
        Self::new(spec.op, spec.carrier, request, determinism)
    }

    /// Returns a copy with the accumulator side and initial-identity flag set.
    #[must_use]
    pub const fn with_shape(mut self, side: AccumulatorSide, init_is_identity: bool) -> Self {
        self.side = side;
        self.init_is_identity = init_is_identity;
        self
    }

    /// Computes the deterministic framed BLAKE3 digest (`Domain::Zir`) of this plan.
    #[must_use]
    pub fn digest(&self) -> Digest {
        let mut h = Hasher::new(Domain::Zir);
        h.write_tag(0xF0);
        h.write_u8(self.spec.op.tag());
        h.write_u8(self.spec.carrier.tag());
        h.write_u8(self.spec.identity.tag());
        h.write_bool(self.spec.props.associative);
        h.write_bool(self.spec.props.commutative);
        h.write_bool(self.spec.props.idempotent);
        h.write_bool(self.spec.props.exact);
        h.write_u8(self.policy.tag());
        h.write_bool(matches!(self.side, AccumulatorSide::Right));
        h.write_bool(self.init_is_identity);
        h.finish()
    }
}
