//! Canonical symbolic expression algebra over ZIR (`R6-02b/sym-expr`,
//! `design/04-type-system-and-verification/05-numerics-and-approx.md §9.1–§9.2`).
//!
//! Provides:
//! - Hash-consed, alpha-invariant BLAKE3-addressed [`SymArena`] addressing
//!   variables strictly by positional binder index (`§9.1` rule 4);
//! - Exact sparse multivariate polynomial normalization ([`Poly`], [`expand`])
//!   in graded lexicographic order by positional binder index with anti-blowup
//!   [`WorkBudget`] refusal;
//! - Iterative DAG-memoized symbolic differentiation ([`derivative`]);
//! - Domain-aware algebraic simplification ([`simplify()`], `§9.1` rule 2) and
//!   explicit float [`AlgebraLaws::Reals`] opt-in guard (`§9.1` rule 3);
//! - Boolean / bit-word normal forms ([`nnf`], [`anf`], [`dnf`], [`cnf`],
//!   [`collect`], `§9.2`) with pre-allocation structural budget refusal;
//! - Bidirectional pure-ZIR lowering ([`from_zir_region`], [`to_zir_region`]).

use std::fmt;

use thiserror::Error;
use zed_ds::Id;
use zed_hash::Digest;
use zed_num::DEFAULT_POW_MAX_BITS;
use zed_zir::{NodeId, RegionId, ZirType};

/// Hash-consed symbolic expression arena and BLAKE3 content addressing.
pub mod arena;
mod arena_ops;
/// Positional binder domain and failure-safety assumptions (`§9.1` Rule 2).
pub mod assumptions;
mod bool_anf;
/// Boolean and bit-word normal forms (`nnf`, `anf`, `dnf`, `cnf`, `collect`).
pub mod bool_nf;
mod bool_nnf;
/// Iterative DAG-memoized symbolic differentiation (`derivative`).
pub mod deriv;
/// Self-certified symbolic antiderivatives (`integral`, `§9.2`).
pub mod integral;
mod integral_elem;
/// Exact sparse multivariate polynomials in graded lexicographic positional order.
pub mod poly;
mod poly_expand;
mod poly_mono;
/// Domain-aware algebraic simplification and float `#reals` opt-in guard.
pub mod simplify;
mod simplify_rules;
/// Bidirectional pure-ZIR lowering (`from_zir_region` / `to_zir_region`).
pub mod zir;
mod zir_lower;

pub use arena::{SymArena, SymNode};
pub use assumptions::{
    BinderAssumptions, BinderSpec, domain_excludes_zero, domain_proves_nonneg,
    domain_proves_positive,
};
pub use bool_anf::{anf, collect};
pub use bool_nf::{cnf, dnf};
pub use bool_nnf::nnf;
pub use deriv::derivative;
pub use integral::{NoClosedFormReason, integral};
pub use poly::Poly;
pub use poly_expand::expand;
pub use poly_mono::Monomial;
pub use simplify::{domain_proves_nonzero, simplify};
pub use zir::{ZirSymBundle, from_zir_region, from_zir_region_with_math};
pub use zir_lower::{to_zir_region, to_zir_region_with_math};

/// Default bit-width cap for exact constant integer/rational exponentiation.
pub const MAX_EXACT_POW_BITS: u64 = DEFAULT_POW_MAX_BITS;

/// Compact `Copy` handle into a hash-consed [`SymArena`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SymId(pub u32);

impl Id for SymId {
    #[inline]
    fn from_u32(raw: u32) -> Self {
        Self(raw)
    }

    #[inline]
    fn to_u32(self) -> u32 {
        self.0
    }
}

impl fmt::Display for SymId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "s{}", self.0)
    }
}

/// Scalar carrier domain of a symbolic expression node.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SymCarrier {
    /// Arbitrary-precision exact integer (`int`) or bit-word operand.
    Int,
    /// Arbitrary-precision exact rational (`rat`).
    Rat,
    /// Canonical IEEE 754 binary64 float (`f64`).
    F64,
    /// Canonical IEEE 754 binary32 float (`f32`).
    F32,
    /// Boolean (`bool`).
    Bool,
}

impl SymCarrier {
    /// Returns `true` for IEEE floating-point carriers (`F64` or `F32`).
    #[must_use]
    pub const fn is_float(self) -> bool {
        matches!(self, Self::F64 | Self::F32)
    }

    /// Returns `true` for exact numeric carriers (`Int` or `Rat`).
    #[must_use]
    pub const fn is_exact_numeric(self) -> bool {
        matches!(self, Self::Int | Self::Rat)
    }

    /// Returns `true` for any numeric carrier (`Int`, `Rat`, `F64`, `F32`).
    #[must_use]
    pub const fn is_numeric(self) -> bool {
        !matches!(self, Self::Bool)
    }

    /// Converts to the corresponding [`ZirType`].
    #[must_use]
    pub const fn to_zir_type(self) -> ZirType {
        match self {
            Self::Int => ZirType::Int,
            Self::Rat => ZirType::Rat,
            Self::F64 => ZirType::F64,
            Self::F32 => ZirType::F32,
            Self::Bool => ZirType::Bool,
        }
    }

    /// Extracts a [`SymCarrier`] from a scalar [`ZirType`], returning `None`
    /// for non-scalar or union/unknown ZIR types.
    #[must_use]
    pub const fn from_zir_type(ty: &ZirType) -> Option<Self> {
        match ty {
            ZirType::Int => Some(Self::Int),
            ZirType::Rat => Some(Self::Rat),
            ZirType::F64 => Some(Self::F64),
            ZirType::F32 => Some(Self::F32),
            ZirType::Bool => Some(Self::Bool),
            _ => None,
        }
    }

    pub(crate) const fn tag(self) -> u8 {
        match self {
            Self::Int => 0,
            Self::Rat => 1,
            Self::F64 => 2,
            Self::F32 => 3,
            Self::Bool => 4,
        }
    }
}

/// Law set governing floating-point algebraic rewrites (`§9.1` Rule 3).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum AlgebraLaws {
    /// Normative default: strict IEEE 754 semantics; associative, distributive,
    /// and cancellation rewrites on `f64`/`f32` are forbidden.
    #[default]
    StrictIeee,
    /// Explicit opt-in (`laws: #reals`): permits real-algebra rewrites on float
    /// expressions and records [`SemanticChange::FloatRealLaws`] on the result.
    Reals,
}

/// Semantic preservation classification attached to symbolic transform results.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum SemanticChange {
    /// Bit-identical / exact equivalence under Zed's default semantics.
    #[default]
    Exact,
    /// One or more real-number algebraic rewrites were applied to a float
    /// expression under explicit [`AlgebraLaws::Reals`] opt-in (`§9.1` Rule 3).
    FloatRealLaws,
}

impl SemanticChange {
    /// Joins two semantic-change flags (`FloatRealLaws` dominates `Exact`).
    #[must_use]
    pub const fn join(self, other: Self) -> Self {
        match (self, other) {
            (Self::Exact, Self::Exact) => Self::Exact,
            _ => Self::FloatRealLaws,
        }
    }
}

/// Deterministic structural work / term-count budget `W` (`§9.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct WorkBudget(pub usize);

impl WorkBudget {
    /// Default work budget (`4,096` terms/nodes).
    pub const DEFAULT: Self = Self(4_096);

    /// Creates a budget capped at `limit` terms/clauses/nodes.
    #[must_use]
    pub const fn new(limit: usize) -> Self {
        Self(limit)
    }

    /// Returns the numeric limit `W`.
    #[must_use]
    pub const fn limit(self) -> usize {
        self.0
    }
}

impl Default for WorkBudget {
    fn default() -> Self {
        Self::DEFAULT
    }
}

/// Proof-carrying rule tag recorded in [`SymRewriteTrace`] (`§9.1` Rule 1).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SymRewriteRule {
    /// Constant folding over exact integers/rationals or exact IEEE ops.
    ConstantFold,
    /// Exact ring/algebraic identity (`x + 0`, `x * 1`, `--x`, etc.).
    AlgebraicIdentity,
    /// Exact commutative-ring polynomial expansion in graded-lex order.
    CommRingExpand,
    /// Domain-assumption non-zero cancellation (`(x * y) div y -> x` for `y != 0`).
    DomainNonZeroCancel,
    /// Opt-in real-algebra rewrite on IEEE floats (`laws: #reals`).
    FloatRealLaw,
    /// Derivative of a constant (`d/dx c = 0`).
    DerivConst,
    /// Derivative of a variable (`d/dx x = 1`, `d/dx y = 0`).
    DerivVar,
    /// Derivative of unary negation (`d/dx (-u) = -u'`).
    DerivNeg,
    /// Sum rule (`d/dx (u + v) = u' + v'`).
    DerivSum,
    /// Difference rule (`d/dx (u - v) = u' - v'`).
    DerivDiff,
    /// Product rule (`d/dx (u * v) = u' * v + u * v'`).
    DerivProduct,
    /// Quotient rule (`d/dx (u / v) = (u' * v - u * v') / (v * v)`).
    DerivQuotient,
    /// Power rule (`d/dx u^k = k * u^(k-1) * u'` or general exponential power).
    DerivPower,
    /// Chain rule for `exp(u)`.
    DerivExp,
    /// Chain rule for `log(u)`.
    DerivLog,
    /// Chain rule for `sin(u)`.
    DerivSin,
    /// Chain rule for `cos(u)`.
    DerivCos,
    /// Order-preserving De Morgan negation normal form (`§9.2`).
    BoolDeMorgan,
    /// Double negation elimination (`!!x -> x`).
    BoolDoubleNeg,
    /// Failure-safe Boolean identity (`true && x -> x`, etc.).
    BoolIdentity,
    /// Zhegalkin / `BoolRing` algebraic normal form (`anf`).
    BoolAnf,
    /// Disjunctive normal form (`dnf`).
    BoolDnf,
    /// Conjunctive normal form (`cnf`).
    BoolCnf,
    /// Greedy common-literal factoring (`collect`).
    BoolCollect,
    /// Polynomial term-wise antiderivative (`integral`).
    IntegralPoly,
    /// Elementary linear-substitution antiderivative (`integral`).
    IntegralElementary,
    /// Integration constant addition (`F(x) + c`).
    IntegralConstAdd,
}

/// One atomic proof-carrying symbolic rewrite step (`§9.1` Rule 1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SymRewriteStep {
    /// Named algebraic/logical rule justifying this transformation.
    pub rule: SymRewriteRule,
    /// Alpha-invariant BLAKE3 digest before this step.
    pub before: Digest,
    /// Alpha-invariant BLAKE3 digest after this step.
    pub after: Digest,
    /// Whether this step relied on opt-in float real laws.
    pub semantic_change: SemanticChange,
}

/// Ordered proof-carrying rewrite trace linking initial and final digests.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymRewriteTrace {
    /// Initial expression content address.
    pub initial: Digest,
    /// Final expression content address.
    pub final_digest: Digest,
    /// Joined semantic change across all applied steps.
    pub semantic_change: SemanticChange,
    /// Ordered rewrite steps applied during normalization.
    pub steps: Vec<SymRewriteStep>,
}

/// Result of a proof-carrying symbolic transformation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SymTransformResult {
    /// Transformed root handle inside the [`SymArena`].
    pub expr: SymId,
    /// Proof-carrying rewrite trace and semantic-change flag.
    pub trace: SymRewriteTrace,
}

/// Deterministic structural refusals and errors from symbolic operations.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum SymRefusal {
    /// Structural anti-blowup budget refusal triggered BEFORE allocating (`§9.2`).
    #[error("{operation} predicted {predicted} terms/nodes, exceeding work budget {limit}")]
    BudgetExceeded {
        /// Name of the refused operation (`poly_mul`, `poly_pow`, `dnf`, `cnf`, `anf`, ...).
        operation: &'static str,
        /// Deterministic predicted output size.
        predicted: usize,
        /// Configured `WorkBudget` limit `W`.
        limit: usize,
    },
    /// Real-algebra float rewrite attempted without explicit `AlgebraLaws::Reals` (`§9.1` Rule 3).
    #[error("{op} on floating-point expressions requires explicit AlgebraLaws::Reals opt-in")]
    FloatRealLawsRequired {
        /// Operation name that refused float real-algebra rewriting.
        op: &'static str,
    },
    /// Incompatible scalar carriers combined in one operation.
    #[error("carrier mismatch: expected {expected:?}, found {found:?}")]
    CarrierMismatch {
        /// Expected scalar carrier.
        expected: SymCarrier,
        /// Actual scalar carrier encountered.
        found: SymCarrier,
    },
    /// Non-polynomial expression passed to polynomial normalization (`expand`).
    #[error("expression {id} is outside the exact polynomial fragment")]
    NonPolynomialExpr {
        /// Offending node handle.
        id: SymId,
    },
    /// Potentially failing operand cannot be reordered or duplicated (`§9.2`).
    #[error("{operation} refused because operand {id} may yield a failure atom")]
    MayFailOperand {
        /// Boolean normalization pass that refused reordering.
        operation: &'static str,
        /// Potentially failing expression node.
        id: SymId,
    },
    /// Exact division or modulo by zero encountered during constant folding.
    #[error("symbolic division by zero")]
    DivisionByZero,
    /// Exact integer/rational exponentiation exceeded bit-width cap.
    #[error("exact exponentiation exceeded {max_bits}-bit limit")]
    NumericOverflow {
        /// Configured bit-width ceiling.
        max_bits: u64,
    },
    /// Unknown or out-of-bounds [`SymId`] handle.
    #[error("invalid symbolic expression id {id}")]
    InvalidSymId {
        /// Out-of-bounds handle.
        id: SymId,
    },
    /// ZIR node cannot be lifted to or lowered from symbolic expressions.
    #[error("unsupported ZIR node {node}: {reason}")]
    UnsupportedZirNode {
        /// Offending ZIR node (or `NodeId(u32::MAX)` when lowering out of symbolic).
        node: NodeId,
        /// Human-readable refusal reason.
        reason: &'static str,
    },
    /// ZIR region does not match the pure single-result symbolic fragment.
    #[error("unsupported ZIR region {region}: {reason}")]
    UnsupportedZirRegion {
        /// Offending ZIR region.
        region: RegionId,
        /// Human-readable refusal reason.
        reason: &'static str,
    },
    /// Underlying ZIR builder/validator error.
    #[error("invalid ZIR module: {0}")]
    InvalidZir(#[from] zed_zir::ZirError),
    /// Symbolic integration failed closed with `#noClosedForm(why: reason)` (`§9.2`).
    #[error("#noClosedForm(why: {reason})")]
    NoClosedForm {
        /// Normative refusal reason (`#notInCarrier`, `#notElementary`, `#outsideFragment`).
        reason: NoClosedFormReason,
    },
}
