//! Frontend static roundoff/quantization error-bound checking, `@approx(...)`
//! budget validation (`design/04-05 §4.1, §4.3`), and `@approx(absErr: e, prefer: #fixed)`
//! auto-integerization planning (`design/04-05 §5`).
//!
//! Strictly iterative (`O(V + E)`), `#![forbid(unsafe_code)]`, Layer-2 clean
//! (depends only on `zed-syntax`, `zed-types`, `zed-domains`, `zed-num`, `zed-diag`,
//! producing portable [`LoweredNumericDag`] obligations for independent tiny-TCB
//! `zed-verify::fptaylor` replay).

#![forbid(unsafe_code)]

pub mod annot;
mod elem;
mod eval;
mod interval;
pub mod lower;
mod lower_util;
pub mod plan;

use zed_diag::DiagDoc;
use zed_intern::Interner;
use zed_num::{FloatFormat, Int, Rat};
use zed_resolve::ResolvedUnit;
use zed_span::Span;
use zed_syntax::ast::{AstArena, DeclId};

use crate::env::TypedUnit;

pub use self::annot::parse_approx_annot;
pub use self::lower::check_ast_approx_bounds;
pub use self::lower_util::is_exact_const_in_carrier;
pub use self::plan::{
    FixedAutoPlan, FixedContainer, check_lowered_dag, plan_fixed_auto, verify_fixed_carrier,
};

/// Permanent diagnostic code for invalid/non-positive/sub-ULP `@approx` budgets (`§4.1` rule 1).
pub const E_APPROX_INVALID_BUDGET: &str = "E_APPROX_INVALID_BUDGET";
/// Permanent diagnostic code for unbounded, infinite, or `may_nan` inputs under `@approx` (`§4.3`).
pub const E_APPROX_UNBOUNDED_INPUT: &str = "E_APPROX_UNBOUNDED_INPUT";
/// Permanent diagnostic code for domain/derivative singularities under `@approx` (`§4.3`).
pub const E_APPROX_SINGULARITY: &str = "E_APPROX_SINGULARITY";
/// Permanent diagnostic code when proved symbolic Taylor error exceeds `@approx` budget (`§4.3`).
pub const E_APPROX_BUDGET_EXCEEDED: &str = "E_APPROX_BUDGET_EXCEEDED";
/// Permanent diagnostic code when `Fixed(m, n)` overflows or `@approx(..., prefer: #fixed)` cannot fit (`§5`).
pub const E_FIXED_OVERFLOW: &str = "E_FIXED_OVERFLOW";

/// Numeric carrier and rounding model for frontend error-bound checking.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NumericCarrier {
    /// Exact rational/integer arithmetic.
    Exact,
    /// IEEE 754 binary16 (`u = 2^-11`).
    F16,
    /// bfloat16 (`u = 2^-8`).
    Bf16,
    /// IEEE 754 binary32 (`u = 2^-24`).
    F32,
    /// IEEE 754 binary64 (`u = 2^-53`).
    F64,
    /// Extended GPU/CPU floating-point format (`f128`, `tf32`, `f8*`, `f6*`, `f4e2m1`, `e8m0`).
    ExtFloat(FloatFormat),
    /// Fixed-point `Fixed(m, n)` (signed) or `UFixed(m, n)` (unsigned).
    Fixed {
        /// Integer bits `m`.
        int_bits: u16,
        /// Fractional bits `n`.
        frac_bits: u16,
        /// `true` for signed `Fixed`, `false` for unsigned `UFixed`.
        signed: bool,
    },
}

impl NumericCarrier {
    /// Exact rational unit roundoff `u` (`0` for exact and fixed-point carriers).
    #[must_use]
    pub fn unit_roundoff(self) -> Rat {
        match self {
            Self::F16 => rat_inv_pow2(11),
            Self::Bf16 => rat_inv_pow2(8),
            Self::F32 => rat_inv_pow2(24),
            Self::F64 => rat_inv_pow2(53),
            Self::ExtFloat(fmt) => fmt.unit_roundoff_rat(),
            Self::Exact | Self::Fixed { .. } => Rat::zero(),
        }
    }

    /// Exact rational subnormal underflow / quantization floor `eta`.
    #[must_use]
    pub fn abs_floor(self) -> Rat {
        match self {
            Self::Exact => Rat::zero(),
            Self::F16 => rat_inv_pow2(25),
            Self::Bf16 => rat_inv_pow2(134),
            Self::F32 => rat_inv_pow2(150),
            Self::F64 => rat_inv_pow2(1075),
            Self::ExtFloat(fmt) => fmt.abs_floor_rat(),
            Self::Fixed { frac_bits, .. } => rat_inv_pow2(frac_bits.saturating_add(1)),
        }
    }

    /// Largest finite magnitude `(2^p - 1) * 2^(emax - p + 1)`; `None` for `Exact`/`Fixed`.
    #[must_use]
    pub fn max_finite(self) -> Option<Rat> {
        if let Self::ExtFloat(fmt) = self {
            return Some(fmt.max_finite_rat());
        }
        let (p, e) = match self {
            Self::F16 => (11u16, 5u16),
            Self::Bf16 => (8, 120),
            Self::F32 => (24, 104),
            Self::F64 => (53, 971),
            Self::Exact | Self::Fixed { .. } | Self::ExtFloat(_) => return None,
        };
        Some(Rat::from_int(
            Int::pow2(p).sub(&Int::one()).mul(&Int::pow2(e)),
        ))
    }

    /// Human-readable carrier name for diagnostics.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::Exact => "exact",
            Self::F16 => "f16",
            Self::Bf16 => "bf16",
            Self::F32 => "f32",
            Self::F64 => "f64",
            Self::ExtFloat(fmt) => fmt.canonical_name(),
            Self::Fixed { signed: true, .. } => "Fixed",
            Self::Fixed { signed: false, .. } => "UFixed",
        }
    }
}

/// Optional lowering preference on `@approx(..., prefer: ...)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ApproxPrefer {
    /// Default target-selected lowering.
    Default,
    /// Auto-integerize into provably overflow-free `Fixed(m, n)` (`prefer: #fixed`).
    Fixed,
    /// Target fast float approximation (`prefer: #fast`).
    Fast,
}

/// Parsed `@approx(absErr:, relErr:, prefer:, strategy:)` annotation contract.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ApproxSpec {
    /// Optional absolute error budget `absErr > 0`.
    pub abs_err: Option<Rat>,
    /// Optional relative error budget `relErr >= u(carrier)`.
    pub rel_err: Option<Rat>,
    /// Lowering preference (`#fixed`, `#fast`, or default).
    pub prefer: ApproxPrefer,
    /// Optional strategy atom name (e.g. `"ozaki2"`, `"cordic"`).
    pub strategy: Option<String>,
    /// Source span of the `@approx(...)` annotation.
    pub span: Span,
}

/// Closed rational interval `[lo, hi]` lowered from `zed-domains`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BoundInterval {
    /// Lower endpoint (`lo <= hi`).
    pub lo: Rat,
    /// Upper endpoint (`hi >= lo`).
    pub hi: Rat,
}

impl BoundInterval {
    /// Constructs a validated interval `[lo, hi]`, returning `None` if `lo > hi`.
    #[must_use]
    pub fn new(lo: Rat, hi: Rat) -> Option<Self> {
        (lo <= hi).then_some(Self { lo, hi })
    }
}

/// Portable lowered numeric DAG operation (maps 1-to-1 to `zed-verify::fptaylor::FpOp`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum LoweredOp {
    /// Bounded parameter `index` with name and domain `[lo, hi]`.
    Input {
        /// Positional input index.
        index: u32,
        /// Parameter name for diagnostics/witnesses.
        name: String,
        /// Closed rational domain enclosure from `zed-domains`.
        domain: BoundInterval,
    },
    /// Exact rational constant.
    Const(Rat),
    /// Unary negation `-a`.
    Neg(u32),
    /// Absolute value `|a|`.
    Abs(u32),
    /// Addition `a + b`.
    Add(u32, u32),
    /// Subtraction `a - b`.
    Sub(u32, u32),
    /// Multiplication `a * b`.
    Mul(u32, u32),
    /// Division `a / b`.
    Div(u32, u32),
    /// Fused multiply-add `a * b + c`.
    Fma(u32, u32, u32),
    /// Square root `sqrt(a)`.
    Sqrt(u32),
    /// Exponential `exp(a)`.
    Exp(u32),
    /// Natural logarithm `log(a)`.
    Log(u32),
    /// Sine `sin(a)`.
    Sin(u32),
    /// Cosine `cos(a)`.
    Cos(u32),
}

/// One node of a [`LoweredNumericDag`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LoweredNode {
    /// Lowered operation.
    pub op: LoweredOp,
    /// Rounding carrier applied at this node.
    pub carrier: NumericCarrier,
}

/// Topologically ordered portable numeric DAG emitted by frontend lowering.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LoweredNumericDag {
    /// Function or expression label.
    pub name: String,
    /// Span of the checked declaration/expression.
    pub span: Span,
    /// Nodes in strict topological order (output is the last node).
    pub nodes: Vec<LoweredNode>,
}

/// Verified `@approx` site produced by [`check_ast_approx_bounds`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedApproxSite {
    /// Parsed `@approx(...)` specification.
    pub spec: ApproxSpec,
    /// Carrier of the checked function/expression.
    pub carrier: NumericCarrier,
    /// Lowered portable DAG ready for `zed-verify::fptaylor` independent certification.
    pub dag: LoweredNumericDag,
    /// Sound real output enclosure `f(X)`.
    pub value_interval: BoundInterval,
    /// Proved first-order symbolic Taylor bound `E1`.
    pub first_order_error: Rat,
    /// Proved second-order remainder bound `R2`.
    pub remainder_error: Rat,
    /// Proved total absolute error bound `E1 + R2`.
    pub total_abs_error: Rat,
    /// Proved total relative error bound when `0 ∉ f(X)`.
    pub total_rel_error: Option<Rat>,
    /// Synthesized fixed-point plan when `spec.prefer == ApproxPrefer::Fixed`.
    pub fixed_plan: Option<FixedAutoPlan>,
}

/// Deterministic structural refusal for an `@approx` / `Fixed` site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ErrorBoundRefusal {
    /// Violates `design/04-05 §4.1` rule 1 (missing, non-positive, or `< u` budget).
    InvalidBudget {
        /// Annotation span.
        span: Span,
        /// Explanation.
        detail: String,
    },
    /// Input parameter lacks finite non-NaN `zed-domains` interval bounds.
    UnboundedInput {
        /// Annotation/function span.
        span: Span,
        /// Offending parameter name.
        param: String,
    },
    /// Unsupported expression or non-numeric carrier in `@approx` body.
    UnsupportedExpr {
        /// Expression span.
        span: Span,
        /// Explanation.
        detail: String,
    },
    /// Division by zero, `sqrt`/`log` domain violation, or `relErr` with `0 ∈ f(X)`.
    Singularity {
        /// Site span.
        span: Span,
        /// Operation or budget encountering the singularity.
        op: &'static str,
        /// Interval touching the singularity.
        interval: BoundInterval,
    },
    /// Proved error bound exceeds user budget, with concrete worst-case corner witness.
    BudgetExceeded {
        /// Site span.
        span: Span,
        /// Proved bound.
        proved: Rat,
        /// User budget.
        budget: Rat,
        /// Worst-case input witness `(name, value)`.
        witness: Vec<(String, Rat)>,
    },
    /// Fixed-point container overflow or infeasible auto-integerization.
    FixedOverflow {
        /// Site span.
        span: Span,
        /// Required integer bits (or `0` when synthesis could not fit `i128`).
        required_int_bits: u16,
        /// Declared integer bits.
        declared_int_bits: u16,
        /// Concrete worst-case corner witness `(name, value)`.
        witness: Vec<(String, Rat)>,
    },
}

/// Summary report emitted by [`check_ast_approx_bounds`].
#[derive(Clone, Debug, Default)]
pub struct ErrorBoundReport {
    /// Successfully verified `@approx` sites.
    pub verified: Vec<CheckedApproxSite>,
    /// Structured refusals for rejected sites.
    pub refusals: Vec<ErrorBoundRefusal>,
    /// Rendered diagnostics corresponding 1-to-1 with [`Self::refusals`].
    pub diagnostics: Vec<DiagDoc>,
}

/// Enforces `design/04-05 §4.1` rule 1: positive constant budget `>= u(carrier)`.
pub fn validate_approx_budget(
    carrier: NumericCarrier,
    spec: &ApproxSpec,
) -> Result<(), ErrorBoundRefusal> {
    if spec.abs_err.is_none() && spec.rel_err.is_none() {
        return Err(ErrorBoundRefusal::InvalidBudget {
            span: spec.span,
            detail: "`@approx(...)` requires at least one of `absErr:` or `relErr:`".to_owned(),
        });
    }
    if let Some(abs) = &spec.abs_err
        && !abs.is_positive()
    {
        return Err(ErrorBoundRefusal::InvalidBudget {
            span: spec.span,
            detail: format!("`@approx` `absErr` must be strictly positive, got {abs}"),
        });
    }
    if let Some(rel) = &spec.rel_err {
        if !rel.is_positive() {
            return Err(ErrorBoundRefusal::InvalidBudget {
                span: spec.span,
                detail: format!("`@approx` `relErr` must be strictly positive, got {rel}"),
            });
        }
        let u = carrier.unit_roundoff();
        if *rel < u {
            return Err(ErrorBoundRefusal::InvalidBudget {
                span: spec.span,
                detail: format!(
                    "`@approx` `relErr` ({rel}) is smaller than `{}` unit roundoff ({u})",
                    carrier.label()
                ),
            });
        }
    }
    if spec.prefer == ApproxPrefer::Fixed && spec.abs_err.is_none() {
        return Err(ErrorBoundRefusal::InvalidBudget {
            span: spec.span,
            detail: "`@approx(..., prefer: #fixed)` requires an explicit `absErr:` budget"
                .to_owned(),
        });
    }
    Ok(())
}

/// Converts an [`ErrorBoundRefusal`] into a structured [`DiagDoc`].
#[must_use]
pub fn refusal_to_diag(refusal: &ErrorBoundRefusal) -> DiagDoc {
    match refusal {
        ErrorBoundRefusal::InvalidBudget { span, detail } => {
            DiagDoc::error(E_APPROX_INVALID_BUDGET, *span, detail.clone()).with_note(
                "budget must be a positive compile-time constant at least the carrier unit roundoff u (`design/04-05 §4.1`)",
            )
        }
        ErrorBoundRefusal::UnboundedInput { span, param } => DiagDoc::error(
            E_APPROX_UNBOUNDED_INPUT,
            *span,
            format!("`@approx` input `{param}` lacks finite non-NaN static domain bounds"),
        )
        .with_note("refine the parameter with a bounded interval such as `f32[-1.0..=1.0]`"),
        ErrorBoundRefusal::UnsupportedExpr { span, detail } => {
            DiagDoc::error(E_APPROX_INVALID_BUDGET, *span, detail.clone())
        }
        ErrorBoundRefusal::Singularity { span, op, interval } => DiagDoc::error(
            E_APPROX_SINGULARITY,
            *span,
            format!(
                "`@approx` encounters a singularity in `{op}` on interval [{}, {}]",
                interval.lo, interval.hi
            ),
        )
        .with_note("narrow the input domain away from the singularity or switch to `absErr:`"),
        ErrorBoundRefusal::BudgetExceeded {
            span,
            proved,
            budget,
            witness,
        } => {
            let mut doc = DiagDoc::error(
                E_APPROX_BUDGET_EXCEEDED,
                *span,
                format!("proved error bound {proved} exceeds declared `@approx` budget {budget}"),
            );
            if !witness.is_empty() {
                let pts: Vec<String> = witness.iter().map(|(k, v)| format!("{k} = {v}")).collect();
                doc = doc.with_note(format!("worst-case corner witness: {}", pts.join(", ")));
            }
            doc
        }
        ErrorBoundRefusal::FixedOverflow {
            span,
            required_int_bits,
            declared_int_bits,
            witness,
        } => {
            let msg = if *declared_int_bits == 0 {
                "cannot synthesize an overflow-free fixed-point container meeting `absErr:`"
                    .to_owned()
            } else {
                format!(
                    "fixed-point overflow: requires {required_int_bits} integer bits, declared {declared_int_bits}"
                )
            };
            let mut doc = DiagDoc::error(E_FIXED_OVERFLOW, *span, msg);
            if !witness.is_empty() {
                let pts: Vec<String> = witness.iter().map(|(k, v)| format!("{k} = {v}")).collect();
                doc = doc.with_note(format!("overflow corner witness: {}", pts.join(", ")));
            }
            doc
        }
    }
}

/// Exact rational `2^-shift`.
#[must_use]
pub(crate) fn rat_inv_pow2(shift: u16) -> Rat {
    Rat::new(Int::one(), Int::pow2(shift)).unwrap_or_default()
}

/// Exact rational `2^shift`.
#[must_use]
pub(crate) fn rat_pow2(shift: u16) -> Rat {
    Rat::from_int(Int::pow2(shift))
}

/// Convenience helper invoking [`check_ast_approx_bounds`] from checked module outputs.
#[must_use]
pub fn check_unit_approx_bounds(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
) -> ErrorBoundReport {
    check_ast_approx_bounds(ast, top_decls, resolved, typed, interner)
}
