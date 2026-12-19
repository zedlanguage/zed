//! Generalized `@approx(relErr:, absErr:, prefer:, strategy:)` annotation
//! parsing, validation, composition checking, static error-budget bridging,
//! and deterministic reference-oracle verdicts (`design/04-05 §1, §3, §4, §5, §6`).
//!
//! - **Strict default:** unannotated float arithmetic stays strict IEEE 754;
//!   every approximation is lexical (`@approx` on a function or expression) and
//!   no ambient fast-math switch exists.
//! - **Validation:** named arguments only; unknown, duplicate, positional,
//!   non-constant, negative, NaN, infinite, zero-without-companion, and
//!   sub-roundoff tolerances are rejected with `E_APPROX_*` diagnostics carrying
//!   closed repairs. `prefer:` and `strategy:` vocabularies are closed.
//! - **Composition:** dead branches are excluded; `@approx` is rejected inside
//!   `@cryptosafe` scopes and on secret-dependent values; `Fixed(m, n)` /
//!   `Quant(...)` targets, operation families, carriers, purity, and strict
//!   declared return precision are checked. Accepted sites carry
//!   `#approx(relErr, absErr)` into the `inexact` precision lattice.
//! - **Budgets:** declaration-level sites are bridged to
//!   [`crate::error_bounds`] symbolic Taylor verification.
//! - **Oracle:** [`check_approx_oracle`] decides `|v - y| <= absErr + relErr * |y|`
//!   exactly over rationals while preserving IEEE NaN, infinity, and signed-zero rules.
//!
//! All walkers are strictly iterative (`O(V + E)`); report lookups are `O(1)`.

#![forbid(unsafe_code)]

mod budget;
mod check;
mod check_site;
mod compat;
mod oracle;
mod spec;

use zed_diag::DiagBag;
use zed_hash::FastHashMap;
use zed_num::Rat;
use zed_span::Span;
use zed_syntax::ast::{DeclId, ExprId};

use crate::error_bounds::NumericCarrier;
use crate::inexact::{ApproxBounds, PrecisionLevel};

pub use self::check::{check_unit_approx, check_unit_approx_with_config};
pub use self::oracle::{
    ApproxOracleVerdict, OracleFailure, OracleValue, check_approx_oracle,
    parse_canonical_float_token, total_order_key_f32, total_order_key_f64,
};
pub(crate) use self::spec::classify_tolerance;
pub use self::spec::{ToleranceValue, parse_approx_args};

/// Unknown named `@approx` parameter (only `relErr`, `absErr`, `prefer`, `strategy`).
pub const E_APPROX_UNKNOWN_PARAM: &str = "E_APPROX_UNKNOWN_PARAM";
/// Duplicate named `@approx` parameter.
pub const E_APPROX_DUPLICATE_PARAM: &str = "E_APPROX_DUPLICATE_PARAM";
/// Positional or value-less (`relErr:`) `@approx` argument.
pub const E_APPROX_POSITIONAL_ARG: &str = "E_APPROX_POSITIONAL_ARG";
/// Tolerance that is not a compile-time numeric constant.
pub const E_APPROX_NONCONST_TOLERANCE: &str = "E_APPROX_NONCONST_TOLERANCE";
/// Negative tolerance.
pub const E_APPROX_NEGATIVE_TOLERANCE: &str = "E_APPROX_NEGATIVE_TOLERANCE";
/// NaN or infinite tolerance.
pub const E_APPROX_NONFINITE_TOLERANCE: &str = "E_APPROX_NONFINITE_TOLERANCE";
/// Zero tolerance without a strictly positive companion tolerance.
pub const E_APPROX_ZERO_TOLERANCE: &str = "E_APPROX_ZERO_TOLERANCE";
/// Neither `relErr:` nor `absErr:` given (or `prefer: #fixed` without `absErr:`).
pub const E_APPROX_MISSING_TOLERANCE: &str = "E_APPROX_MISSING_TOLERANCE";
/// Positive tolerance below the carrier unit roundoff (`relErr`) or underflow floor (`absErr`).
pub const E_APPROX_BELOW_ROUNDOFF: &str = "E_APPROX_BELOW_ROUNDOFF";
/// Unknown `prefer:` atom.
pub const E_APPROX_UNKNOWN_PREFER: &str = "E_APPROX_UNKNOWN_PREFER";
/// Unknown `strategy:` atom.
pub const E_APPROX_UNKNOWN_STRATEGY: &str = "E_APPROX_UNKNOWN_STRATEGY";
/// `strategy:` names a lowering family inapplicable to the annotated operations or carrier.
pub const E_APPROX_STRATEGY_MISMATCH: &str = "E_APPROX_STRATEGY_MISMATCH";
/// `prefer:` conflicts with a declared `Fixed(m, n)` / `Quant(...)` target.
pub const E_APPROX_TARGET_CONFLICT: &str = "E_APPROX_TARGET_CONFLICT";
/// `@approx` inside a `@cryptosafe` scope.
pub const E_APPROX_CRYPTOSAFE: &str = "E_APPROX_CRYPTOSAFE";
/// `@approx` on a value that depends on `#secret` data.
pub const E_APPROX_SECRET_DEPENDENT: &str = "E_APPROX_SECRET_DEPENDENT";
/// `@approx` on a non-numeric expression or an unsupported declaration form.
pub const E_APPROX_NON_NUMERIC: &str = "E_APPROX_NON_NUMERIC";
/// `@approx` on an expression with external (port) effects.
pub const E_APPROX_IMPURE: &str = "E_APPROX_IMPURE";
/// `@approx` function declaring a strict (`#exact` / `#ieee` / `inexact(false)`) return.
pub const E_APPROX_STRICT_CONFLICT: &str = "E_APPROX_STRICT_CONFLICT";
/// `@approx` budget could not be statically verified while `verify_budgets` is enabled.
pub const E_APPROX_UNVERIFIED_BUDGET: &str = "E_APPROX_UNVERIFIED_BUDGET";
/// `prefer:` format cannot meet the stated budget (falls back to the strict carrier).
pub const W_APPROX_PREFER_UNSATISFIABLE: &str = "W_APPROX_PREFER_UNSATISFIABLE";
/// Declaration-level budget could not be lowered for static verification.
pub const W_APPROX_BUDGET_UNVERIFIED: &str = "W_APPROX_BUDGET_UNVERIFIED";

/// Closed `prefer:` vocabulary (`design/04-05 §4`, `§5`, `§6`). Hints never weaken budgets.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ApproxPreferHint {
    /// Auto-integerization into `Fixed(m, n)` (`#fixed`, requires `absErr:`).
    Fixed,
    /// IEEE binary32 compute.
    F32,
    /// IEEE binary16 compute.
    F16,
    /// bfloat16 compute.
    Bf16,
    /// 8-bit float (`#fp8`, `E4M3` mantissa step).
    Fp8,
    /// 8-bit integer quantized compute.
    I8,
    /// 4-bit integer quantized compute.
    I4,
    /// BitNet ternary (`#t1_58`).
    T1_58,
    /// Throughput-oriented lowering.
    Speed,
    /// Area-oriented (`#hdl`/`#mcu`) lowering.
    Area,
    /// Target fast float approximation.
    Fast,
}

impl ApproxPreferHint {
    /// Parses a `prefer:` atom name (without `#`).
    #[must_use]
    pub fn from_atom(name: &str) -> Option<Self> {
        Some(match name {
            "fixed" => Self::Fixed,
            "f32" => Self::F32,
            "f16" => Self::F16,
            "bf16" => Self::Bf16,
            "fp8" => Self::Fp8,
            "i8" => Self::I8,
            "i4" => Self::I4,
            "t1_58" => Self::T1_58,
            "speed" => Self::Speed,
            "area" => Self::Area,
            "fast" => Self::Fast,
            _ => return None,
        })
    }

    /// Relative step `2^-p` of the preferred numeric format (`None` for non-format hints).
    #[must_use]
    pub const fn format_precision_bits(self) -> Option<u16> {
        match self {
            Self::F32 => Some(24),
            Self::F16 => Some(11),
            Self::Bf16 => Some(8),
            Self::Fp8 => Some(4),
            Self::I8 => Some(7),
            Self::I4 => Some(3),
            Self::T1_58 => Some(1),
            Self::Fixed | Self::Speed | Self::Area | Self::Fast => None,
        }
    }

    /// `true` for quantized (`Quant(...)`-style) formats.
    #[must_use]
    pub const fn is_quantized(self) -> bool {
        matches!(self, Self::Fp8 | Self::I8 | Self::I4 | Self::T1_58)
    }

    /// `true` for floating-point compute formats.
    #[must_use]
    pub const fn is_float_format(self) -> bool {
        matches!(self, Self::F32 | Self::F16 | Self::Bf16 | Self::Fp8)
    }
}

/// Closed `strategy:` vocabulary (`design/04-05 §4.2`, `§7`, `§8.4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ApproxStrategy {
    /// Compiler-selected compliant sequence.
    Auto,
    /// Remez minimax polynomial (Estrin/Horner).
    Poly,
    /// Table lookup (SIMD LUT).
    Lut,
    /// Hardware estimate plus Newton–Raphson / Goldschmidt refinement.
    Newton,
    /// Shift-add CORDIC.
    Cordic,
    /// Certified Strassen–Winograd bilinear recursion.
    Strassen,
    /// Quantized compute.
    Quantize,
    /// Ozaki II CRT `fp64` emulation.
    Ozaki2,
    /// TensorFloat-32 compute.
    Tf32,
    /// Piecewise-linear approximation.
    Pwl,
    /// Schraudolph coarse exponent/logarithm.
    Schraudolph,
}

impl ApproxStrategy {
    /// Parses a `strategy:` atom name (without `#`).
    #[must_use]
    pub fn from_atom(name: &str) -> Option<Self> {
        Some(match name {
            "auto" => Self::Auto,
            "poly" | "remez" => Self::Poly,
            "lut" => Self::Lut,
            "newton" | "goldschmidt" => Self::Newton,
            "cordic" => Self::Cordic,
            "strassen" => Self::Strassen,
            "quantize" => Self::Quantize,
            "ozaki2" => Self::Ozaki2,
            "tf32" => Self::Tf32,
            "pwl" => Self::Pwl,
            "schraudolph" => Self::Schraudolph,
            _ => return None,
        })
    }
}

/// Validated `@approx(...)` contract.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ApproxAnnotSpec {
    /// Relative budget (`None` when absent or written as an explicit zero).
    pub rel_err: Option<Rat>,
    /// Absolute budget (`None` when absent or written as an explicit zero).
    pub abs_err: Option<Rat>,
    /// Optional lowering preference.
    pub prefer: Option<ApproxPreferHint>,
    /// Optional lowering strategy.
    pub strategy: Option<ApproxStrategy>,
    /// Span of the `@approx(...)` annotation.
    pub span: Span,
}

impl ApproxAnnotSpec {
    /// `#approx(relErr, absErr)` bounds carried into the `inexact` lattice.
    #[must_use]
    pub fn bounds(&self) -> ApproxBounds {
        ApproxBounds::new(self.rel_err.clone(), self.abs_err.clone())
    }

    /// Precision level produced by this site.
    #[must_use]
    pub fn precision(&self) -> PrecisionLevel {
        PrecisionLevel::Approx(self.bounds())
    }

    /// Allowed pointwise error `absErr + relErr * |y|` for exact reference `y`.
    #[must_use]
    pub fn allowed_error(&self, exact: &Rat) -> Rat {
        let abs = self.abs_err.clone().unwrap_or_default();
        let rel = self
            .rel_err
            .as_ref()
            .map_or_else(Rat::zero, |r| r.mul(&exact.abs()));
        abs.add(&rel)
    }
}

/// Location of an `@approx` site.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ApproxSiteKind {
    /// Declaration-level `@approx(...) f(...) = ...`.
    Decl(DeclId),
    /// Expression-level `@approx(...) expr`.
    Expr(ExprId),
}

/// Static budget verification verdict for one site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BudgetVerdict {
    /// Symbolic Taylor analysis proved the stated budget.
    Verified {
        /// Proved total absolute error bound.
        total_abs_error: Rat,
    },
    /// Verification refused with the given diagnostic code.
    Refused(&'static str),
    /// Budget not statically lowered (expression-level or unsupported form).
    NotChecked,
}

/// One checked `@approx` site.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ApproxSite {
    /// Site location.
    pub kind: ApproxSiteKind,
    /// Enclosing declaration name.
    pub owner: String,
    /// Validated contract (`None` when argument validation failed).
    pub spec: Option<ApproxAnnotSpec>,
    /// Numeric carrier of the annotated value (`None` when non-numeric/unknown).
    pub carrier: Option<NumericCarrier>,
    /// `true` when inside a `@cryptosafe` scope.
    pub in_cryptosafe: bool,
    /// Static budget verdict.
    pub budget: BudgetVerdict,
    /// `true` when the site raised no error diagnostics.
    pub accepted: bool,
}

/// Checker configuration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ApproxConfig {
    /// Bridge declaration-level sites to `error_bounds` symbolic Taylor verification.
    pub verify_budgets: bool,
    /// Reject `@approx` on values carrying `#secret` taint.
    pub check_secret_flows: bool,
}

impl Default for ApproxConfig {
    fn default() -> Self {
        Self {
            verify_budgets: true,
            check_secret_flows: true,
        }
    }
}

/// Unit-wide `@approx` report with `O(1)` site lookups.
#[derive(Clone, Debug, Default)]
pub struct ApproxReport {
    /// All live sites in deterministic walk order.
    pub sites: Vec<ApproxSite>,
    /// Numeric DAGs and budgets discharged during this walk, for certificate replay.
    pub verified: Vec<crate::error_bounds::CheckedApproxSite>,
    /// Diagnostics (errors and warnings).
    pub diags: DiagBag,
    by_expr: FastHashMap<ExprId, usize>,
    by_decl: FastHashMap<DeclId, usize>,
}

impl ApproxReport {
    fn record_verified(&mut self, site: crate::error_bounds::CheckedApproxSite) -> BudgetVerdict {
        let total_abs_error = site.total_abs_error.clone();
        self.verified.push(site);
        BudgetVerdict::Verified { total_abs_error }
    }

    fn push_site(&mut self, site: ApproxSite) {
        let idx = self.sites.len();
        match site.kind {
            ApproxSiteKind::Expr(e) => {
                self.by_expr.insert(e, idx);
            }
            ApproxSiteKind::Decl(d) => {
                self.by_decl.insert(d, idx);
            }
        }
        self.sites.push(site);
    }

    /// `O(1)` lookup of an expression-level site.
    #[must_use]
    pub fn site_for_expr(&self, expr: ExprId) -> Option<&ApproxSite> {
        self.by_expr.get(&expr).and_then(|&i| self.sites.get(i))
    }

    /// `O(1)` lookup of a declaration-level site (outermost annotated `DeclId`).
    #[must_use]
    pub fn site_for_decl(&self, decl: DeclId) -> Option<&ApproxSite> {
        self.by_decl.get(&decl).and_then(|&i| self.sites.get(i))
    }

    /// `true` iff any error diagnostic was emitted.
    #[must_use]
    pub fn has_errors(&self) -> bool {
        self.diags.error_count() > 0
    }

    /// Number of accepted sites.
    #[must_use]
    pub fn accepted_count(&self) -> usize {
        self.sites.iter().filter(|s| s.accepted).count()
    }

    /// `true` iff a diagnostic with `code` was emitted.
    #[must_use]
    pub fn has_code(&self, code: &str) -> bool {
        self.diags
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == code)
    }
}
