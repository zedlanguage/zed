//! Monotone precision-contamination flow lattice (`#exact < #ieee < #approx < #quantized`),
//! `inexact(b)` view, `zed-domains` exactness proofs, provenance tracing, unconditional
//! inexactness warnings, and dead-branch-excluded quiescent inter-procedural propagation
//! (`R6-01b/inexact-lat`, `design/04-05 §3`, `design/04-04 §2.5`).
//!
//! Strictly iterative `O(|AST| + V + E)`, zero global state, `#![forbid(unsafe_code)]`.

#![forbid(unsafe_code)]

mod ast_parse;
mod diag;
mod eval;
mod eval_expr;
mod eval_finish;
mod eval_stmt;
mod flow;
mod flow_edges;
mod lattice;
mod transfer;
mod transfer_call;

pub(crate) use self::lattice::parse_decimal_rat_exact;
pub(crate) use self::transfer::map_args_to_param_slots;

use std::fmt;

use zed_diag::DiagDoc;
use zed_ds::DenseMap;
use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_num::Rat;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::ExprId;

use crate::effects::DeadBranchTable;
use crate::env::TypedUnit;

pub use self::diag::{
    diag_inexact_eq_warning, diag_inexact_map_key_warning, diag_precision_invalid_approx,
    diag_precision_leak, diag_precision_non_removable,
};
pub use self::flow::{analyze_unit_precision, analyze_unit_precision_with_dead};
pub use self::lattice::{
    ExactIntBinOp, check_without_precision_rejected, exact_int_limit, is_exact_pow2_rat,
    is_int_cast_proved_exact, is_int_op_proved_exact, is_pow2_scale_proved_exact,
    is_rat_cast_proved_exact, is_rounding_fn_name, is_sterbenz_exact, is_unary_or_minmax_exact,
    is_widening_float_cast,
};

/// Permanent diagnostic code when a rounded, approximate, or quantized value leaks
/// into a stricter `inexact(false)` / `precision(...)` boundary (`design/04-05 §3.2`).
pub const E_PRECISION_LEAK: &str = "E_PRECISION_LEAK";
/// Permanent diagnostic code when `without inexact(...)` or `without precision(...)`
/// is attempted (`design/04-05 §3.1.3`, `design/04-04 §2.3.5`).
pub const E_PRECISION_NON_REMOVABLE: &str = "E_PRECISION_NON_REMOVABLE";
/// Permanent diagnostic code when `#approx(...)` or `@approx(...)` carries malformed,
/// non-constant, negative, or unknown error-bound arguments.
pub const E_PRECISION_INVALID_APPROX: &str = "E_PRECISION_INVALID_APPROX";
/// Unconditional warning for `==` or `!=` involving an inexact, `#approx`, or `#quantized`
/// value (`design/04-05 §3.2`). Never halts compilation.
pub const W_INEXACT_EQ: &str = "W_INEXACT_EQ";
/// Unconditional warning for exact equality on a rounded inexact expression
/// (`round(x * 100.0) == 3`) where upstream rounding can cross a halfway tie (`§3.2`).
pub const W_INEXACT_ROUNDED_EQ: &str = "W_INEXACT_ROUNDED_EQ";
/// Unconditional warning for using an inexact/`#approx`/`#quantized` float as a
/// collection/map/set key (`design/04-05 §3.2`). Never halts compilation.
pub const W_INEXACT_MAP_KEY: &str = "W_INEXACT_MAP_KEY";

/// Optional pointwise relative and absolute error bounds carried by `#approx(relErr, absErr)`.
///
/// `None` denotes an unbounded error component (`+∞`), so `Some(x) <= Some(y)` iff `x <= y`
/// and `Some(_) <= None`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct ApproxBounds {
    /// Proved or declared relative error bound (`None` = unconstrained).
    pub rel_err: Option<Rat>,
    /// Proved or declared absolute error bound (`None` = unconstrained).
    pub abs_err: Option<Rat>,
}

impl ApproxBounds {
    /// Unconstrained `#approx` bounds `(None, None)`.
    #[must_use]
    pub const fn unbounded() -> Self {
        Self {
            rel_err: None,
            abs_err: None,
        }
    }

    /// Constructs bounds with explicit optional relative and absolute error budgets.
    ///
    /// When exactly one bound is specified (`Some`), the omitted companion bound defaults
    /// to `Some(0r)` (`design/04-05 §4.1`) rather than unbounded (`+∞`), so single-bound
    /// `#approx(relErr: 1e-4)` satisfies `#approx(relErr: 1e-2, absErr: 1e-2)` and
    /// `#approx(relErr: 1e-3)` does not satisfy `#approx(absErr: 1e-3)`.
    /// Only `(None, None)` represents unbounded `#approx`.
    #[must_use]
    pub fn new(rel_err: Option<Rat>, abs_err: Option<Rat>) -> Self {
        match (rel_err, abs_err) {
            (None, None) => Self::unbounded(),
            (Some(r), None) => Self {
                rel_err: Some(r),
                abs_err: Some(Rat::zero()),
            },
            (None, Some(a)) => Self {
                rel_err: Some(Rat::zero()),
                abs_err: Some(a),
            },
            (Some(r), Some(a)) => Self {
                rel_err: Some(r),
                abs_err: Some(a),
            },
        }
    }
}

impl fmt::Display for ApproxBounds {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match (&self.rel_err, &self.abs_err) {
            (Some(r), Some(a)) if r.is_zero() && !a.is_zero() => write!(f, "absErr: {a}"),
            (Some(r), Some(a)) if !r.is_zero() && a.is_zero() => write!(f, "relErr: {r}"),
            (Some(r), Some(a)) => write!(f, "relErr: {r}, absErr: {a}"),
            (Some(r), None) => write!(f, "relErr: {r}"),
            (None, Some(a)) => write!(f, "absErr: {a}"),
            (None, None) => f.write_str("unbounded"),
        }
    }
}

/// Monotone precision-contamination lattice (`design/04-05 §3`):
/// `#exact < #ieee < #approx(relErr, absErr) < #quantized`.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub enum PrecisionLevel {
    /// Mathematically exact (`int`, `rat`, proved-exact float ops, exact `Fixed`).
    #[default]
    Exact,
    /// Strictly rounded IEEE 754 floating-point result (`inexact(true)`).
    Ieee,
    /// Opt-in approximate result from `@approx(relErr:, absErr:)` with error bounds.
    Approx(ApproxBounds),
    /// Quantized arithmetic or dequantization result (`Quant(...)`).
    Quantized,
}

impl fmt::Display for PrecisionLevel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Exact => f.write_str("#exact"),
            Self::Ieee => f.write_str("#ieee"),
            Self::Approx(b) => write!(f, "#approx({b})"),
            Self::Quantized => f.write_str("#quantized"),
        }
    }
}

/// Kind of numeric event that raised or introduced a precision fact in the data-flow chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PrecisionOriginKind {
    /// Float arithmetic or math operation that rounds to IEEE 754.
    RoundingOp,
    /// Decimal float literal not exactly representable in binary float (e.g. `0.1f64`).
    InexactFloatLiteral,
    /// Narrowing float cast (e.g. `f64 -> f32`, `f16 <-> bf16`).
    NarrowingCast,
    /// Float parse from string without a statically proved exact binary value.
    FloatStringParse,
    /// Explicit `@approx(...)` approximation boundary.
    ApproxAnnot,
    /// Quantized arithmetic or `.quantize(...)` operation.
    QuantizedOp,
    /// Dequantization from a quantized carrier (`f32(q)` / `dequant(q)`).
    Dequantize,
    /// Parameter or binding declared with `with inexact(...)` or `with precision(...)`.
    ParamAnnotation,
    /// Expression explicitly tagged via `with inexact(...)` or `with precision(...)`.
    ExprAnnotation,
    /// Callee return value carrying non-exact precision.
    CallReturn,
}

impl PrecisionOriginKind {
    /// Human-readable label used in diagnostic derivation steps.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::RoundingOp => "IEEE rounding operation",
            Self::InexactFloatLiteral => "inexact decimal float literal",
            Self::NarrowingCast => "narrowing float cast",
            Self::FloatStringParse => "float string parse",
            Self::ApproxAnnot => "`@approx` approximation",
            Self::QuantizedOp => "quantized operation",
            Self::Dequantize => "dequantization",
            Self::ParamAnnotation => "parameter precision annotation",
            Self::ExprAnnotation => "expression precision annotation",
            Self::CallReturn => "callee return precision",
        }
    }
}

/// Compact `Copy` handle into [`OriginArena`] enabling `O(1)` precision-origin joins.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct OriginId(pub u32);

/// Single node in the `O(1)`-join provenance DAG recorded during precision flow analysis.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OriginNode {
    /// Concrete source site that raised precision.
    Site {
        /// Category of precision-raising step.
        kind: PrecisionOriginKind,
        /// Source span of the step.
        span: Span,
        /// Resulting precision level at this step.
        level: PrecisionLevel,
        /// Concise description of the step (e.g., operator or callee name).
        detail: String,
        /// Optional upstream parent origin.
        parent: Option<OriginId>,
    },
    /// Binary join of two provenance chains (`O(1)` allocation).
    Join {
        /// Left provenance branch.
        left: OriginId,
        /// Right provenance branch.
        right: OriginId,
    },
}

/// Flat owning arena of [`OriginNode`]s preventing quadratic origin copying across DAG diamonds.
#[derive(Clone, Debug, Default)]
pub struct OriginArena {
    nodes: Vec<OriginNode>,
}

impl OriginArena {
    /// Creates an empty origin arena.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Allocates a leaf or chained origin site in `O(1)`.
    pub fn push_site(
        &mut self,
        kind: PrecisionOriginKind,
        span: Span,
        level: PrecisionLevel,
        detail: impl Into<String>,
        parent: Option<OriginId>,
    ) -> OriginId {
        let id = OriginId(u32::try_from(self.nodes.len()).unwrap_or(u32::MAX));
        self.nodes.push(OriginNode::Site {
            kind,
            span,
            level,
            detail: detail.into(),
            parent,
        });
        id
    }

    /// Joins two optional origins in `O(1)` without copying ancestor chains.
    pub fn join(&mut self, a: Option<OriginId>, b: Option<OriginId>) -> Option<OriginId> {
        match (a, b) {
            (None, x) | (x, None) => x,
            (Some(x), Some(y)) if x == y => Some(x),
            (Some(left), Some(right)) => {
                let id = OriginId(u32::try_from(self.nodes.len()).unwrap_or(u32::MAX));
                self.nodes.push(OriginNode::Join { left, right });
                Some(id)
            }
        }
    }

    /// Looks up a recorded [`OriginNode`] by handle in `O(1)`.
    #[must_use]
    pub fn get(&self, id: OriginId) -> Option<&OriginNode> {
        self.nodes.get(id.0 as usize)
    }

    /// Total number of recorded origin DAG nodes.
    #[must_use]
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Returns `true` when zero origin nodes have been recorded.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }
}

/// Oracle identifying AST expressions lying inside statically dead branches
/// (`design/05-02 §2.5`, `design/04-04 §2.5`).
pub trait DeadBranchOracle {
    /// Returns `true` iff `expr` is statically unreachable and its facts must be excluded.
    fn is_dead(&self, expr: ExprId) -> bool;
}

impl DeadBranchOracle for DeadBranchTable {
    fn is_dead(&self, expr: ExprId) -> bool {
        self.is_branch_dead(expr)
    }
}

impl DeadBranchOracle for TypedUnit {
    fn is_dead(&self, expr: ExprId) -> bool {
        self.is_branch_dead(expr)
    }
}

impl DeadBranchOracle for FastHashSet<ExprId> {
    fn is_dead(&self, expr: ExprId) -> bool {
        self.contains(&expr)
    }
}

impl DeadBranchOracle for () {
    fn is_dead(&self, _expr: ExprId) -> bool {
        false
    }
}

/// Quiescent per-function precision summary propagated across live call-graph SCCs.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PrecisionSummary {
    /// Baseline precision level returned by this function independently of caller arguments.
    pub return_level: PrecisionLevel,
    /// Optional origin handle for `return_level`.
    pub return_origin: Option<OriginId>,
    /// True when this callable returns a floating-point carrier.
    pub returns_float: bool,
    /// Formal parameter names in slot order (for methods, slot 0 is `None` for receiver `this`).
    pub param_names: Vec<Option<SymId>>,
    /// Per-parameter flag indicating whether parameter `i`'s precision flows to the return value.
    pub propagates_param: Vec<bool>,
    /// Per-parameter declared upper-bound precision constraint (`with inexact(false)` / `with precision(...)`).
    pub param_constraints: Vec<Option<PrecisionLevel>>,
    /// Declared return-type upper-bound precision constraint, if any.
    pub return_constraint: Option<PrecisionLevel>,
}

/// Unit-wide precision-contamination analysis table with `O(1)` expression and definition queries.
#[derive(Clone, Debug, Default)]
pub struct PrecisionTable {
    /// Inferred [`PrecisionLevel`] for every live expression (`ExprId.0 -> PrecisionLevel`).
    pub expr_precision: DenseMap<u32, PrecisionLevel>,
    /// Inferred [`PrecisionLevel`] for every definition (`DefId -> PrecisionLevel`).
    pub def_precision: DenseMap<DefId, PrecisionLevel>,
    /// Quiescent inter-procedural summaries for functions and methods.
    pub def_summaries: DenseMap<DefId, PrecisionSummary>,
    /// Provenance DAG arena backing all origin chains.
    pub origins: OriginArena,
    /// Structured errors (`E_PRECISION_*`) and unconditional warnings (`W_INEXACT_*`).
    pub diagnostics: Vec<DiagDoc>,
    /// Number of error-severity diagnostics.
    pub error_count: usize,
    /// Number of warning-severity diagnostics.
    pub warning_count: usize,
}

impl PrecisionTable {
    /// Returns the inferred [`PrecisionLevel`] for `expr` in `O(1)` (`#exact` if absent).
    #[must_use]
    pub fn expr_level(&self, expr: ExprId) -> &PrecisionLevel {
        static EXACT: PrecisionLevel = PrecisionLevel::Exact;
        self.expr_precision.get(expr.0).unwrap_or(&EXACT)
    }

    /// Returns the inferred [`PrecisionLevel`] for `def` in `O(1)` (`#exact` if absent).
    #[must_use]
    pub fn def_level(&self, def: DefId) -> &PrecisionLevel {
        static EXACT: PrecisionLevel = PrecisionLevel::Exact;
        self.def_precision.get(def).unwrap_or(&EXACT)
    }

    /// Returns the inferred [`PrecisionLevel`] for `def` if `def` was analyzed, or `None`.
    #[must_use]
    pub fn def_level_opt(&self, def: DefId) -> Option<&PrecisionLevel> {
        self.def_precision.get(def)
    }

    /// Returns the quiescent [`PrecisionSummary`] for `def` in `O(1)`, if present.
    #[must_use]
    pub fn def_summary(&self, def: DefId) -> Option<&PrecisionSummary> {
        self.def_summaries.get(def)
    }

    /// Returns `true` iff any compile-blocking precision error was recorded.
    #[must_use]
    pub const fn has_errors(&self) -> bool {
        self.error_count > 0
    }
}
