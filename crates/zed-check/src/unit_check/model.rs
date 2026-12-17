//! Core quantity-type model, `assumedUnits(u)` position & 1-bit flag propagation
//! (`§4.6`), function subtyping, and diagnostic/repair construction helpers.

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_domains::units::{GradedUnit, Unit, UnitError};
use zed_domains::units_affine::{ConstNumericVal, NumericKind};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;

use super::{E_UNIT_INVALID_TEXT, E_UNIT_MISMATCH, UnitCheckEnv};

/// Provenance of a value's unit fact (`§2.3.3`, `§4.1`, `§4.6`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum UnitOrigin {
    /// Unannotated literal or unitless expression carrying no unit fact.
    Unitless,
    /// Unit explicitly written via `with units(u)`, `with assumedUnits(u)`, or `.to(t)`.
    Written,
    /// Unit derived by operator transfer rules from operands (including derived `1` from `d / d`).
    Derived,
}

/// Static numeric-and-unit type tracked by the bidirectional unit checker.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuantityType {
    /// Underlying scalar numeric carrier (`int`, `rat`, `f64`, `f32`).
    pub numeric: NumericKind,
    /// `None` when unannotated/unitless; `Some(GradedUnit)` when carrying a unit fact.
    pub unit: Option<GradedUnit>,
    /// Written vs derived vs unitless provenance.
    pub origin: UnitOrigin,
    /// Preserved written unit expression for diagnostics (`§4.13`).
    pub written: Option<String>,
    /// Optional compile-time constant value (enables zero-cost lossless rescaling & folding).
    pub const_val: Option<ConstNumericVal>,
    /// Optional static integer domain bounds `(min, max)` for `§4.11` lossless `f64(x)` menu.
    pub int_bounds: Option<(Int, Int)>,
}

impl QuantityType {
    /// Creates an unannotated unitless quantity of numeric kind `numeric`.
    #[must_use]
    pub const fn unitless(numeric: NumericKind) -> Self {
        Self {
            numeric,
            unit: None,
            origin: UnitOrigin::Unitless,
            written: None,
            const_val: None,
            int_bounds: None,
        }
    }

    /// Creates a unitless compile-time constant quantity.
    #[must_use]
    pub fn unitless_const(val: ConstNumericVal) -> Self {
        Self {
            numeric: val.kind(),
            unit: None,
            origin: UnitOrigin::Unitless,
            written: None,
            const_val: Some(val),
            int_bounds: None,
        }
    }

    /// Creates a quantity carrying strict `units(unit)` (`assumed = false`).
    #[must_use]
    pub fn strict(numeric: NumericKind, unit: Unit, origin: UnitOrigin) -> Self {
        Self {
            numeric,
            unit: Some(GradedUnit::strict(unit)),
            origin,
            written: None,
            const_val: None,
            int_bounds: None,
        }
    }

    /// Creates a quantity carrying `assumedUnits(unit)` (`assumed = true`).
    #[must_use]
    pub fn assumed(numeric: NumericKind, unit: Unit, origin: UnitOrigin) -> Self {
        Self {
            numeric,
            unit: Some(GradedUnit::assumed(unit)),
            origin,
            written: None,
            const_val: None,
            int_bounds: None,
        }
    }

    /// Attaches an optional compile-time constant value (builder).
    #[must_use]
    pub fn with_const(mut self, val: ConstNumericVal) -> Self {
        self.const_val = Some(val);
        self
    }

    /// Attaches a preserved written unit text string (builder).
    #[must_use]
    pub fn with_written(mut self, text: impl Into<String>) -> Self {
        self.written = Some(text.into());
        self
    }

    /// Attaches static integer domain bounds `[min..=max]` (builder).
    #[must_use]
    pub fn with_int_bounds(mut self, lo: Int, hi: Int) -> Self {
        self.int_bounds = Some((lo, hi));
        self
    }

    /// Returns `true` iff this quantity carries no unit fact (`unit.is_none()`).
    #[must_use]
    pub const fn is_unitless(&self) -> bool {
        self.unit.is_none()
    }

    /// Returns `true` iff this quantity carries `assumedUnits(u)` (`assumed == true`).
    #[must_use]
    pub const fn is_assumed(&self) -> bool {
        match &self.unit {
            Some(g) => g.assumed,
            None => false,
        }
    }

    /// Returns the effective [`Unit`] (`Unit::one()` for unannotated unitless values).
    #[must_use]
    pub fn effective_unit(&self) -> Unit {
        match &self.unit {
            Some(g) => g.unit.clone(),
            None => Unit::one(),
        }
    }

    /// Drops the `assumed` bit while keeping the unit, origin, and constant value.
    #[must_use]
    pub fn drop_assumed(mut self) -> Self {
        if let Some(ref mut g) = self.unit {
            g.assumed = false;
        }
        self
    }
}

/// Syntactic position where `assumedUnits(u)` may be written (`§4.6`).
///
/// Normatively legal in **exact 3 positions** and rejected everywhere else.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum AssumedUnitPosition {
    /// Legal #1: function/method parameter or struct field (`b: int with assumedUnits("B")`).
    ParamOrStructField,
    /// Legal #2: parenthesized morphism key type (`(int[0..<len] with assumedUnits("B")) -> u8`).
    ParenthesizedMorphismKey,
    /// Legal #3: function/method/view result type (`f(...) -> int with assumedUnits("B")`).
    ResultType,
    /// Illegal: local variable binding (`x: int with assumedUnits("B") = 3;`).
    LocalBinding,
    /// Illegal: value expression (`3 with assumedUnits("B")`).
    ValueExpr,
    /// Illegal: standalone type alias (`type BytesCount = int with assumedUnits("B");`).
    TypeAlias,
    /// Illegal: unparenthesized morphism key (`int with assumedUnits("B") -> u8`).
    UnparenthesizedMorphismKey,
    /// Illegal: tuple, array, or generic type argument position.
    CompoundTypeArg,
}

impl AssumedUnitPosition {
    /// Returns `true` iff `assumedUnits(u)` is normatively legal at this position (`O(1)`).
    #[must_use]
    pub const fn is_legal(self) -> bool {
        matches!(
            self,
            Self::ParamOrStructField | Self::ParenthesizedMorphismKey | Self::ResultType
        )
    }

    /// Human-readable label for diagnostics.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::ParamOrStructField => "parameter or struct field",
            Self::ParenthesizedMorphismKey => "parenthesized morphism key type",
            Self::ResultType => "result type",
            Self::LocalBinding => "local binding",
            Self::ValueExpr => "value expression",
            Self::TypeAlias => "type alias",
            Self::UnparenthesizedMorphismKey => "unparenthesized morphism key type",
            Self::CompoundTypeArg => "compound type argument",
        }
    }
}

/// Operation classification for `O(1)` 1-bit `assumedUnits` propagation (`§4.6`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AssumedFlagOp {
    /// `+`, `-`, `min`, `max`, `clamp`.
    AddSubMinMaxClamp,
    /// Unary `-` or `abs`.
    NegOrAbs,
    /// Range key / bound (`0..<s::u8::len`).
    RangeKey,
    /// Name binding (`x = s::u8::len`).
    NameBinding,
    /// `*` (preserves `assumed` iff the other operand is unitless).
    Mul,
    /// `div` or `/` (preserves `assumed` iff lhs is assumed and rhs is unitless).
    Div,
    /// Any other operation (always drops `assumed` while keeping the unit).
    Other,
}

/// Computes the 1-bit `assumed` flag output in strictly `O(1)` time and `0` heap
/// allocations (`§4.6`).
///
/// Each operand is passed as `Option<bool>`:
/// - `None` => unannotated unitless value (`unit.is_none()`),
/// - `Some(true)` => `assumedUnits(u)`,
/// - `Some(false)` => strict `units(u)`.
#[must_use]
pub const fn propagate_assumed_flag(
    op: AssumedFlagOp,
    lhs: Option<bool>,
    rhs: Option<bool>,
) -> bool {
    match op {
        AssumedFlagOp::AddSubMinMaxClamp | AssumedFlagOp::RangeKey => {
            matches!(lhs, Some(true)) || matches!(rhs, Some(true))
        }
        AssumedFlagOp::NegOrAbs | AssumedFlagOp::NameBinding => matches!(lhs, Some(true)),
        AssumedFlagOp::Mul => matches!((lhs, rhs), (Some(true), None) | (None, Some(true))),
        AssumedFlagOp::Div => matches!((lhs, rhs), (Some(true), None)),
        AssumedFlagOp::Other => false,
    }
}

/// Call/binding site requesting implicit lossless argument rescaling (`§4.7`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RescaleSite {
    /// Function/method call argument.
    Parameter,
    /// Struct field initializer.
    StructField,
    /// Morphism indexing key.
    MorphismKey,
    /// Annotation argument (`@stack(bytes: 1 with units("Gbit"))`).
    AnnotationArg,
}

impl RescaleSite {
    /// Diagnostic site description.
    #[must_use]
    pub const fn label(self) -> &'static str {
        match self {
            Self::Parameter => "parameter",
            Self::StructField => "struct field",
            Self::MorphismKey => "morphism key",
            Self::AnnotationArg => "annotation argument",
        }
    }
}

/// Concrete unit-annotated function parameter descriptor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitFnParam {
    /// Parameter name.
    pub name: SymId,
    /// Scalar numeric type.
    pub numeric: NumericKind,
    /// Optional declared unit (`units(u)` or `assumedUnits(u)`).
    pub unit: Option<GradedUnit>,
}

/// Concrete unit-annotated function signature for bidirectional checking & subtyping.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitFnSig {
    /// Function name.
    pub name: SymId,
    /// Ordered parameters.
    pub params: Vec<UnitFnParam>,
    /// Return numeric kind.
    pub ret_numeric: NumericKind,
    /// Optional declared return unit (`units(u)` or `assumedUnits(u)`).
    pub ret_unit: Option<GradedUnit>,
}

/// `O(1)` zero-allocation parameter function-subtyping check (`§4.6`):
/// - Expected parameter `assumedUnits(u)` accepts a function whose parameter is
///   `units(u)` or `assumedUnits(u)`.
/// - Expected parameter `units(u)` accepts ONLY `units(u)` (rejects `assumedUnits(u)`).
#[must_use]
pub fn fn_param_subtype_ok(expected: Option<&GradedUnit>, actual: Option<&GradedUnit>) -> bool {
    match (expected, actual) {
        (None, None) => true,
        (Some(exp), Some(act)) => exp.unit == act.unit && (exp.assumed || !act.assumed),
        _ => false,
    }
}

/// `O(1)` zero-allocation return-type function-subtyping check (`§4.6`):
/// - Expected return `assumedUnits(u)` requires actual return `assumedUnits(u)`.
/// - Expected return `units(u)` accepts `units(u)` or `assumedUnits(u)`.
#[must_use]
pub fn fn_return_subtype_ok(expected: Option<&GradedUnit>, actual: Option<&GradedUnit>) -> bool {
    match (expected, actual) {
        (None, None) => true,
        (Some(exp), Some(act)) => exp.unit == act.unit && (!exp.assumed || act.assumed),
        _ => false,
    }
}

/// Checks full function subtyping `actual <: expected` across arity, numeric
/// carriers, parameters, and return types (`§4.6`).
pub fn check_fn_sig_subtype(
    env: &UnitCheckEnv,
    actual: &UnitFnSig,
    expected: &UnitFnSig,
    interner: &Interner,
    span: Span,
) -> Result<(), Box<DiagDoc>> {
    if actual.params.len() != expected.params.len() {
        return Err(Box::new(DiagDoc::error(
            E_UNIT_MISMATCH,
            span,
            format!(
                "function arity mismatch: expected {} parameter(s), found {}",
                expected.params.len(),
                actual.params.len()
            ),
        )));
    }
    for (idx, (exp_p, act_p)) in expected.params.iter().zip(&actual.params).enumerate() {
        if exp_p.numeric != act_p.numeric
            || !fn_param_subtype_ok(exp_p.unit.as_ref(), act_p.unit.as_ref())
        {
            let exp_desc = describe_opt_graded(env, exp_p.unit.as_ref(), interner);
            let act_desc = describe_opt_graded(env, act_p.unit.as_ref(), interner);
            let mut doc = DiagDoc::error(
                E_UNIT_MISMATCH,
                span,
                format!(
                    "function parameter #{} unit subtyping mismatch: expected `{exp_desc}`, found \
                        `{act_desc}`",
                    idx + 1
                ),
            )
            .with_note(
                "an `assumedUnits(u)` parameter accepts `units(u)` or `assumedUnits(u)`, whereas a \
                    strict `units(u)` parameter accepts only `units(u)`",
            );
            if let Some(eu) = &exp_p.unit
                && !eu.assumed
            {
                let u_str = env.format_unit_base(&eu.unit, interner);
                doc = doc.with_repair(
                    RepairOption::single(
                        span,
                        format!("with units(\"{u_str}\")"),
                        format!("tighten parameter to strict `units(\"{u_str}\")`"),
                    )
                    .with_safety(RepairSafety::ApiChanging),
                );
            }
            return Err(Box::new(doc));
        }
    }
    if actual.ret_numeric != expected.ret_numeric
        || !fn_return_subtype_ok(expected.ret_unit.as_ref(), actual.ret_unit.as_ref())
    {
        let exp_desc = describe_opt_graded(env, expected.ret_unit.as_ref(), interner);
        let act_desc = describe_opt_graded(env, actual.ret_unit.as_ref(), interner);
        return Err(Box::new(DiagDoc::error(
            E_UNIT_MISMATCH,
            span,
            format!(
                "function return unit subtyping mismatch: expected `{exp_desc}`, found `{act_desc}`"
            ),
        )));
    }
    Ok(())
}

pub(crate) fn describe_opt_graded(
    env: &UnitCheckEnv,
    graded: Option<&GradedUnit>,
    interner: &Interner,
) -> String {
    match graded {
        None => "unitless".to_owned(),
        Some(g) => {
            let rendered = env.format_unit_diag(&g.unit, interner);
            if g.assumed {
                format!("assumedUnits(\"{rendered}\")")
            } else {
                format!("units(\"{rendered}\")")
            }
        }
    }
}

pub(crate) fn unit_error_to_diag(err: UnitError, span: Span) -> DiagDoc {
    let headline = err.to_string();
    let repairs = match &err {
        UnitError::ParseError { repairs, .. } | UnitError::UndeclaredUnit { repairs, .. } => {
            repairs.clone()
        }
        _ => Vec::new(),
    };
    let mut doc = DiagDoc::error(E_UNIT_INVALID_TEXT, span, headline);
    for sug in repairs {
        doc = doc.with_repair(
            RepairOption::single(
                span,
                format!("\"{sug}\""),
                format!("replace unit text with `{sug}`"),
            )
            .with_safety(RepairSafety::BehaviorPreserving),
        );
    }
    doc
}

pub(crate) fn attach_text_repairs(
    mut doc: DiagDoc,
    span: Span,
    repairs: &[String],
    safety: RepairSafety,
) -> DiagDoc {
    for r in repairs {
        doc = doc.with_repair(
            RepairOption::single(span, r.clone(), format!("use `{r}`")).with_safety(safety),
        );
    }
    doc
}
