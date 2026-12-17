//! Flat arena IR, checking modes, contexts, and side-table types for the
//! bidirectional physical-unit expression and declaration checker (`§4.1`, `§4.6`–`§4.13`).

#![forbid(unsafe_code)]

use zed_diag::{DiagDoc, RepairOption, RepairSafety};
use zed_domains::units::GradedUnit;
use zed_domains::units_affine::{CmpKind, ConstNumericVal, NumericKind};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::Rat;
use zed_span::Span;

use super::convert::{CheckedComparison, CheckedConversion, CheckedRescale, check_arg_rescale};
use super::model::{QuantityType, RescaleSite, UnitFnSig, UnitOrigin, describe_opt_graded};
use super::ops::{BinaryUnitOp, TernaryUnitOp, UnaryUnitOp};
use super::poly::{InstantiatedCall, PolyUnitScheme};
use super::{E_UNIT_MISMATCH, UnitCheckEnv};

/// Dense handle into a [`UnitArena`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct UnitExprId(pub u32);

/// Bidirectional checking mode for [`super::check_unit_expr`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnitCheckMode {
    /// Synthesize the quantity type bottom-up.
    Synth,
    /// Check against an expected unit & numeric carrier.
    ///
    /// When `rescale_site` is `Some(site)`, exact lossless `§4.7` rescaling is
    /// permitted; when `None` (return values, local bindings, `if` branches),
    /// strict unit equality is enforced (`§4.7`).
    Check {
        /// Expected scalar numeric kind.
        expected_numeric: NumericKind,
        /// Optional expected graded unit.
        expected_unit: Option<GradedUnit>,
        /// `Some` at the 4 rescaling sites (`Parameter`, `StructField`, `MorphismKey`, `AnnotationArg`).
        rescale_site: Option<RescaleSite>,
    },
}

/// Expression node in the flat unit-checking arena ([`UnitArena`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum UnitExpr {
    /// Scalar literal (unitless or pre-seeded quantity).
    Lit(QuantityType),
    /// Variable lookup in lexical scope (preserves 1-bit `assumed` flag per `§4.6`).
    Var(SymId),
    /// `inner with units(unit_text)`.
    WithUnits {
        /// Inner expression.
        inner: UnitExprId,
        /// Compile-time `UnitText`.
        unit_text: String,
    },
    /// `inner without units(unit_text)`.
    WithoutUnits {
        /// Inner expression.
        inner: UnitExprId,
        /// Compile-time `UnitText` to strip.
        unit_text: String,
    },
    /// Explicit conversion `inner.to(target_text)`.
    To {
        /// Inner expression.
        inner: UnitExprId,
        /// Compile-time target `UnitText`.
        target_text: String,
    },
    /// Unary physical-unit operator (`-`, `abs`, `round`, `T(x)`, `sqrt`, `sin`, `log`, `exp`, ...).
    Unary {
        /// Unary operator kind.
        op: UnaryUnitOp,
        /// Operand expression.
        operand: UnitExprId,
    },
    /// Binary arithmetic/domain operator (`+`, `-`, `*`, `/`, `div`, `^`, `min`, `max`, ...).
    Binary {
        /// Binary operator kind.
        op: BinaryUnitOp,
        /// Left operand.
        lhs: UnitExprId,
        /// Right operand.
        rhs: UnitExprId,
    },
    /// Exact cross-unit comparison (`==`, `!=`, `<`, `<=`, `>`, `>=` -> unitless `bool`).
    Cmp {
        /// Comparison operator.
        op: CmpKind,
        /// Left operand.
        lhs: UnitExprId,
        /// Right operand.
        rhs: UnitExprId,
    },
    /// Ternary operator (`fma(a, b, c)` or `clamp(x, lo, hi)`).
    Ternary {
        /// Ternary operator kind.
        op: TernaryUnitOp,
        /// First operand.
        a: UnitExprId,
        /// Second operand.
        b: UnitExprId,
        /// Third operand.
        c: UnitExprId,
    },
    /// Range expression `low..<high` / `low..=high` (`§4.6`).
    Range {
        /// Lower bound expression.
        low: UnitExprId,
        /// Upper bound expression.
        high: UnitExprId,
    },
    /// Length domain refinement `len_expr` against `bound_expr` (`§4.6`).
    LenRefinement {
        /// Length quantity (e.g. `s::len` or `s::u8::len`).
        len_expr: UnitExprId,
        /// Refinement bound expression.
        bound_expr: UnitExprId,
    },
    /// Call to a concrete [`UnitFnSig`] (applies `§4.7` lossless arg rescaling).
    CallConcrete {
        /// Callee symbol name.
        callee: SymId,
        /// Argument expressions.
        args: Vec<UnitExprId>,
    },
    /// Call to a polymorphic [`PolyUnitScheme`] (Gaussian instantiation, no var rescaling).
    CallPoly {
        /// Callee symbol name.
        callee: SymId,
        /// Argument expressions.
        args: Vec<UnitExprId>,
    },
    /// Struct construction `S(field: expr, ...)` (applies `§4.7` lossless field rescaling).
    StructInit {
        /// Struct name.
        struct_name: SymId,
        /// Field initializers in declaration order.
        fields: Vec<(SymId, UnitExprId)>,
    },
    /// Morphism indexing `m[key]` (applies `§4.6`/`§4.7` key adoption & lossless rescaling).
    MorphismIndex {
        /// Key numeric type.
        key_numeric: NumericKind,
        /// Declared key unit (often `assumedUnits("B")` / `assumedUnits("codepoint")`).
        key_unit: GradedUnit,
        /// Key expression.
        key_expr: UnitExprId,
    },
    /// Annotation argument `@stack(bytes: expr)` (applies `§4.7` lossless rescaling).
    AnnotArg {
        /// Expected annotation numeric kind.
        expected_numeric: NumericKind,
        /// Expected annotation unit.
        expected_unit: GradedUnit,
        /// Argument expression.
        arg_expr: UnitExprId,
    },
    /// Local binding `let name [: T] = init; body` (`§4.6` rejects `assumedUnits`, `§4.7` stays strict).
    Let {
        /// Bound variable name.
        name: SymId,
        /// Optional strict `units(...)` annotation on binding.
        declared_units: Option<String>,
        /// Optional (illegal) `assumedUnits(...)` annotation on binding.
        declared_assumed: Option<String>,
        /// Initializer expression.
        init: UnitExprId,
        /// Body expression evaluated in extended scope.
        body: UnitExprId,
    },
    /// Conditional `if cond { then_br } else { else_br }` (branches must match strictly).
    If {
        /// Condition expression (comparison or unitless).
        cond: UnitExprId,
        /// Taken branch.
        then_br: UnitExprId,
        /// Alternate branch.
        else_br: UnitExprId,
    },
    /// Compile-time unit metadata read `inner::units` (`§3`).
    ReadUnits(UnitExprId),
    /// String interpolation `"${inner}"` (`§4.13`).
    Interpolate(UnitExprId),
    /// An expression the unit IR does not model. Each part is checked in the
    /// current scope and its quantity discarded; the node evaluates to `result`.
    Opaque {
        /// Quantity the node evaluates to.
        result: QuantityType,
        /// Sub-expressions checked in order.
        parts: Vec<UnitExprId>,
    },
}

/// Flat arena storing [`UnitExpr`] nodes and their source spans.
#[derive(Clone, Debug, Default)]
pub struct UnitArena {
    nodes: Vec<(UnitExpr, Span)>,
}

impl UnitArena {
    /// Creates an empty expression arena.
    #[must_use]
    pub const fn new() -> Self {
        Self { nodes: Vec::new() }
    }

    /// Allocates one expression node and returns its handle.
    pub fn alloc(&mut self, expr: UnitExpr, span: Span) -> UnitExprId {
        let id = UnitExprId(self.nodes.len() as u32);
        self.nodes.push((expr, span));
        id
    }

    /// Returns the expression node for `id`.
    #[must_use]
    pub fn get(&self, id: UnitExprId) -> Option<&UnitExpr> {
        self.nodes.get(id.0 as usize).map(|(e, _)| e)
    }

    /// Returns the source span for `id`.
    #[must_use]
    pub fn span(&self, id: UnitExprId) -> Span {
        self.nodes
            .get(id.0 as usize)
            .map_or_else(Span::synthetic, |(_, s)| *s)
    }
}

/// Field descriptor inside a unit-checked struct definition.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitStructField {
    /// Field name.
    pub name: SymId,
    /// Scalar numeric type.
    pub numeric: NumericKind,
    /// Optional declared unit (`units(u)` or `assumedUnits(u)`).
    pub unit: Option<GradedUnit>,
}

/// Unit-checked struct signature registered in [`UnitCheckContext`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitStructSig {
    /// Struct name.
    pub name: SymId,
    /// Declared fields.
    pub fields: Vec<UnitStructField>,
}

/// Lexical & declaration context for [`super::check_unit_expr`] and [`super::check_unit_fn_decl`].
#[derive(Clone, Debug, Default)]
pub struct UnitCheckContext {
    /// Local/parameter variable bindings in scope.
    pub vars: FastHashMap<SymId, QuantityType>,
    /// Concrete function signatures.
    pub fns: FastHashMap<SymId, UnitFnSig>,
    /// Polymorphic function schemes.
    pub poly_fns: FastHashMap<SymId, PolyUnitScheme>,
    /// Struct signatures.
    pub structs: FastHashMap<SymId, UnitStructSig>,
}

/// Side-table output of [`super::check_unit_expr`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedUnitExpr {
    /// Synthesized/checked quantity type of the root expression.
    pub ty: QuantityType,
    /// Compiled implicit rescale plans recorded at call/field/key/annotation sites.
    pub rescales: Vec<(UnitExprId, CheckedRescale)>,
    /// Compiled explicit `.to(t)` plans recorded.
    pub conversions: Vec<(UnitExprId, CheckedConversion)>,
    /// Compiled exact cross-unit comparison plans recorded.
    pub comparisons: Vec<(UnitExprId, CheckedComparison)>,
    /// Exact rational scale factors recorded for affine point binary operations (`§4.10`).
    pub point_scales: Vec<(UnitExprId, Rat)>,
    /// Polymorphic call instantiations recorded.
    pub poly_calls: Vec<(UnitExprId, InstantiatedCall)>,
    /// Compile-time `::units` metadata strings recorded.
    pub unit_reads: Vec<(UnitExprId, String)>,
    /// String interpolation `"${x}"` outputs recorded when constant.
    pub interpolations: Vec<(UnitExprId, String)>,
    /// Synthesized/checked quantity types per lowered [`UnitExprId`] node.
    pub node_quantities: FastHashMap<UnitExprId, QuantityType>,
    /// Checked local `Let` binding quantities keyed by IR binder [`SymId`].
    pub bound_vars: FastHashMap<SymId, QuantityType>,
}

/// Single parameter declaration inside a [`UnitFnDecl`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct UnitFnParamDecl<'a> {
    /// Parameter name.
    pub name: SymId,
    /// Scalar numeric type.
    pub numeric: NumericKind,
    /// Optional strict `units(...)` annotation.
    pub units_text: Option<&'a str>,
    /// Optional `assumedUnits(...)` annotation.
    pub assumed_units_text: Option<&'a str>,
    /// Parameter span.
    pub span: Span,
}

/// Function declaration checked end-to-end by [`super::check_unit_fn_decl`].
#[derive(Clone, Debug)]
pub struct UnitFnDecl<'a> {
    /// Function name.
    pub name: SymId,
    /// Ordered parameter declarations.
    pub params: Vec<UnitFnParamDecl<'a>>,
    /// Return numeric kind.
    pub ret_numeric: NumericKind,
    /// Optional strict return `units(...)`.
    pub ret_units: Option<&'a str>,
    /// Optional `assumedUnits(...)` on return type.
    pub ret_assumed: Option<&'a str>,
    /// Body root expression inside `arena`.
    pub body: UnitExprId,
    /// Declaration span.
    pub span: Span,
}

/// Verified function signature and checked body output from [`super::check_unit_fn_decl`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedUnitFn {
    /// Verified concrete function signature.
    pub sig: UnitFnSig,
    /// Checked body result and side tables.
    pub body: CheckedUnitExpr,
}

pub(super) fn apply_check_mode(
    env: &UnitCheckEnv,
    root: UnitExprId,
    synth: QuantityType,
    mode: &UnitCheckMode,
    rescales: &mut Vec<(UnitExprId, CheckedRescale)>,
    interner: &Interner,
    span: Span,
) -> Result<QuantityType, Box<DiagDoc>> {
    match mode {
        UnitCheckMode::Synth => Ok(synth),
        UnitCheckMode::Check {
            expected_numeric,
            expected_unit,
            rescale_site: Some(site),
        } => {
            let resc = check_arg_rescale(
                env,
                &synth,
                expected_unit.as_ref(),
                *expected_numeric,
                false,
                *site,
                interner,
                span,
            )?;
            let res = resc.result.clone();
            rescales.push((root, resc));
            Ok(res)
        }
        UnitCheckMode::Check {
            expected_numeric,
            expected_unit,
            rescale_site: None,
        } => check_strict_unit_match(
            env,
            &synth,
            expected_unit.as_ref(),
            *expected_numeric,
            interner,
            span,
        ),
    }
}

pub(super) fn check_strict_unit_match(
    env: &UnitCheckEnv,
    actual: &QuantityType,
    expected: Option<&GradedUnit>,
    expected_numeric: NumericKind,
    interner: &Interner,
    span: Span,
) -> Result<QuantityType, Box<DiagDoc>> {
    if actual.numeric != expected_numeric {
        return Err(Box::new(DiagDoc::error(
            E_UNIT_MISMATCH,
            span,
            format!(
                "numeric mismatch: expected `{}`, found `{}`",
                expected_numeric.name(),
                actual.numeric.name()
            ),
        )));
    }
    match (expected, &actual.unit) {
        (None, None) => Ok(actual.clone()),
        (None, Some(au)) if au.unit.is_dimensionless_unkinded() => Ok(actual.clone()),
        (Some(eu), None) if !eu.assumed && eu.unit.is_dimensionless_unkinded() => {
            Ok(QuantityType {
                numeric: expected_numeric,
                unit: Some(eu.clone()),
                origin: UnitOrigin::Derived,
                written: None,
                const_val: actual.const_val.clone(),
                int_bounds: actual.int_bounds.clone(),
            })
        }
        (Some(eu), Some(au)) if eu.unit == au.unit => {
            let mut out = actual.clone();
            if let Some(ref mut g) = out.unit {
                g.assumed = eu.assumed || au.assumed;
            }
            Ok(out)
        }
        (Some(eu), None) if eu.assumed && !eu.unit.is_point() && !eu.unit.is_log() => {
            Ok(QuantityType {
                numeric: expected_numeric,
                unit: Some(eu.clone()),
                origin: UnitOrigin::Derived,
                written: None,
                const_val: actual.const_val.clone(),
                int_bounds: actual.int_bounds.clone(),
            })
        }
        _ => {
            let exp_s = describe_opt_graded(env, expected, interner);
            let act_s = describe_opt_graded(env, actual.unit.as_ref(), interner);
            let mut doc = DiagDoc::error(
                E_UNIT_MISMATCH,
                span,
                format!(
                    "strict unit mismatch: expected `{exp_s}`, found `{act_s}` (return values, \
                        bindings, and branches never rescale implicitly)"
                ),
            );
            if let Some(eu) = expected {
                let dst_b = env.format_unit_base(&eu.unit, interner);
                doc = doc.with_repair(
                    RepairOption::single(
                        span,
                        format!(".to(\"{dst_b}\")"),
                        format!("convert explicitly via `.to(\"{dst_b}\")`"),
                    )
                    .with_safety(RepairSafety::BehaviorPreserving),
                );
            }
            Err(Box::new(doc))
        }
    }
}

pub(super) fn pop_qty(vals: &mut Vec<QuantityType>) -> QuantityType {
    match vals.pop() {
        Some(q) => q,
        None => QuantityType::unitless(NumericKind::Int),
    }
}

pub(super) fn pop_n(vals: &mut Vec<QuantityType>, n: usize) -> Vec<QuantityType> {
    let start = vals.len().saturating_sub(n);
    vals.drain(start..).collect()
}

pub(super) fn format_const_num(val: Option<&ConstNumericVal>) -> String {
    match val {
        Some(ConstNumericVal::Int(n)) => n.to_string(),
        Some(ConstNumericVal::Rat(r)) => r.to_string(),
        Some(ConstNumericVal::F64(f)) => format!("{}", f.get()),
        Some(ConstNumericVal::F32(f)) => format!("{}", f.get()),
        None => "0".to_owned(),
    }
}
