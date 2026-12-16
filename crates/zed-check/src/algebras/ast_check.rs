//! Strictly iterative `O(|AST|)` surface Zed AST checker for division algebras
//! (`complex(T)`, `quat(T)`, `oct(T)`), whole-algebra physical units,
//! non-commutative `/` and non-associative `>< (*)` guards, real-vs-complex
//! elementary functions, and exact integer domains (`design/04-05 §8.1`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::units::Unit;
use zed_domains::{Bound, Interval};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, CallArg, Decl, DeclId, Expr, ExprId, RangeKind, Type as AstType, TypeId as AstTypeId,
};

use crate::lit::eval_const_int;
use crate::unit_check::UnitCheckEnv;

use super::E_ALG_INVALID_OP;
use super::ast_check_expr::eval_decl_body_iter;
use super::ast_check_walk::bind_destructure_targets;
use super::laws::embed_same_carrier;
use super::model::{AlgebraType, DivisionAlgebraKind, ReductionDecision, ScalarCarrier};
use super::ops::{normalize_algebra_unit, unit_mismatch_diag};

/// Typed binding stored in the iterative surface AST algebra environment.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AstBindingType {
    /// Scalar or division-algebra value (`T`, `complex(T)`, `quat(T)`, `oct(T)`).
    Algebra {
        /// Resolved algebra type and optional whole-algebra physical unit.
        ty: AlgebraType,
        /// Optional static integer interval refinement (`int[0..]`, `int[1..]`, literal singleton).
        interval: Option<Interval>,
    },
    /// Homogeneous array of algebra elements (`[quat(f64)]`, `[oct(rat)]`, `[int]`).
    Array {
        /// Element algebra type.
        elem: AlgebraType,
        /// Optional static element count when built from an array literal `[a, b, c]`.
        len: Option<usize>,
    },
    /// Heterogeneous tuple of optional algebra bindings (`(f64, f64)`, `(ComplexF64, int)`).
    Tuple(Vec<Option<Self>>),
}

impl AstBindingType {
    /// Extracts the underlying [`AlgebraType`] when this is a scalar/algebra binding.
    #[must_use]
    pub const fn as_algebra(&self) -> Option<&AlgebraType> {
        match self {
            Self::Algebra { ty, .. } => Some(ty),
            Self::Array { .. } | Self::Tuple(_) => None,
        }
    }

    /// Extracts the static integer interval when present.
    #[must_use]
    pub const fn interval(&self) -> Option<&Interval> {
        match self {
            Self::Algebra { interval, .. } => interval.as_ref(),
            Self::Array { .. } | Self::Tuple(_) => None,
        }
    }
}

/// Complete verification summary produced by [`check_ast_algebras`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct AstAlgebraCheckReport {
    /// Total top-level declarations inspected.
    pub checked_decls: usize,
    /// Total expressions analyzed across all checked declarations.
    pub checked_exprs: usize,
    /// Final inferred [`AstBindingType`] per expression node when resolved.
    pub expr_types: FastHashMap<ExprId, AstBindingType>,
    /// Reduction ordering decisions recorded at each `><` / `foldl` / `foldr` site.
    pub reduction_decisions: FastHashMap<ExprId, ReductionDecision>,
    /// Diagnostics collected (empty iff every algebra rule holds).
    pub diagnostics: Vec<DiagDoc>,
}

/// Iteratively checks every top-level declaration in `ast` for division-algebra
/// carrier embedding, `/` restrictions, reduction ordering, whole-algebra units,
/// real-vs-complex elementary rules, and exact integer domains (`O(|AST|)`).
#[must_use]
pub fn check_ast_algebras(
    env: &mut UnitCheckEnv,
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &mut Interner,
) -> AstAlgebraCheckReport {
    let mut report = AstAlgebraCheckReport::default();
    let fn_rets = collect_top_fn_rets(env, ast, top_decls, interner);
    let mut top_bindings: FastHashMap<SymId, AstBindingType> = FastHashMap::default();
    for &raw_id in top_decls {
        let mut id = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
            id = *decl;
        }
        report.checked_decls += 1;
        let span = ast.decl_span(id).unwrap_or_else(Span::synthetic);
        match ast.decl(id) {
            Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
                let mut locals = top_bindings.clone();
                for p in params {
                    if let Some(tid) = p.ty
                        && let Some(bty) =
                            lower_ast_algebra_type(env, ast, tid, interner, &mut report)
                    {
                        locals.insert(p.name, bty);
                    }
                }
                eval_decl_body_iter(
                    env,
                    ast,
                    *body,
                    &mut locals,
                    &fn_rets,
                    interner,
                    &mut report,
                );
            }
            Some(Decl::Bind {
                targets, ty, value, ..
            }) => {
                let mut locals = top_bindings.clone();
                let val_ty = eval_decl_body_iter(
                    env,
                    ast,
                    *value,
                    &mut locals,
                    &fn_rets,
                    interner,
                    &mut report,
                );
                let ann_ty =
                    ty.and_then(|tid| lower_ast_algebra_type(env, ast, tid, interner, &mut report));
                bind_destructure_targets(
                    (env, interner),
                    targets,
                    (ann_ty, val_ty),
                    span,
                    &mut report,
                    |sym, chosen| {
                        top_bindings.insert(sym, chosen);
                    },
                );
            }
            Some(Decl::Expr(e)) => {
                let mut locals = top_bindings.clone();
                eval_decl_body_iter(env, ast, *e, &mut locals, &fn_rets, interner, &mut report);
            }
            _ => {}
        }
    }
    report
}

fn collect_top_fn_rets(
    env: &mut UnitCheckEnv,
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &mut Interner,
) -> FastHashMap<(SymId, usize), Option<AstBindingType>> {
    let mut fn_rets = FastHashMap::default();
    let mut scratch = AstAlgebraCheckReport::default();
    for &raw_id in top_decls {
        let mut id = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
            id = *decl;
        }
        if let Some(Decl::Function {
            name,
            params,
            ret_ty,
            ..
        }) = ast.decl(id)
        {
            let ret = ret_ty
                .and_then(|tid| lower_ast_algebra_type(env, ast, tid, interner, &mut scratch));
            let key = (*name, params.len());
            if let Some(prev) = fn_rets.get(&key) {
                if *prev != ret {
                    fn_rets.insert(key, None);
                }
            } else {
                fn_rets.insert(key, ret);
            }
        }
    }
    fn_rets
}

pub(super) fn check_binding_annotation(
    env: &UnitCheckEnv,
    interner: &Interner,
    ann: Option<&AstBindingType>,
    val: Option<&AstBindingType>,
    span: Span,
    report: &mut AstAlgebraCheckReport,
) {
    let mut stack = vec![(ann, val)];
    while let Some((cur_ann, cur_val)) = stack.pop() {
        match (cur_ann, cur_val) {
            (Some(AstBindingType::Tuple(a_elems)), Some(AstBindingType::Tuple(v_elems))) => {
                for (a, v) in a_elems.iter().zip(v_elems.iter()).rev() {
                    stack.push((a.as_ref(), v.as_ref()));
                }
            }
            (
                Some(AstBindingType::Algebra { ty: ann_ty, .. }),
                Some(AstBindingType::Algebra { ty: val_ty, .. }),
            ) => {
                if ann_ty.carrier != val_ty.carrier
                    && let Err(d) = embed_same_carrier(val_ty, ann_ty, span)
                {
                    report.diagnostics.push(*d);
                    continue;
                }
                if val_ty.kind > ann_ty.kind {
                    report.diagnostics.push(DiagDoc::error(
                        E_ALG_INVALID_OP,
                        span,
                        format!(
                            "cannot assign `{}` to narrower `{}` annotation",
                            val_ty.kind.display_name(),
                            ann_ty.kind.display_name(),
                        ),
                    ));
                    continue;
                }
                if ann_ty.unit != val_ty.unit {
                    let diag = unit_mismatch_diag(
                        "=",
                        val_ty.unit.as_ref(),
                        ann_ty.unit.as_ref(),
                        env,
                        interner,
                        span,
                    );
                    report.diagnostics.push(*diag);
                }
            }
            _ => {}
        }
    }
}

pub(super) fn lower_ast_algebra_type(
    env: &mut UnitCheckEnv,
    ast: &AstArena,
    tid: AstTypeId,
    interner: &mut Interner,
    report: &mut AstAlgebraCheckReport,
) -> Option<AstBindingType> {
    let (unit, unit_span) = extract_type_unit_facet(env, ast, tid, interner, report);
    match ast.ty(tid)? {
        AstType::Name(path) => {
            lower_named_algebra_type(path, unit, unit_span, env, interner, report)
        }
        AstType::Apply { path, args } => {
            let name = path.last().and_then(|s| interner.resolve(*s)).unwrap_or("");
            let kind = match name {
                "complex" | "Complex" => DivisionAlgebraKind::Complex,
                "quat" | "Quat" => DivisionAlgebraKind::Quat,
                "oct" | "Oct" => DivisionAlgebraKind::Oct,
                _ => return None,
            };
            let arg0 = args.first()?;
            let inner = lower_ast_algebra_type(env, ast, arg0.ty, interner, report)?;
            let inner_alg = inner.as_algebra()?;
            let eff_unit = validate_div_alg_unit(
                kind,
                unit.or_else(|| inner_alg.unit.clone()),
                unit_span,
                env,
                interner,
                report,
            );
            Some(AstBindingType::Algebra {
                ty: AlgebraType {
                    kind,
                    carrier: inner_alg.carrier,
                    unit: None,
                }
                .with_unit(eff_unit),
                interval: None,
            })
        }
        AstType::Range {
            base,
            low,
            kind,
            high,
        } => {
            let base_ty = lower_ast_algebra_type(env, ast, *base, interner, report)?;
            let base_alg = base_ty.as_algebra()?;
            let iv = extract_ast_interval(ast, interner, *low, *kind, *high);
            Some(AstBindingType::Algebra {
                ty: base_alg
                    .clone()
                    .with_unit(unit.or_else(|| base_alg.unit.clone())),
                interval: Some(iv),
            })
        }
        AstType::Array(elem_tid) => {
            let elem_ty = lower_ast_algebra_type(env, ast, *elem_tid, interner, report)?;
            let elem_alg = elem_ty.as_algebra()?;
            let eff_unit = validate_div_alg_unit(
                elem_alg.kind,
                unit.or_else(|| elem_alg.unit.clone()),
                unit_span,
                env,
                interner,
                report,
            );
            Some(AstBindingType::Array {
                elem: elem_alg.clone().with_unit(eff_unit),
                len: None,
            })
        }
        AstType::Tuple(elem_tids) => lower_ast_tuple_type(env, ast, elem_tids, interner, report),
        _ => None,
    }
}

fn lower_ast_tuple_type(
    env: &mut UnitCheckEnv,
    ast: &AstArena,
    elem_tids: &[AstTypeId],
    interner: &mut Interner,
    report: &mut AstAlgebraCheckReport,
) -> Option<AstBindingType> {
    let mut elems = Vec::with_capacity(elem_tids.len());
    let mut any_some = false;
    for &etid in elem_tids {
        let lowered = lower_ast_algebra_type(env, ast, etid, interner, report);
        if lowered.is_some() {
            any_some = true;
        }
        elems.push(lowered);
    }
    any_some.then_some(AstBindingType::Tuple(elems))
}

fn validate_div_alg_unit(
    kind: DivisionAlgebraKind,
    unit: Option<Unit>,
    span: Span,
    env: &UnitCheckEnv,
    interner: &Interner,
    report: &mut AstAlgebraCheckReport,
) -> Option<Unit> {
    if kind == DivisionAlgebraKind::Real {
        return unit;
    }
    match normalize_algebra_unit(unit.as_ref(), env, interner, span) {
        Ok(u) => u,
        Err(d) => {
            report.diagnostics.push(*d);
            None
        }
    }
}

fn lower_named_algebra_type(
    path: &[SymId],
    unit: Option<Unit>,
    unit_span: Span,
    env: &UnitCheckEnv,
    interner: &Interner,
    report: &mut AstAlgebraCheckReport,
) -> Option<AstBindingType> {
    let name = path.last().and_then(|s| interner.resolve(*s)).unwrap_or("");
    if let Some(carrier) = ScalarCarrier::from_name(name) {
        return Some(AstBindingType::Algebra {
            ty: AlgebraType::real(carrier).with_unit(unit),
            interval: (carrier == ScalarCarrier::Int).then_some(Interval::top()),
        });
    }
    let concrete = match name {
        "ComplexInt" => Some(AlgebraType::complex(ScalarCarrier::Int)),
        "ComplexF64" => Some(AlgebraType::complex(ScalarCarrier::F64)),
        "QuatInt" => Some(AlgebraType::quat(ScalarCarrier::Int)),
        "QuatF64" => Some(AlgebraType::quat(ScalarCarrier::F64)),
        "OctInt" => Some(AlgebraType::oct(ScalarCarrier::Int)),
        "OctF64" => Some(AlgebraType::oct(ScalarCarrier::F64)),
        _ => None,
    }?;
    let checked_unit = validate_div_alg_unit(concrete.kind, unit, unit_span, env, interner, report);
    Some(AstBindingType::Algebra {
        ty: concrete.with_unit(checked_unit),
        interval: None,
    })
}

pub(super) fn extract_type_unit_facet(
    env: &mut UnitCheckEnv,
    ast: &AstArena,
    tid: AstTypeId,
    interner: &mut Interner,
    report: &mut AstAlgebraCheckReport,
) -> (Option<Unit>, Span) {
    let fallback = Span::synthetic();
    let Some(facets) = ast.type_facets(tid) else {
        return (None, fallback);
    };
    for f in facets {
        let name = interner.resolve(f.facet).unwrap_or("");
        if name != "units" && name != "assumedUnits" {
            continue;
        }
        if let Some(txt) = extract_str_arg(ast, &f.args, interner) {
            match env.resolve_unit_text(&txt, interner, f.span) {
                Ok(u) => return (Some(u), f.span),
                Err(d) => report.diagnostics.push(*d),
            }
        }
    }
    (None, fallback)
}

pub(super) fn extract_str_arg(
    ast: &AstArena,
    args: &[CallArg],
    interner: &Interner,
) -> Option<String> {
    if args.len() != 1 {
        return None;
    }
    match args[0].value.and_then(|vid| ast.expr(vid)) {
        Some(Expr::String(sym)) => {
            let raw = interner.resolve(*sym).unwrap_or("");
            let inner = raw
                .strip_prefix('"')
                .and_then(|s| s.strip_suffix('"'))
                .unwrap_or(raw);
            Some(inner.replace("\\\"", "\"").replace("\\\\", "\\"))
        }
        _ => None,
    }
}

fn extract_ast_interval(
    ast: &AstArena,
    interner: &Interner,
    low: Option<ExprId>,
    kind: RangeKind,
    high: Option<ExprId>,
) -> Interval {
    let lo = low
        .and_then(|e| eval_const_int(ast, interner, e))
        .map_or(Bound::NegInf, Bound::Finite);
    let hi = high
        .and_then(|e| eval_const_int(ast, interner, e))
        .map_or(Bound::PosInf, |v| match kind {
            RangeKind::Below => Bound::Finite(v.sub(&Int::one())),
            RangeKind::Through | RangeKind::Open => Bound::Finite(v),
        });
    Interval::closed(lo, hi)
}

pub(super) fn literal_int_val(ast: &AstArena, interner: &Interner, eid: ExprId) -> Option<Int> {
    eval_const_int(ast, interner, eid)
}
