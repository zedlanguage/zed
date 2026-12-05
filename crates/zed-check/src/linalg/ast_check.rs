//! Strictly iterative `O(|AST|)` surface Zed AST checker for linear algebra:
//! dependent matrix/vector shapes `[T; d...]`, structured matrix wrappers
//! (`Diagonal`, `UpperTriangular`, `LowerTriangular`, `Symmetric`, `Hermitian`,
//! `Orthogonal`, `Unitary`, `Banded`, `Spd`), Hurwitz 3D/7D `cross`, `einsum`,
//! physical unit algebra, and structured dispatch plans (`R6-02a/linalg-ops`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::shapes::{ShapeAxis, ShapeUnifier, SizeExpr, TensorShape};
use zed_domains::units::Unit;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_syntax::ast::{
    AstArena, BindTarget, CallArg, Decl, DeclId, Expr, ExprId, Type as AstType, TypeId as AstTypeId,
};

use crate::tensor::lower::{SizeVarScope, lower_shape_dims};
use crate::tensor::ops::TensorCarrier;
use crate::tensor::units::TensorType;
use crate::unit_check::UnitCheckEnv;

use super::ast_eval::eval_linalg_body_iter;
use super::dispatch::LinalgDispatchPlan;
use super::structure::StructuredMatrixKind;

/// Resolved linear-algebra value type tracked in [`check_ast_linalg`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AstLinalgType {
    /// Underlying tensor shape, scalar carrier, and physical units.
    pub tensor: TensorType,
    /// Matrix algebraic structure (defaults to [`StructuredMatrixKind::Dense`]).
    pub structure: StructuredMatrixKind,
}

impl AstLinalgType {
    /// Wraps a dense [`TensorType`].
    #[must_use]
    pub const fn dense(tensor: TensorType) -> Self {
        Self {
            tensor,
            structure: StructuredMatrixKind::Dense,
        }
    }

    /// Wraps a [`TensorType`] with an explicit [`StructuredMatrixKind`].
    #[must_use]
    pub const fn structured(tensor: TensorType, structure: StructuredMatrixKind) -> Self {
        Self { tensor, structure }
    }
}

/// Complete verification summary produced by [`check_ast_linalg`].
#[derive(Clone, Debug, Default)]
pub struct AstLinalgCheckReport {
    /// Total top-level declarations inspected.
    pub checked_decls: usize,
    /// Total linear-algebra calls checked across all declarations.
    pub checked_calls: usize,
    /// Resolved [`AstLinalgType`] per expression node when applicable.
    pub expr_types: FastHashMap<ExprId, AstLinalgType>,
    /// Selected [`LinalgDispatchPlan`] recorded at every checked linalg call site.
    pub dispatch_plans: FastHashMap<ExprId, LinalgDispatchPlan>,
    /// Diagnostics collected (empty iff every linalg shape, unit, Hurwitz, and structure rule holds).
    pub diagnostics: Vec<DiagDoc>,
}

/// Iteratively audits every top-level declaration in `ast` for linear-algebra
/// contraction shapes, Hurwitz 3D/7D cross dimensions, physical unit algebra,
/// structured matrix dispatch plans, and `einsum` specifications (`O(|AST|)`).
#[must_use]
pub fn check_ast_linalg(
    env: &mut UnitCheckEnv,
    ast: &AstArena,
    top_decls: &[DeclId],
    interner: &mut Interner,
) -> AstLinalgCheckReport {
    let mut report = AstLinalgCheckReport::default();
    let mut top_bindings: FastHashMap<SymId, AstLinalgType> = FastHashMap::default();
    for &raw_id in top_decls {
        check_top_decl(env, ast, raw_id, &mut top_bindings, interner, &mut report);
    }
    report
}

fn check_top_decl(
    env: &mut UnitCheckEnv,
    ast: &AstArena,
    raw_id: DeclId,
    top_bindings: &mut FastHashMap<SymId, AstLinalgType>,
    interner: &mut Interner,
    report: &mut AstLinalgCheckReport,
) {
    let mut id = raw_id;
    while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
        id = *decl;
    }
    report.checked_decls += 1;
    let mut unifier = ShapeUnifier::new();
    let mut scope = SizeVarScope::new();
    match ast.decl(id) {
        Some(Decl::Function { params, body, .. } | Decl::Method { params, body, .. }) => {
            let mut locals = top_bindings.clone();
            seed_param_bindings(
                env,
                ast,
                params,
                &mut locals,
                interner,
                &mut unifier,
                &mut scope,
                report,
            );
            let _ = eval_linalg_body_iter(
                env,
                ast,
                *body,
                &mut locals,
                &mut unifier,
                &mut scope,
                interner,
                report,
            );
        }
        Some(Decl::Bind {
            targets, ty, value, ..
        }) => {
            let mut locals = top_bindings.clone();
            let val_ty = eval_linalg_body_iter(
                env,
                ast,
                *value,
                &mut locals,
                &mut unifier,
                &mut scope,
                interner,
                report,
            );
            let ann_ty = ty.and_then(|tid| {
                lower_ast_linalg_type(env, ast, tid, interner, &mut unifier, &mut scope, report)
            });
            if let Some(chosen) = ann_ty.or(val_ty) {
                for target in targets {
                    if let BindTarget::Name(sym) = *target {
                        top_bindings.insert(sym, chosen.clone());
                    }
                }
            }
        }
        Some(Decl::Expr(e)) => {
            let mut locals = top_bindings.clone();
            let _ = eval_linalg_body_iter(
                env,
                ast,
                *e,
                &mut locals,
                &mut unifier,
                &mut scope,
                interner,
                report,
            );
        }
        _ => {}
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "parameter binder borrows unit env, ast, params, locals, unifier, size scope, interner, and report"
)]
fn seed_param_bindings(
    env: &mut UnitCheckEnv,
    ast: &AstArena,
    params: &[zed_syntax::ast::Param],
    locals: &mut FastHashMap<SymId, AstLinalgType>,
    interner: &mut Interner,
    unifier: &mut ShapeUnifier,
    scope: &mut SizeVarScope,
    report: &mut AstLinalgCheckReport,
) {
    for p in params {
        if let Some(tid) = p.ty
            && let Some(lty) =
                lower_ast_linalg_type(env, ast, tid, interner, unifier, scope, report)
        {
            locals.insert(p.name, lty);
        }
    }
}

pub(super) fn lower_ast_linalg_type(
    env: &mut UnitCheckEnv,
    ast: &AstArena,
    tid: AstTypeId,
    interner: &mut Interner,
    unifier: &mut ShapeUnifier,
    scope: &mut SizeVarScope,
    report: &mut AstLinalgCheckReport,
) -> Option<AstLinalgType> {
    let outer_unit = extract_unit_facet(env, ast, tid, interner, report);
    if let Some(dims) = ast.array_type_dims(tid)
        && let Some(AstType::Array(elem_tid)) = ast.ty(tid)
    {
        let (carrier, inner_unit) = extract_scalar_carrier(env, ast, *elem_tid, interner, report)?;
        let shape = match lower_shape_dims(dims, ast, interner, unifier, scope) {
            Ok(s) => s,
            Err(diags) => {
                report.diagnostics.extend(diags);
                return None;
            }
        };
        let leaf_unit = outer_unit.or(inner_unit).unwrap_or_else(Unit::one);
        let rank = shape.rank();
        return Some(AstLinalgType::dense(TensorType {
            carrier,
            shape,
            leaf_unit,
            level_units: vec![None; rank],
        }));
    }

    let mut cur = tid;
    let mut unsized_rank = 0usize;
    let mut unit = outer_unit;
    while let Some(AstType::Array(inner)) = ast.ty(cur) {
        unsized_rank += 1;
        if unit.is_none() {
            unit = extract_unit_facet(env, ast, *inner, interner, report);
        }
        cur = *inner;
    }

    if unsized_rank > 0 {
        let (carrier, inner_unit) = extract_scalar_carrier(env, ast, cur, interner, report)?;
        let mut axes = Vec::with_capacity(unsized_rank);
        for _ in 0..unsized_rank {
            axes.push(ShapeAxis::unnamed(SizeExpr::var(unifier.fresh_var())));
        }
        return Some(AstLinalgType::dense(TensorType {
            carrier,
            shape: TensorShape { axes },
            leaf_unit: unit.or(inner_unit).unwrap_or_else(Unit::one),
            level_units: vec![None; unsized_rank],
        }));
    }

    if let Some(AstType::Name(path)) = ast.ty(cur) {
        return lower_structured_type_name(path, unit, interner, unifier);
    }
    None
}

fn lower_structured_type_name(
    path: &[SymId],
    unit: Option<Unit>,
    interner: &Interner,
    unifier: &mut ShapeUnifier,
) -> Option<AstLinalgType> {
    let name = path.last().and_then(|s| interner.resolve(*s)).unwrap_or("");
    let structure = StructuredMatrixKind::from_prelude_name(name)?;
    let r = unifier.fresh_var();
    let c = if structure.requires_square() {
        r
    } else {
        unifier.fresh_var()
    };
    let shape = TensorShape {
        axes: vec![
            ShapeAxis::unnamed(SizeExpr::var(r)),
            ShapeAxis::unnamed(SizeExpr::var(c)),
        ],
    };
    Some(AstLinalgType::structured(
        TensorType {
            carrier: TensorCarrier::F64,
            shape,
            leaf_unit: unit.unwrap_or_else(Unit::one),
            level_units: vec![None, None],
        },
        structure,
    ))
}

fn extract_scalar_carrier(
    env: &mut UnitCheckEnv,
    ast: &AstArena,
    tid: AstTypeId,
    interner: &mut Interner,
    report: &mut AstLinalgCheckReport,
) -> Option<(TensorCarrier, Option<Unit>)> {
    let unit = extract_unit_facet(env, ast, tid, interner, report);
    let name = match ast.ty(tid)? {
        AstType::Name(path) => path.last().and_then(|s| interner.resolve(*s))?,
        AstType::Apply { path, .. } => path.last().and_then(|s| interner.resolve(*s))?,
        _ => return None,
    };
    let carrier = match name {
        "int" => TensorCarrier::Int,
        "rat" => TensorCarrier::Rat,
        "f64" => TensorCarrier::F64,
        "f32" => TensorCarrier::F32,
        "f16" => TensorCarrier::F16,
        "bf16" => TensorCarrier::Bf16,
        "complex" | "Complex" | "ComplexF64" | "ComplexInt" => TensorCarrier::Complex,
        "quat" | "Quat" | "QuatF64" | "QuatInt" => TensorCarrier::Quat,
        "oct" | "Oct" | "OctF64" | "OctInt" => TensorCarrier::Oct,
        _ => return None,
    };
    Some((carrier, unit))
}

fn extract_unit_facet(
    env: &mut UnitCheckEnv,
    ast: &AstArena,
    tid: AstTypeId,
    interner: &mut Interner,
    report: &mut AstLinalgCheckReport,
) -> Option<Unit> {
    let facets = ast.type_facets(tid)?;
    for f in facets {
        let name = interner.resolve(f.facet).unwrap_or("");
        if name != "units" && name != "assumedUnits" {
            continue;
        }
        if let Some(txt) = extract_str_arg(ast, &f.args, interner) {
            match env.resolve_unit_text(&txt, interner, f.span) {
                Ok(u) => return Some(u),
                Err(d) => report.diagnostics.push(*d),
            }
        }
    }
    None
}

pub(super) fn extract_str_arg(
    ast: &AstArena,
    args: &[CallArg],
    interner: &Interner,
) -> Option<String> {
    if args.len() != 1 {
        return None;
    }
    extract_str_expr(ast, args[0].value?, interner)
}

pub(super) fn extract_str_expr(ast: &AstArena, eid: ExprId, interner: &Interner) -> Option<String> {
    let Expr::String(sym) = ast.expr(eid)? else {
        return None;
    };
    let raw = interner.resolve(*sym)?;
    let inner = raw
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .unwrap_or(raw);
    Some(inner.replace("\\\"", "\"").replace("\\\\", "\\"))
}
