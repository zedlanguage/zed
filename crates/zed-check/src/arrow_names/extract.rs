//! Iterative AST [`ArrowNameShape`] extraction and arrow-parameter validation
//! (`R9-04c` Bucket `A7`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, Decl, Expr, ExprId, Type as AstType, TypeId as AstTypeId,
};

use crate::arrow_names::sites::{
    check_expr_arrow_compat, check_fn_ret_arrow_compat, record_callable_shapes,
    record_def_ast_shape, record_inferred_fn_ret_shape, resolve_expr_shape,
};
use crate::arrow_names::{ArrowNameShape, E_HALF_NAMED_ARROW};
use crate::diag::E_DUPLICATE_FIELD;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;

enum ExtractStep {
    Enter(AstTypeId),
    FinishArrow {
        tid: AstTypeId,
        param_names: Option<Box<[SymId]>>,
        arity: usize,
    },
    FinishTuple(AstTypeId, usize),
    FinishRecord(AstTypeId, Vec<SymId>),
    FinishAlias(DefId, AstTypeId),
}

/// Iteratively extracts and caches [`ArrowNameShape`] for `root` (and emits
/// defensive `E_HALF_NAMED_ARROW` / duplicate-param diagnostics if malformed).
pub(crate) fn extract_ast_type_shape(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    root: AstTypeId,
) -> ArrowNameShape {
    if let Some(cached) = env.arrow_shapes.ast_type_shapes.get(&root) {
        return cached.clone();
    }
    let mut work = vec![ExtractStep::Enter(root)];
    let mut out: Vec<ArrowNameShape> = Vec::new();
    let mut active_aliases: FastHashSet<DefId> = FastHashSet::default();
    while let Some(step) = work.pop() {
        match step {
            ExtractStep::Enter(tid) => step_enter_ast_shape(
                env,
                ast,
                resolved,
                interner,
                tid,
                &mut active_aliases,
                &mut work,
                &mut out,
            ),
            ExtractStep::FinishArrow {
                tid,
                param_names,
                arity,
            } => finish_arrow_step(env, tid, param_names, arity, &mut out),
            ExtractStep::FinishTuple(tid, n) => finish_tuple_step(env, tid, n, &mut out),
            ExtractStep::FinishRecord(tid, names) => finish_record_step(env, tid, names, &mut out),
            ExtractStep::FinishAlias(def_id, use_tid) => {
                active_aliases.remove(&def_id);
                let shape = out.last().cloned().unwrap_or(ArrowNameShape::None);
                env.arrow_shapes.alias_shapes.insert(def_id, shape.clone());
                env.arrow_shapes.ast_type_shapes.insert(use_tid, shape);
            }
        }
    }
    out.pop().unwrap_or(ArrowNameShape::None)
}

fn finish_arrow_step(
    env: &mut TypeEnv,
    tid: AstTypeId,
    param_names: Option<Box<[SymId]>>,
    arity: usize,
    out: &mut Vec<ArrowNameShape>,
) {
    let ret_shape = Box::new(out.pop().unwrap_or(ArrowNameShape::None));
    let start = out.len().saturating_sub(arity);
    let param_shapes: Box<[ArrowNameShape]> = out.drain(start..).collect();
    let shape = ArrowNameShape::Arrow {
        param_names,
        param_shapes,
        ret_shape,
    };
    env.arrow_shapes.ast_type_shapes.insert(tid, shape.clone());
    out.push(shape);
}

fn finish_tuple_step(env: &mut TypeEnv, tid: AstTypeId, n: usize, out: &mut Vec<ArrowNameShape>) {
    let start = out.len().saturating_sub(n);
    let elems: Vec<ArrowNameShape> = out.drain(start..).collect();
    let shape = if elems.iter().all(ArrowNameShape::is_none) {
        ArrowNameShape::None
    } else {
        ArrowNameShape::Tuple(elems.into_boxed_slice())
    };
    env.arrow_shapes.ast_type_shapes.insert(tid, shape.clone());
    out.push(shape);
}

fn finish_record_step(
    env: &mut TypeEnv,
    tid: AstTypeId,
    names: Vec<SymId>,
    out: &mut Vec<ArrowNameShape>,
) {
    let start = out.len().saturating_sub(names.len());
    let vals: Vec<ArrowNameShape> = out.drain(start..).collect();
    let mut pairs: Vec<(SymId, ArrowNameShape)> = names
        .into_iter()
        .zip(vals)
        .filter(|(_, s)| !s.is_none())
        .collect();
    pairs.sort_by_key(|(k, _)| *k);
    pairs.dedup_by_key(|(k, _)| *k);
    let shape = if pairs.is_empty() {
        ArrowNameShape::None
    } else {
        ArrowNameShape::Record(pairs.into_boxed_slice())
    };
    env.arrow_shapes.ast_type_shapes.insert(tid, shape.clone());
    out.push(shape);
}

#[expect(
    clippy::too_many_arguments,
    reason = "iterative AST arrow-shape extractor threads env, ast, resolved, interner, type id, cycle set, worklist, and stack"
)]
fn step_enter_ast_shape(
    env: &mut TypeEnv,
    ast: &AstArena,
    resolved: &ResolvedUnit,
    interner: &Interner,
    tid: AstTypeId,
    active_aliases: &mut FastHashSet<DefId>,
    work: &mut Vec<ExtractStep>,
    out: &mut Vec<ArrowNameShape>,
) {
    if let Some(cached) = env.arrow_shapes.ast_type_shapes.get(&tid) {
        out.push(cached.clone());
        return;
    }
    let Some(ty) = ast.ty(tid) else {
        out.push(ArrowNameShape::None);
        return;
    };
    let span = ast.type_span(tid).unwrap_or_else(Span::synthetic);
    match ty {
        AstType::Arrow { params, ret, .. } => {
            let param_names = validate_arrow_param_names(env, interner, params, span);
            work.push(ExtractStep::FinishArrow {
                tid,
                param_names,
                arity: params.len(),
            });
            work.push(ExtractStep::Enter(*ret));
            for p in params.iter().rev() {
                work.push(ExtractStep::Enter(p.ty));
            }
        }
        AstType::Tuple(items) => {
            work.push(ExtractStep::FinishTuple(tid, items.len()));
            for &item in items.iter().rev() {
                work.push(ExtractStep::Enter(item));
            }
        }
        AstType::Record(fields) => {
            let names: Vec<SymId> = fields.iter().map(|f| f.name).collect();
            work.push(ExtractStep::FinishRecord(tid, names));
            for f in fields.iter().rev() {
                work.push(ExtractStep::Enter(f.ty));
            }
        }
        AstType::Name(_) | AstType::Apply { .. } => {
            step_named_or_struct_shape(env, resolved, tid, active_aliases, work, out);
        }
        _ => out.push(ArrowNameShape::None),
    }
}

fn step_named_or_struct_shape(
    env: &mut TypeEnv,
    resolved: &ResolvedUnit,
    tid: AstTypeId,
    active_aliases: &mut FastHashSet<DefId>,
    work: &mut Vec<ExtractStep>,
    out: &mut Vec<ArrowNameShape>,
) {
    let Some(Resolution::Single(def_id)) = resolved.type_resolution(tid) else {
        out.push(ArrowNameShape::None);
        return;
    };
    if let Some(cached) = env.arrow_shapes.alias_shapes.get(def_id).cloned() {
        env.arrow_shapes.ast_type_shapes.insert(tid, cached.clone());
        out.push(cached);
        return;
    }
    if let Some(&alias_ast) = env.type_aliases.get(def_id)
        && active_aliases.insert(*def_id)
    {
        work.push(ExtractStep::FinishAlias(*def_id, tid));
        work.push(ExtractStep::Enter(alias_ast));
        return;
    }
    if let Some(info) = env.struct_defs.get(def_id) {
        let mut pairs: Vec<(SymId, ArrowNameShape)> = info
            .fields
            .iter()
            .filter_map(|f| {
                env.arrow_shapes
                    .struct_field_shapes
                    .get(&(*def_id, f.name))
                    .filter(|s| !s.is_none())
                    .map(|s| (f.name, s.clone()))
            })
            .collect();
        pairs.sort_by_key(|(k, _)| *k);
        let shape = if pairs.is_empty() {
            ArrowNameShape::None
        } else {
            ArrowNameShape::Record(pairs.into_boxed_slice())
        };
        env.arrow_shapes.ast_type_shapes.insert(tid, shape.clone());
        out.push(shape);
        return;
    }
    out.push(ArrowNameShape::None);
}

fn validate_arrow_param_names(
    env: &mut TypeEnv,
    interner: &Interner,
    params: &[zed_syntax::ast::ArrowParam],
    span: Span,
) -> Option<Box<[SymId]>> {
    let has_named = params.iter().any(|p| p.name.is_some());
    let has_unnamed = params.iter().any(|p| p.name.is_none());
    if has_named && has_unnamed {
        env.push_diag(DiagDoc::error(
            E_HALF_NAMED_ARROW,
            span,
            "arrow type parameters must be either all named or all unnamed",
        ));
        return None;
    }
    if !has_named {
        return None;
    }
    let wild = env.arrow_shapes.wild_sym;
    let mut names = Vec::with_capacity(params.len());
    let mut seen: FastHashSet<SymId> = FastHashSet::default();
    for p in params {
        if let Some(sym) = p.name {
            if sym != wild && !seen.insert(sym) {
                let pname = interner.resolve(sym).unwrap_or("?");
                env.push_diag(DiagDoc::error(
                    E_DUPLICATE_FIELD,
                    span,
                    format!("duplicate parameter name `{pname}` in arrow type"),
                ));
            }
            names.push(sym);
        }
    }
    Some(names.into_boxed_slice())
}

/// Seeds [`ArrowNameShape`] metadata for a top-level declaration during staged pass-1 header seeding.
pub fn seed_staged_decl_shapes(env: &mut TypeEnv, decl: &Decl, def_id: DefId) {
    match decl {
        Decl::Function { params, ret_ty, .. } => {
            record_callable_shapes(env, def_id, params, 0, *ret_ty);
        }
        Decl::Method { params, ret_ty, .. } => {
            record_callable_shapes(env, def_id, params, 1, *ret_ty);
        }
        Decl::Signature { ty, .. } | Decl::Bind { ty: Some(ty), .. } => {
            record_def_ast_shape(env, def_id, *ty);
        }
        _ => {}
    }
}

/// Sets expected [`ArrowNameShape`] on a top-level binding RHS from its optional type annotation.
pub fn set_expected_bind_ast_shape(env: &mut TypeEnv, ty_ast: Option<AstTypeId>, val_expr: ExprId) {
    if let Some(tid) = ty_ast
        && let Some(sh) = env.arrow_shapes.ast_type_shapes.get(&tid).cloned()
        && !sh.is_none()
    {
        env.arrow_shapes.set_expected_expr_shape(val_expr, sh);
    }
}

/// Validates and records [`ArrowNameShape`] for a staged top-level `Decl::Bind`.
#[expect(
    clippy::too_many_arguments,
    reason = "staged bind arrow check threads env, inputs, targets, def, annotation, rhs, and spans"
)]
pub fn finish_staged_bind_arrow_shape(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    targets: &[BindTarget],
    def: Option<DefId>,
    ty_ast: Option<AstTypeId>,
    val_expr: ExprId,
    span: Span,
    annot_span: Option<Span>,
) {
    let ann_shape = ty_ast
        .and_then(|t| env.arrow_shapes.ast_type_shapes.get(&t).cloned())
        .filter(|s| !s.is_none());
    let vspan = inputs.ast.expr_span(val_expr).unwrap_or(span);
    if let Some(ref exp) = ann_shape {
        check_expr_arrow_compat(env, inputs, val_expr, exp, vspan, annot_span);
    }
    let final_shape = match ann_shape {
        Some(sh) => sh,
        None => resolve_expr_shape(env, inputs, val_expr),
    };
    bind_targets_arrow_shape(env, targets, final_shape, def, span);
}

/// Records `final_shape` on single or tuple-destructured [`BindTarget`] defs.
pub(crate) fn bind_targets_arrow_shape(
    env: &mut TypeEnv,
    targets: &[BindTarget],
    final_shape: ArrowNameShape,
    single_def: Option<DefId>,
    stmt_span: Span,
) {
    if final_shape.is_none() {
        return;
    }
    if let [BindTarget::Name(sym)] = targets {
        let def_id = match single_def {
            Some(d) => Some(d),
            None => env.binder_def(*sym, stmt_span),
        };
        if let Some(def_id) = def_id {
            env.arrow_shapes.def_shapes.insert(def_id, final_shape);
        }
        return;
    }
    if let ArrowNameShape::Tuple(elems) = final_shape
        && elems.len() == targets.len()
    {
        for (target, sh) in targets.iter().zip(elems.into_vec()) {
            if !sh.is_none()
                && let BindTarget::Name(sym) = *target
                && let Some(def_id) = env.binder_def(sym, stmt_span)
            {
                env.arrow_shapes.def_shapes.insert(def_id, sh);
            }
        }
    }
}

/// Forwards expected element [`ArrowNameShape`]s onto a tuple literal's items.
pub(crate) fn enter_tuple_shapes(env: &mut TypeEnv, id: ExprId, items: &[ExprId]) {
    let Some(ArrowNameShape::Tuple(es)) = env.arrow_shapes.expected_expr_shape(id).cloned() else {
        return;
    };
    if es.len() != items.len() {
        return;
    }
    for (&item, sh) in items.iter().zip(es.into_vec()) {
        if !sh.is_none() {
            env.arrow_shapes.set_expected_expr_shape(item, sh);
        }
    }
}

/// Synthesizes [`ArrowNameShape::Tuple`] for a finished tuple literal when any
/// element carries a non-empty arrow name shape.
pub(crate) fn finish_tuple_shape(env: &mut TypeEnv, inputs: &CheckInputs<'_>, id: ExprId) {
    let Some(Expr::Tuple(items)) = inputs.ast.expr(id) else {
        return;
    };
    let elems: Vec<ArrowNameShape> = items
        .iter()
        .map(|&it| resolve_expr_shape(env, inputs, it))
        .collect();
    if elems.iter().any(|s| !s.is_none()) {
        env.arrow_shapes
            .expr_shapes
            .insert(id, ArrowNameShape::Tuple(elems.into_boxed_slice()));
    }
}

/// Checks or records a staged callable body's return [`ArrowNameShape`].
pub fn verify_staged_fn_ret_shape(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    def_id: Option<DefId>,
    expr: ExprId,
    has_declared_ret: bool,
    ret_span: Option<Span>,
) {
    if has_declared_ret {
        let span = inputs.ast.expr_span(expr).unwrap_or_else(Span::synthetic);
        check_fn_ret_arrow_compat(env, inputs, def_id, expr, span, ret_span);
    } else {
        record_inferred_fn_ret_shape(env, inputs, def_id, expr);
    }
}

/// Propagates joined [`ArrowNameShape`] across a DAG-split staged `Expr::If` and its wrapper blocks.
pub fn propagate_staged_if_shape(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    if_expr: ExprId,
    then_br: ExprId,
    else_br: Option<ExprId>,
    wrappers: &[ExprId],
    pruned_arm: Option<bool>,
) {
    let then_unreach = pruned_arm == Some(false);
    let else_unreach = pruned_arm == Some(true);
    crate::arrow_names::expr_shapes::propagate_if_shape(
        env,
        inputs,
        if_expr,
        then_br,
        else_br,
        then_unreach,
        else_unreach,
    );
    if let Some(sh) = env.arrow_shapes.expr_shapes.get(&if_expr).cloned() {
        for &blk in wrappers {
            env.arrow_shapes.expr_shapes.insert(blk, sh.clone());
        }
    }
}
