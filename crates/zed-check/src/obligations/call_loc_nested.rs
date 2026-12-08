//! Nested-declaration walking, parameter-default seeding, annotation task
//! pushing, and local-binding helpers for [`super::call_loc`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashSet, Hasher};
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, BindTarget, DeclId, Expr, ExprId, IndexKey, Param, PatId, StructField, Type,
    TypeId,
};

use super::call_loc::{Task, UseRole, WalkCtx, push_arg};
use super::call_loc_hash::effect::classify_local_rhs_callable;
use super::call_loc_hash::effect_scope::for_each_pat_binder;
use super::call_loc_hash::{HashTask, expr_is_tainted, has_annot, sym_str};

pub(super) fn seed_param_defaults(
    ctx: &mut WalkCtx<'_>,
    stack: &mut Vec<Task>,
    params: &[zed_syntax::ast::Param],
) {
    for p in params.iter().rev() {
        if let Some(def) = p.default {
            if ctx.is_direct_call_loc_expr(def) {
                stack.push(Task::BindLocal(p.name, true, false, true));
                if ctx.in_memoized {
                    let sp = ctx.ast.expr_span(def).unwrap_or_else(Span::synthetic);
                    ctx.record_observation(sp, UseRole::PureValue);
                } else {
                    ctx.valid_uses += 1;
                }
            } else {
                stack.push(Task::BindParamDefault(p.name, def, false));
                stack.push(Task::Expr(def, UseRole::PureValue));
            }
        } else {
            stack.push(Task::BindLocal(p.name, false, false, true));
        }
    }
}

pub(super) fn push_annot_tasks(ctx: &mut WalkCtx<'_>, stack: &mut Vec<Task>, annots: &[Annot]) {
    let prev_diag = ctx.in_diag_region;
    for a in annots {
        let name = sym_str(ctx.interner, a.name);
        let is_diag_annot = matches!(name, "log" | "diagnostic");
        let role = if is_diag_annot || matches!(name, "ensure" | "invariant" | "law") {
            UseRole::DiagnosticSink
        } else {
            UseRole::PureValue
        };
        let enter_diag = is_diag_annot && !prev_diag;
        if enter_diag {
            stack.push(Task::SetDiagRegion(false));
        }
        a.args
            .iter()
            .for_each(|arg| push_arg(ctx, stack, arg, role));
        if enter_diag {
            stack.push(Task::SetDiagRegion(true));
        }
    }
}

pub(super) fn step_nested_struct_decl(
    ctx: &mut WalkCtx<'_>,
    stack: &mut Vec<Task>,
    fields: &[StructField],
) {
    let mut any = false;
    for f in fields {
        if let StructField::Typed {
            default: Some(def), ..
        } = f
        {
            if !any {
                stack.push(Task::RestoreFlags(
                    ctx.in_diagnostic_fn,
                    ctx.in_memoized,
                    ctx.in_diag_region,
                    ctx.in_nested_callable,
                    ctx.diag_loop_depth,
                ));
                any = true;
            }
            stack.push(Task::Expr(*def, UseRole::PureValue));
        }
    }
    if any {
        ctx.in_diagnostic_fn = false;
        ctx.in_diag_region = false;
        ctx.in_nested_callable = true;
        ctx.diag_loop_depth = 0;
    }
}

pub(super) fn step_nested_fn_decl(
    ctx: &mut WalkCtx<'_>,
    stack: &mut Vec<Task>,
    annots: &[Annot],
    inner_id: DeclId,
    name: SymId,
    params: &[zed_syntax::ast::Param],
    body: ExprId,
) {
    let prev_diag = ctx.in_diagnostic_fn;
    let prev_memo = ctx.in_memoized;
    let prev_region = ctx.in_diag_region;
    let prev_nested = ctx.in_nested_callable;
    let prev_loop_d = ctx.diag_loop_depth;
    let is_diag_sink =
        has_annot(annots, ctx.interner, "diagnostic") || has_annot(annots, ctx.interner, "log");
    let next_diag = is_diag_sink || has_annot(annots, ctx.interner, "law");
    let next_memo = prev_memo || has_annot(annots, ctx.interner, "memoized");
    let (leaks_loc, is_impure) = ctx
        .env
        .eval_nested_fn_flags(ctx.interner, inner_id, next_diag);
    ctx.env
        .set_local_diag(name, is_diag_sink, leaks_loc, is_impure);
    ctx.in_diagnostic_fn = next_diag;
    ctx.in_memoized = next_memo;
    ctx.in_diag_region = is_diag_sink;
    ctx.in_nested_callable = true;
    ctx.diag_loop_depth = 0;
    let r = if next_diag {
        UseRole::DiagnosticSink
    } else {
        UseRole::ReturnValue
    };
    stack.push(Task::RestoreFlags(
        prev_diag,
        prev_memo,
        prev_region,
        prev_nested,
        prev_loop_d,
    ));
    stack.push(Task::PopScope);
    stack.push(Task::Expr(body, r));
    seed_param_defaults(ctx, stack, params);
    stack.push(Task::EnterScope);
}

pub(super) fn bind_targets_and_rhs(
    ctx: &mut WalkCtx<'_>,
    stack: &mut Vec<Task>,
    targets: &[BindTarget],
    value: ExprId,
) {
    let rhs_tainted = expr_is_tainted(ctx.ast, value, ctx.interner, &ctx.env.tainted);
    let (is_impure, is_unk) =
        classify_local_rhs_callable(ctx.ast, ctx.interner, &mut ctx.env, value);
    let is_direct_alias = matches!(ctx.ast.expr(value), Some(Expr::Name(_))) && rhs_tainted;
    for t in targets {
        if let BindTarget::Name(sym) = t {
            stack.push(Task::BindLocal(*sym, rhs_tainted, is_impure, is_unk));
        }
    }
    if ctx.in_memoized && rhs_tainted {
        let sp = ctx.ast.expr_span(value).unwrap_or_else(Span::synthetic);
        ctx.record_observation(sp, UseRole::PureValue);
    } else if !is_direct_alias {
        stack.push(Task::Expr(value, UseRole::PureValue));
    }
}

pub(super) fn untaint_pattern(ctx: &mut WalkCtx<'_>, root: PatId) {
    for_each_pat_binder(ctx.ast, root, |sym| {
        ctx.env.set_local_var(sym, false, false, true);
    });
}

pub(super) fn push_index_keys(stack: &mut Vec<Task>, keys: &[IndexKey]) {
    for k in keys {
        match k {
            IndexKey::Bound { iter, .. } => stack.push(Task::Expr(*iter, UseRole::PureValue)),
            IndexKey::Expr { expr, .. } => stack.push(Task::Expr(*expr, UseRole::PureValue)),
        }
    }
}

/// Returns `true` iff `tid` is an unambiguously non-callable scalar/literal AST type.
pub(super) fn is_scalar_type_id(
    ast: &AstArena,
    interner: &zed_intern::Interner,
    tid: TypeId,
) -> bool {
    match ast.ty(tid) {
        Some(Type::Name(path)) if path.len() == 1 => matches!(
            sym_str(interner, path[0]),
            "int"
                | "f32"
                | "f64"
                | "bool"
                | "rat"
                | "Utf8String"
                | "String"
                | "Bytes"
                | "char"
                | "u8"
                | "u16"
                | "u32"
                | "u64"
                | "i8"
                | "i16"
                | "i32"
                | "i64"
                | "Range"
        ),
        Some(
            Type::LitInt { .. }
            | Type::LitRat { .. }
            | Type::LitFloat { .. }
            | Type::LitBool(_)
            | Type::LitString(_)
            | Type::Atom(_)
            | Type::Range { .. },
        ) => true,
        _ => false,
    }
}

/// Hashes non-`callLocation` parameters and pushes interleaved scoped
/// default-expression, local-binding, and body tasks onto `stack` in `O(|params|)`.
pub(super) fn push_scoped_param_hash(
    h: &mut Hasher,
    ast: &AstArena,
    interner: &zed_intern::Interner,
    tainted: &mut FastHashSet<SymId>,
    params: &[Param],
    body: ExprId,
    stack: &mut Vec<HashTask>,
) {
    let mut undo: Vec<(SymId, bool)> = Vec::with_capacity(params.len());
    let mut plan: Vec<(SymId, Option<ExprId>, bool)> = Vec::with_capacity(params.len());
    let mut kept_count = 0u64;
    for p in params {
        let is_tainted = p
            .default
            .is_some_and(|d| expr_is_tainted(ast, d, interner, tainted));
        let prev = tainted.contains(&p.name);
        if is_tainted {
            tainted.insert(p.name);
            plan.push((p.name, None, true));
        } else {
            tainted.remove(&p.name);
            kept_count += 1;
            plan.push((p.name, p.default, false));
        }
        undo.push((p.name, prev));
    }
    for (sym, prev) in undo.into_iter().rev() {
        if prev {
            tainted.insert(sym);
        } else {
            tainted.remove(&sym);
        }
    }
    h.write_u64(kept_count);
    for &(pname, def, is_tainted) in &plan {
        if !is_tainted {
            h.write_str(sym_str(interner, pname));
            h.write_tag(u8::from(def.is_some()));
        }
    }
    stack.push(HashTask::PopScope);
    stack.push(HashTask::Expr(body));
    for &(pname, def, is_tainted) in plan.iter().rev() {
        stack.push(HashTask::BindLocal(pname, is_tainted, false, true));
        if let Some(d) = def {
            stack.push(HashTask::Expr(d));
        }
    }
    stack.push(HashTask::EnterScope);
}
