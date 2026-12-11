//! Nested-declaration walking, parameter-default seeding, annotation task
//! pushing, and local-binding helpers for [`super::call_loc`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashSet, Hasher};
use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{
    Annot, AstArena, BindTarget, CallArg, Decl, DeclId, Expr, ExprId, IndexKey, Param, PatId, Stmt,
    StmtId, StructField, Type, TypeId,
};

use super::call_loc::{Task, UseRole, WalkCtx, push_arg};
use super::call_loc_hash::defaults::CALL_LOCATION_IDENT;
use super::call_loc_hash::effect::classify_local_rhs_callable;
use super::call_loc_hash::effect_scope::for_each_pat_binder;
use super::call_loc_hash::{HashTask, expr_is_tainted, has_annot, sym_str};
use super::call_loc_hash_ast::{
    hash_top_indexed_header, hash_top_push_header, hash_top_struct_header,
};

pub(super) fn seed_param_defaults(
    ctx: &mut WalkCtx<'_>,
    stack: &mut Vec<Task>,
    params: &[zed_syntax::ast::Param],
) {
    for p in params.iter().rev() {
        let is_unk = !p
            .ty
            .is_some_and(|tid| is_scalar_type_id(ctx.ast, ctx.interner, tid));
        if let Some(def) = p.default {
            if ctx.is_direct_call_loc_expr(def) {
                stack.push(Task::BindLocal(p.name, true, false, is_unk));
                if ctx.in_memoized {
                    let sp = ctx.ast.expr_span(def).unwrap_or_else(Span::synthetic);
                    ctx.record_observation(sp, UseRole::PureValue);
                } else {
                    ctx.valid_uses += 1;
                }
            } else {
                stack.push(Task::BindParamDefault(p.name, def, false, is_unk));
                stack.push(Task::Expr(def, UseRole::PureValue));
            }
        } else {
            stack.push(Task::BindLocal(p.name, false, false, is_unk));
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
    let has_defaults = fields.iter().any(|f| {
        matches!(
            f,
            StructField::Typed {
                default: Some(_),
                ..
            }
        )
    });
    if !has_defaults {
        return;
    }
    stack.push(Task::RestoreFlags(
        ctx.in_diagnostic_fn,
        ctx.in_memoized,
        ctx.in_diag_region,
        ctx.in_nested_callable,
        ctx.diag_loop_depth,
    ));
    stack.push(Task::PopScope);
    for f in fields.iter().rev() {
        if let StructField::Typed {
            name, ty, default, ..
        } = f
        {
            let is_unk = !is_scalar_type_id(ctx.ast, ctx.interner, *ty);
            stack.push(Task::BindLocal(*name, false, false, is_unk));
            if let Some(def) = default {
                stack.push(Task::Expr(*def, UseRole::PureValue));
            }
        }
    }
    stack.push(Task::EnterScope);
    ctx.in_diagnostic_fn = false;
    ctx.in_diag_region = false;
    ctx.in_nested_callable = true;
    ctx.diag_loop_depth = 0;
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
    let _ = ctx
        .env
        .bind_nested_fn(ctx.interner, name, inner_id, is_diag_sink, next_diag);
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
    let mut plan: Vec<(SymId, Option<ExprId>, bool, bool)> = Vec::with_capacity(params.len());
    let mut kept_count = 0u64;
    for p in params {
        let is_tainted = p
            .default
            .is_some_and(|d| expr_is_tainted(ast, d, interner, tainted));
        let is_unk = !p
            .ty
            .is_some_and(|tid| is_scalar_type_id(ast, interner, tid));
        let prev = tainted.contains(&p.name);
        if is_tainted {
            tainted.insert(p.name);
            plan.push((p.name, None, true, is_unk));
        } else {
            tainted.remove(&p.name);
            kept_count += 1;
            plan.push((p.name, p.default, false, is_unk));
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
    for &(pname, def, is_tainted, _) in &plan {
        if !is_tainted {
            h.write_str(sym_str(interner, pname));
            h.write_tag(u8::from(def.is_some()));
        }
    }
    stack.push(HashTask::PopScope);
    stack.push(HashTask::Expr(body));
    for &(pname, def, is_tainted, is_unk) in plan.iter().rev() {
        stack.push(HashTask::BindLocal(pname, is_tainted, false, is_unk));
        if let Some(d) = def {
            stack.push(HashTask::Expr(d));
        }
    }
    stack.push(HashTask::EnterScope);
}

/// Frame-hashes every non-`callLocation`-tainted argument in `args`, preserving
/// argument label presence/spelling and punned-vs-explicit discriminators, and
/// pushes kept value expressions onto `stack` in left-to-right LIFO order.
pub(super) fn hash_call_args_erasing_call_loc(
    h: &mut Hasher,
    ast: &AstArena,
    interner: &zed_intern::Interner,
    tainted: &FastHashSet<SymId>,
    args: &[CallArg],
    stack: &mut Vec<HashTask>,
) {
    let mut kept: Vec<(Option<SymId>, Option<ExprId>)> = Vec::with_capacity(args.len());
    for a in args {
        match a.value {
            Some(v) => {
                if !expr_is_tainted(ast, v, interner, tainted) {
                    kept.push((a.label, Some(v)));
                }
            }
            None => {
                if let Some(lbl) = a.label
                    && sym_str(interner, lbl) != CALL_LOCATION_IDENT
                    && !tainted.contains(&lbl)
                {
                    kept.push((Some(lbl), None));
                }
            }
        }
    }
    h.write_u64(kept.len() as u64);
    for &(label, val) in &kept {
        match label {
            Some(lbl) => {
                h.write_tag(1);
                h.write_str(sym_str(interner, lbl));
            }
            None => h.write_tag(0),
        }
        h.write_tag(u8::from(val.is_some()));
    }
    for (_, val) in kept.into_iter().rev() {
        if let Some(v) = val {
            stack.push(HashTask::Expr(v));
        }
    }
}

/// Hashes a nested `Decl::{Struct, IndexedDef, Push}` into `h` and pushes its
/// child expressions onto `stack`.
pub(super) fn step_hash_nested_decl(
    h: &mut Hasher,
    ast: &AstArena,
    interner: &zed_intern::Interner,
    inner_id: DeclId,
    stack: &mut Vec<HashTask>,
) {
    let mut exprs = Vec::new();
    match ast.decl(inner_id) {
        Some(Decl::Struct { name, fields, .. }) => {
            h.write_tag(47);
            hash_top_struct_header(h, *name, fields, interner, &mut exprs);
        }
        Some(Decl::IndexedDef {
            name,
            keys,
            value,
            boundaries,
            ..
        }) => {
            h.write_tag(48);
            hash_top_indexed_header(h, *name, keys, *value, boundaries, interner, &mut exprs);
        }
        Some(Decl::Push { target, value }) => {
            h.write_tag(49);
            hash_top_push_header(h, target, *value, interner, &mut exprs);
        }
        _ => return,
    }
    stack.extend(exprs.into_iter().rev().map(HashTask::Expr));
}

/// Hashes a local `Stmt::{IndexedDef, Push, Emit}` into `h`.
pub(super) fn step_hash_stmt_decl(
    h: &mut Hasher,
    ast: &AstArena,
    interner: &zed_intern::Interner,
    sid: StmtId,
    stack: &mut Vec<HashTask>,
) {
    let mut exprs = Vec::new();
    match ast.stmt(sid) {
        Some(Stmt::IndexedDef {
            name,
            keys,
            value,
            boundaries,
            ..
        }) => {
            h.write_tag(50);
            hash_top_indexed_header(h, *name, keys, *value, boundaries, interner, &mut exprs);
        }
        Some(Stmt::Push { target, value }) => {
            h.write_tag(51);
            hash_top_push_header(h, target, *value, interner, &mut exprs);
        }
        Some(Stmt::Emit { target, value }) => {
            h.write_tag(53);
            h.write_tag(u8::from(target.is_some()));
            if let Some(t) = target {
                hash_top_push_header(h, t, *value, interner, &mut exprs);
            } else {
                exprs.push(*value);
            }
        }
        _ => return,
    }
    stack.extend(exprs.into_iter().rev().map(HashTask::Expr));
}

/// Maps formal parameter indices to written argument indices under A7 universal calls.
pub(super) fn map_iife_param_to_arg(
    params: &[zed_syntax::ast::Param],
    args: &[CallArg],
) -> Vec<Option<usize>> {
    let mut param_to_arg = vec![None; params.len()];
    for (ai, arg) in args.iter().enumerate() {
        if let Some(lbl) = arg.label
            && let Some(pi) = params.iter().position(|p| p.name == lbl)
            && param_to_arg[pi].is_none()
        {
            param_to_arg[pi] = Some(ai);
        }
    }
    let mut next_p = 0usize;
    for (ai, arg) in args.iter().enumerate() {
        if arg.label.is_some() {
            continue;
        }
        while next_p < params.len() && param_to_arg[next_p].is_some() {
            next_p += 1;
        }
        if next_p < params.len() {
            param_to_arg[next_p] = Some(ai);
            next_p += 1;
        }
    }
    param_to_arg
}
