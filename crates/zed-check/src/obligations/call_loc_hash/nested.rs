//! Scoped `Match`/`Else` callback classifiers and nested `Decl::{Struct, Push,
//! IndexedDef}` handlers shared across [`super::scan_step`], [`super::effect`],
//! [`super::effect_scope`], and [`super::super::call_loc_hash`].

#![forbid(unsafe_code)]

use zed_hash::Hasher;
use zed_intern::Interner;
use zed_syntax::ast::{
    AstArena, BindTarget, BoundaryItem, Decl, DeclId, Expr, ExprId, IndexKey, PatId, Stmt, StmtId,
};

use super::super::call_loc_hash::{HashCtx, HashTask, PlannedStmt, plan_bind_stmt};
use super::super::call_loc_hash_ast::{
    has_annot, hash_top_indexed_header, hash_top_push_header, hash_top_struct_header, peel_annots,
};
use super::effect::{EffFrame, classify_local_rhs_callable, eval_lambda_body_effect};
use super::effect_scope::{bind_pat_unknown, for_each_pat_binder, push_stmt_expr_list};
use super::env::{
    ScopedDiagEnv, is_diag_push_target, is_primed_loop_push, is_pure_non_callable_expr,
};
use super::scan::{LocalKind, UnitScan};

enum CbFrame {
    Expr(ExprId),
    BindPat(PatId),
    PopScope,
}

/// Strictly iterative scoped check for whether `root` may evaluate to an
/// unknown local callable (binding `Match`/`Else` pattern variables as
/// [`LocalKind::UnknownCallable`] inside arm bodies while keeping binder-free
/// arms precise).
pub(super) fn arg_expr_has_unknown_callback(
    sc: &mut UnitScan<'_>,
    root: ExprId,
    is_cb_pos: bool,
) -> bool {
    let saved = sc.scope_depth;
    let mut stack = vec![CbFrame::Expr(root)];
    while let Some(frame) = stack.pop() {
        match frame {
            CbFrame::PopScope => sc.pop_scope(),
            CbFrame::BindPat(pid) => {
                sc.enter_scope();
                for_each_pat_binder(sc.ast, pid, |sym| {
                    sc.bind_local(sym, LocalKind::UnknownCallable);
                });
            }
            CbFrame::Expr(eid) => {
                if step_scan_cb_expr(sc, eid, is_cb_pos, &mut stack) {
                    while sc.scope_depth > saved {
                        sc.pop_scope();
                    }
                    return true;
                }
            }
        }
    }
    false
}

fn push_match_else_cb_frames(expr: &Expr, stack: &mut Vec<CbFrame>) -> bool {
    match expr {
        Expr::If {
            then_branch,
            else_branch,
            ..
        } => {
            stack.push(CbFrame::Expr(*then_branch));
            if let Some(el) = else_branch {
                stack.push(CbFrame::Expr(*el));
            }
            true
        }
        Expr::Match { arms, .. } => {
            for arm in arms.iter().rev() {
                stack.push(CbFrame::PopScope);
                stack.push(CbFrame::Expr(arm.body));
                stack.push(CbFrame::BindPat(arm.pat));
            }
            true
        }
        Expr::Else { expr, arms } => {
            for arm in arms.iter().rev() {
                if let Some(pat) = arm.pat {
                    stack.push(CbFrame::PopScope);
                    stack.push(CbFrame::Expr(arm.body));
                    stack.push(CbFrame::BindPat(pat));
                } else {
                    stack.push(CbFrame::Expr(arm.body));
                }
            }
            stack.push(CbFrame::Expr(*expr));
            true
        }
        Expr::Annotated { expr, .. } | Expr::WithFacet { base: expr, .. } => {
            stack.push(CbFrame::Expr(*expr));
            true
        }
        _ => false,
    }
}

fn step_scan_cb_expr(
    sc: &UnitScan<'_>,
    eid: ExprId,
    is_cb_pos: bool,
    stack: &mut Vec<CbFrame>,
) -> bool {
    let Some(expr) = sc.ast.expr(eid) else {
        return is_cb_pos;
    };
    if push_match_else_cb_frames(expr, stack) {
        return false;
    }
    match expr {
        Expr::Name(s) if sc.is_local_unknown_callable(*s) => true,
        Expr::Block { stmts, tail } => {
            if !stmts.is_empty() {
                return true;
            }
            if let Some(t) = tail {
                stack.push(CbFrame::Expr(*t));
            }
            false
        }
        e if is_pure_non_callable_expr(e)
            || matches!(
                e,
                Expr::Name(_)
                    | Expr::Lambda { .. }
                    | Expr::Array(_)
                    | Expr::Tuple(_)
                    | Expr::Record(_)
                    | Expr::Display(_)
            ) =>
        {
            false
        }
        _ => is_cb_pos,
    }
}

/// Strictly iterative scoped check for whether `root` evaluates to an effectful
/// or unknown-callable HOF callback, binding `Match`/`Else` pattern variables
/// as unknown callables inside arm bodies.
pub(super) fn expr_is_effectful_callback(
    ast: &AstArena,
    interner: &Interner,
    env: &mut ScopedDiagEnv<'_>,
    root: ExprId,
    strict: bool,
    is_cb_pos: bool,
    mut kids: Option<&mut Vec<(ExprId, bool, bool)>>,
) -> bool {
    let saved = env.scope_depth();
    let mut stack = vec![CbFrame::Expr(root)];
    while let Some(frame) = stack.pop() {
        match frame {
            CbFrame::PopScope => env.pop_scope(),
            CbFrame::BindPat(pid) => {
                env.push_scope();
                bind_pat_unknown(ast, pid, env);
            }
            CbFrame::Expr(eid) => {
                if step_eff_cb_expr(
                    ast,
                    interner,
                    env,
                    eid,
                    strict,
                    is_cb_pos,
                    kids.as_deref_mut(),
                    &mut stack,
                ) {
                    env.pop_scopes_to(saved);
                    return true;
                }
            }
        }
    }
    false
}

#[expect(
    clippy::too_many_arguments,
    reason = "single callback expression step shares ast, env, strictness, callback flag, and work stack"
)]
fn step_eff_cb_expr(
    ast: &AstArena,
    interner: &Interner,
    env: &mut ScopedDiagEnv<'_>,
    eid: ExprId,
    strict: bool,
    is_cb_pos: bool,
    kids: Option<&mut Vec<(ExprId, bool, bool)>>,
    stack: &mut Vec<CbFrame>,
) -> bool {
    let Some(expr) = ast.expr(eid) else {
        return is_cb_pos;
    };
    if push_match_else_cb_frames(expr, stack) {
        return false;
    }
    match expr {
        Expr::Name(s) => env.is_effectful_callee(interner, *s, strict),
        Expr::Lambda { params, body } => {
            if let Some(k) = kids
                && params.is_empty()
            {
                k.push((*body, false, false));
                return false;
            }
            eval_lambda_body_effect(ast, interner, env, params, *body)
        }
        Expr::Block { stmts, tail } => {
            if !stmts.is_empty() {
                return true;
            }
            if let Some(t) = tail {
                stack.push(CbFrame::Expr(*t));
            }
            false
        }
        e if is_pure_non_callable_expr(e)
            || matches!(
                e,
                Expr::Array(_) | Expr::Tuple(_) | Expr::Record(_) | Expr::Display(_)
            ) =>
        {
            false
        }
        _ => is_cb_pos,
    }
}

/// Collects all key, boundary-key, boundary-value, and body expressions of an
/// indexed definition into `out`.
pub(super) fn collect_indexed_exprs(
    keys: &[IndexKey],
    value: ExprId,
    boundaries: &[BoundaryItem],
    out: &mut Vec<ExprId>,
) {
    for k in keys {
        match *k {
            IndexKey::Bound { iter, .. } => out.push(iter),
            IndexKey::Expr { expr, .. } => out.push(expr),
        }
    }
    for b in boundaries {
        for k in &b.keys {
            match *k {
                IndexKey::Bound { iter, .. } => out.push(iter),
                IndexKey::Expr { expr, .. } => out.push(expr),
            }
        }
        out.push(b.value);
    }
    out.push(value);
}

#[expect(
    clippy::too_many_arguments,
    reason = "nested declaration statement handler checks annotations, updates local env, and queues exprs"
)]
pub(super) fn step_scoped_decl_stmt(
    ast: &AstArena,
    interner: &Interner,
    env: &mut ScopedDiagEnv<'_>,
    did: DeclId,
    check_control: bool,
    in_loop: bool,
    frames: &mut Vec<EffFrame>,
    vals: &mut Vec<bool>,
) {
    let (annots, inner) = peel_annots(ast, did);
    let mut annot_exprs: Vec<ExprId> = annots
        .iter()
        .flat_map(|a| a.args.iter().filter_map(|arg| arg.value))
        .collect();
    match ast.decl(inner) {
        Some(Decl::Push { target, value }) => {
            if !is_primed_loop_push(target, interner) && !is_diag_push_target(target, env, interner)
            {
                vals.push(true);
                return;
            }
            annot_exprs.extend(target.keys.iter().copied());
            annot_exprs.push(*value);
            push_stmt_expr_list(&annot_exprs, check_control, in_loop, frames, vals);
        }
        Some(Decl::Function { name, .. } | Decl::Method { name, .. }) => {
            let is_diag =
                has_annot(&annots, interner, "diagnostic") || has_annot(&annots, interner, "log");
            let (_, is_impure) = env.eval_nested_fn_flags(interner, inner, is_diag);
            env.set_local_diag(*name, is_diag, false, is_impure);
            push_stmt_expr_list(&annot_exprs, check_control, in_loop, frames, vals);
        }
        Some(Decl::Bind { targets, value, .. }) => {
            let (imp, unk) = classify_local_rhs_callable(ast, interner, env, *value);
            for t in targets {
                if let BindTarget::Name(sym) = t {
                    frames.push(EffFrame::BindLocalFlags(*sym, imp, unk));
                }
            }
            annot_exprs.push(*value);
            push_stmt_expr_list(&annot_exprs, check_control, in_loop, frames, vals);
        }
        Some(Decl::IndexedDef {
            name,
            keys,
            value,
            boundaries,
            ..
        }) => {
            frames.push(EffFrame::BindLocalFlags(*name, false, false));
            collect_indexed_exprs(keys, *value, boundaries, &mut annot_exprs);
            push_stmt_expr_list(&annot_exprs, check_control, in_loop, frames, vals);
        }
        Some(Decl::Struct { name, .. }) => {
            env.bind_struct(*name, inner);
            push_stmt_expr_list(&annot_exprs, check_control, in_loop, frames, vals);
        }
        Some(Decl::Expr(e)) => {
            annot_exprs.push(*e);
            push_stmt_expr_list(&annot_exprs, check_control, in_loop, frames, vals);
        }
        _ => push_stmt_expr_list(&annot_exprs, check_control, in_loop, frames, vals),
    }
}

/// Plans semantic-digest hashing and lexical binding tasks for a nested
/// `Stmt::Decl(did)` inside a block (`Decl::{Bind, Expr, Function, Method,
/// Struct, Push, IndexedDef}`).
pub(in super::super) fn plan_nested_decl_stmt(hctx: &mut HashCtx<'_>, did: DeclId) -> PlannedStmt {
    let (annots, inner) = peel_annots(hctx.ast, did);
    let is_annot_diag =
        has_annot(&annots, hctx.interner, "diagnostic") || has_annot(&annots, hctx.interner, "log");
    let mut annot_tasks: Vec<HashTask> = hctx
        .collect_effectful_annot_args(&annots)
        .into_iter()
        .map(HashTask::Expr)
        .collect();
    match hctx.ast.decl(inner) {
        Some(Decl::Bind { targets, value, .. }) => {
            let mut planned = plan_bind_stmt(hctx, targets, *value);
            if !annot_tasks.is_empty() {
                annot_tasks.extend(planned.tasks);
                planned.tasks = annot_tasks;
            }
            planned
        }
        Some(Decl::Expr(e)) => {
            if annot_tasks.is_empty()
                && !hctx.has_non_diag_effect(*e)
                && (is_annot_diag || hctx.is_erased_stmt(*e))
            {
                PlannedStmt::default()
            } else {
                annot_tasks.push(HashTask::Expr(*e));
                PlannedStmt::tasks(annot_tasks)
            }
        }
        Some(Decl::Function { name, .. } | Decl::Method { name, .. }) => {
            let (_, is_impure) = hctx
                .env
                .eval_nested_fn_flags(hctx.interner, inner, is_annot_diag);
            let erasable_diag = is_annot_diag && !is_impure && annot_tasks.is_empty();
            hctx.env
                .set_local_diag(*name, is_annot_diag, false, is_impure);
            if !erasable_diag {
                annot_tasks.push(HashTask::NestedFn(inner));
            }
            PlannedStmt {
                tasks: annot_tasks,
                binds: vec![HashTask::BindNestedFn(*name, is_annot_diag, is_impure)],
                bind_first: true,
            }
        }
        Some(Decl::Struct { name, .. }) => {
            hctx.env.bind_struct(*name, inner);
            annot_tasks.push(HashTask::NestedDecl(inner));
            PlannedStmt {
                tasks: annot_tasks,
                binds: vec![HashTask::BindStruct(*name, inner)],
                bind_first: true,
            }
        }
        Some(Decl::Push { target, value }) => {
            let diag_erasable = is_diag_push_target(target, &hctx.env, hctx.interner)
                && !hctx.has_non_diag_effect(*value)
                && target.keys.iter().all(|&k| !hctx.has_non_diag_effect(k))
                && annot_tasks.is_empty();
            if !diag_erasable {
                annot_tasks.push(HashTask::NestedDecl(inner));
            }
            PlannedStmt::tasks(annot_tasks)
        }
        Some(Decl::IndexedDef { name, .. }) => {
            hctx.env.set_local_var(*name, false, false, false);
            annot_tasks.push(HashTask::NestedDecl(inner));
            PlannedStmt {
                tasks: annot_tasks,
                binds: vec![HashTask::BindLocal(*name, false, false, false)],
                bind_first: false,
            }
        }
        _ => PlannedStmt::tasks(annot_tasks),
    }
}

/// Hashes a nested `Decl::{Struct, IndexedDef, Push}` or `Stmt::IndexedDef`
/// into `h` and pushes its child expressions onto `stack`.
pub(in super::super) fn step_hash_nested_decl(
    h: &mut Hasher,
    ast: &AstArena,
    interner: &Interner,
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

/// Returns `true` when argument `idx` of HOF `hof_name` occupies callback
/// position (covering both 2-callback `rekey`/`reindex` and tail callbacks).
pub(super) fn is_hof_cb_arg_pos(
    interner: &Interner,
    hof_name: &str,
    arg: &zed_syntax::ast::CallArg,
    idx: usize,
    last_idx: usize,
) -> bool {
    let Some(lbl) = arg.label.and_then(|s| interner.resolve(s)) else {
        return matches!(hof_name, "rekey" | "reindex") || idx == last_idx;
    };
    match lbl {
        "f" | "fn" | "cb" | "callback" | "func" | "pred" | "predicate" | "mapper" | "reducer"
        | "key" | "val" | "value" | "keyFn" | "valFn" | "by" | "cmp" | "compare" | "op"
        | "step" | "action" | "handler" => true,
        "init" | "initial" | "acc" | "seed" | "default" | "start" | "count" | "n" => false,
        _ => matches!(hof_name, "rekey" | "reindex") || idx == last_idx,
    }
}

/// Hashes a local `Stmt::IndexedDef` or `Stmt::Push` into `h`.
pub(in super::super) fn step_hash_stmt_decl(
    h: &mut Hasher,
    ast: &AstArena,
    interner: &Interner,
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
        _ => return,
    }
    stack.extend(exprs.into_iter().rev().map(HashTask::Expr));
}
