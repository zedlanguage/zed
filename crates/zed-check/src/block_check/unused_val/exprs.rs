//! Iterative expression visitor for [`super::UnusedGraph`], handling
//! dead-branch pruning, call overload selection, punned fields, mutating
//! loop-state receivers, and `::frames` lookback reads.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, DisplayExpr, Expr, ExprId, StmtId, StringPart};

use super::collect::{CollectCtx, LoopFrame, Work};
use super::stmts::{block_has_bare_return, prebind_block_local_fns, prebind_loop_initials};

/// Visits one live expression node and enqueues its child worklist items.
pub(super) fn step_expr(
    ctx: &mut CollectCtx<'_>,
    id: ExprId,
    owner: u32,
    depth: u32,
    loop_bind: Option<(SymId, Option<DefId>)>,
) {
    if ctx.env.effects.dead_branches.is_branch_dead(id) {
        return;
    }
    let Some(expr) = ctx.inputs.ast.expr(id) else {
        return;
    };
    match expr {
        Expr::Name(_) => {
            if let Some(res) = ctx.inputs.resolved.expr_resolution(id) {
                ctx.record_resolution(owner, res);
            }
        }
        Expr::Block { stmts, tail } => step_block(ctx, id, stmts, *tail, owner, depth),
        Expr::Loop { body, .. } => {
            let (bsym, bdef) = loop_bind.unwrap_or((SymId(u32::MAX), None));
            let mut frame = LoopFrame {
                binding_sym: (bsym != SymId(u32::MAX)).then_some(bsym),
                binding_def: bdef,
                loop_span: ctx.inputs.ast.expr_span(id).unwrap_or_else(Span::synthetic),
                vars: FastHashMap::default(),
            };
            prebind_loop_initials(ctx, *body, depth, &mut frame);
            ctx.loops.push(frame);
            ctx.work.push(Work::PopLoop);
            ctx.push_expr(*body, owner, depth);
        }
        Expr::Call { callee, args } => {
            ctx.push_call_args(id, args, owner, depth);
            if let Some(&sel) = ctx.env.selected_calls.get(id.0)
                && matches!(ctx.inputs.ast.expr(*callee), Some(Expr::Name(_)))
            {
                ctx.graph.add_def_edge(ctx.inputs, owner, sel);
            } else {
                ctx.push_expr(*callee, owner, depth);
            }
        }
        Expr::InfixCall { lhs, rhs, .. } => {
            record_selected_or_res(ctx, id, owner);
            ctx.push_expr(*rhs, owner, depth);
            ctx.push_expr(*lhs, owner, depth);
        }
        Expr::MethodCall { receiver, args, .. } => {
            record_selected_or_res(ctx, id, owner);
            ctx.push_call_args(id, args, owner, depth);
            ctx.push_expr(*receiver, owner, depth);
        }
        Expr::MutMethodCall { receiver, args, .. } => {
            step_mut_method_call(ctx, id, *receiver, args, owner, depth);
        }
        Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
            if let Some(res) = ctx.inputs.resolved.expr_resolution(id) {
                ctx.record_resolution(owner, res);
            }
            record_frames_field_read(ctx, *receiver, *field, owner);
            ctx.push_expr(*receiver, owner, depth);
        }
        Expr::Record(fields) => {
            for (i, f) in fields.iter().enumerate().rev() {
                if let Some(v) = f.value {
                    ctx.push_expr(v, owner, depth);
                } else if let Some(res) = ctx.inputs.resolved.record_field_pun_resolution(id, i) {
                    ctx.record_resolution(owner, res);
                }
            }
        }
        _ => step_expr_rest(ctx, id, expr, owner, depth, loop_bind),
    }
}

fn step_expr_rest(
    ctx: &mut CollectCtx<'_>,
    id: ExprId,
    expr: &Expr,
    owner: u32,
    depth: u32,
    loop_bind: Option<(SymId, Option<DefId>)>,
) {
    match expr {
        Expr::Annotated {
            annots,
            expr: inner,
        } => {
            ctx.push_expr_with_loop_bind(*inner, owner, depth, loop_bind);
            ctx.push_annots(annots, owner, depth);
        }
        Expr::Lambda { params, body } => {
            ctx.push_expr(*body, owner, depth);
            for p in params.iter().rev() {
                if let Some(d) = p.default {
                    ctx.push_expr(d, owner, depth);
                }
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            if let Some(eb) = else_branch {
                ctx.push_expr(*eb, owner, depth);
            }
            ctx.push_expr(*then_branch, owner, depth);
            ctx.push_expr(*cond, owner, depth);
        }
        Expr::Match { scrutinee, arms } => {
            for arm in arms.iter().rev() {
                ctx.push_expr(arm.body, owner, depth);
                if let Some(g) = arm.guard {
                    ctx.push_expr(g, owner, depth);
                }
            }
            ctx.push_expr(*scrutinee, owner, depth);
        }
        Expr::Else { expr: base, arms } => {
            for arm in arms.iter().rev() {
                ctx.push_expr(arm.body, owner, depth);
            }
            ctx.push_expr(*base, owner, depth);
        }
        Expr::For { gens, guard, body } => {
            ctx.push_expr(*body, owner, depth);
            if let Some(gd) = guard {
                ctx.push_expr(*gd, owner, depth);
            }
            for g in gens.iter().rev() {
                ctx.push_expr(g.iter, owner, depth);
            }
        }
        Expr::WithFacet { base, args, .. } => {
            ctx.push_call_args(id, args, owner, depth);
            ctx.push_expr(*base, owner, depth);
        }
        Expr::Without { base, args, .. } => {
            if let Some(call_args) = args {
                ctx.push_call_args(id, call_args, owner, depth);
            }
            ctx.push_expr(*base, owner, depth);
        }
        Expr::With { base, updates } => {
            for u in updates.iter().rev() {
                ctx.push_expr(u.value, owner, depth);
            }
            ctx.push_expr(*base, owner, depth);
        }
        _ => push_simple_children(ctx, expr, owner, depth),
    }
}

fn push_simple_children(ctx: &mut CollectCtx<'_>, expr: &Expr, owner: u32, depth: u32) {
    match expr {
        Expr::Unary { operand, .. }
        | Expr::Is { expr: operand, .. }
        | Expr::ReadFacet {
            receiver: operand, ..
        } => ctx.push_expr(*operand, owner, depth),
        Expr::Binary { lhs, rhs, .. }
        | Expr::Index {
            receiver: lhs,
            index: rhs,
        } => {
            ctx.push_expr(*rhs, owner, depth);
            ctx.push_expr(*lhs, owner, depth);
        }
        Expr::Range { start, end, .. } => {
            if let Some(e) = end {
                ctx.push_expr(*e, owner, depth);
            }
            ctx.push_expr(*start, owner, depth);
        }
        Expr::Tuple(xs)
        | Expr::Array(xs)
        | Expr::ParBool { operands: xs, .. }
        | Expr::Display(DisplayExpr::Set(xs)) => {
            for &x in xs.iter().rev() {
                ctx.push_expr(x, owner, depth);
            }
        }
        Expr::Display(DisplayExpr::Map(es)) => {
            for &(k, v) in es.iter().rev() {
                ctx.push_expr(v, owner, depth);
                ctx.push_expr(k, owner, depth);
            }
        }
        Expr::StringInterp { parts, .. } => {
            for p in parts.iter().rev() {
                if let StringPart::Hole(h) = p {
                    ctx.push_expr(*h, owner, depth);
                }
            }
        }
        Expr::Remap(r) => r.for_each_child_expr_rev(|c| ctx.push_expr(c, owner, depth)),
        _ => {}
    }
}

fn step_block(
    ctx: &mut CollectCtx<'_>,
    block_id: ExprId,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    owner: u32,
    depth: u32,
) {
    let undo_mark = ctx.scope_undo.len();
    prebind_block_local_fns(ctx, stmts);
    let has_bare = block_has_bare_return(ctx.env, ctx.inputs, block_id, stmts, tail);
    ctx.work.push(Work::PopScope { undo_mark });
    if let Some(t) = tail {
        ctx.push_expr(t, owner, depth);
    }
    for &sid in stmts.iter().rev() {
        ctx.work.push(Work::Stmt {
            id: sid,
            owner,
            depth,
            block_has_bare_return: has_bare,
        });
    }
}

fn record_selected_or_res(ctx: &mut CollectCtx<'_>, id: ExprId, owner: u32) {
    if let Some(&sel) = ctx.env.selected_calls.get(id.0) {
        ctx.graph.add_def_edge(ctx.inputs, owner, sel);
    } else if let Some(res) = ctx.inputs.resolved.expr_resolution(id) {
        ctx.record_resolution(owner, res);
    }
}

fn step_mut_method_call(
    ctx: &mut CollectCtx<'_>,
    id: ExprId,
    receiver: ExprId,
    args: &[CallArg],
    owner: u32,
    depth: u32,
) {
    let loop_var = mut_receiver_loop_var(ctx, receiver);
    let call_owner = match loop_var {
        Some((_, node)) if !ctx.env.effects.expr_writes_external(id) => node,
        _ => owner,
    };
    record_selected_or_res(ctx, id, call_owner);
    ctx.push_call_args(id, args, call_owner, depth);
    if loop_var.is_some() {
        push_receiver_indices_only(ctx, receiver, call_owner, depth);
    } else {
        ctx.push_expr(receiver, call_owner, depth);
    }
}

fn mut_receiver_loop_var(ctx: &CollectCtx<'_>, mut receiver: ExprId) -> Option<(DefId, u32)> {
    while let Some(expr) = ctx.inputs.ast.expr(receiver) {
        match expr {
            Expr::Index { receiver: r, .. }
            | Expr::Field { receiver: r, .. }
            | Expr::Annotated { expr: r, .. } => receiver = *r,
            Expr::Name(sym) => {
                let (def_id, node) = ctx.lookup_loop_var(*sym)?;
                return matches!(
                    ctx.inputs.resolved.expr_resolution(receiver),
                    Some(Resolution::Single(d)) if *d == def_id
                )
                .then_some((def_id, node));
            }
            _ => break,
        }
    }
    None
}

fn push_receiver_indices_only(
    ctx: &mut CollectCtx<'_>,
    mut receiver: ExprId,
    owner: u32,
    depth: u32,
) {
    while let Some(expr) = ctx.inputs.ast.expr(receiver) {
        match expr {
            Expr::Index {
                receiver: inner,
                index,
            } => {
                ctx.push_expr(*index, owner, depth);
                receiver = *inner;
            }
            Expr::Field {
                receiver: inner, ..
            }
            | Expr::Annotated { expr: inner, .. } => receiver = *inner,
            _ => break,
        }
    }
}

fn record_frames_field_read(
    ctx: &mut CollectCtx<'_>,
    mut receiver: ExprId,
    field: SymId,
    owner: u32,
) {
    let ast: &AstArena = ctx.inputs.ast;
    while let Some(expr) = ast.expr(receiver) {
        match expr {
            Expr::Index {
                receiver: inner, ..
            }
            | Expr::Annotated { expr: inner, .. } => receiver = *inner,
            Expr::ReadFacet {
                receiver: loop_ref,
                facet,
            } => {
                if ctx.inputs.interner.resolve(*facet) != Some("frames") {
                    return;
                }
                if let Some(Resolution::Single(def_id)) =
                    ctx.inputs.resolved.expr_resolution(*loop_ref)
                    && let Some(&node) = ctx
                        .loop_def_vars
                        .get(def_id)
                        .and_then(|vars| vars.get(&field))
                {
                    ctx.graph.add_edge(owner, node);
                    return;
                }
                if let Some(Expr::Name(lsym)) = ast.expr(*loop_ref) {
                    for frame in ctx.loops.iter().rev() {
                        if frame.binding_sym == Some(*lsym)
                            && let Some(&(_, node)) = frame.vars.get(&field)
                        {
                            ctx.graph.add_edge(owner, node);
                            return;
                        }
                    }
                }
                return;
            }
            _ => return,
        }
    }
}
