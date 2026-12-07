//! Live-branch call-graph edge construction covering direct, overloaded, UFCS,
//! infix, and punned references across all live AST forms for `zed-check::inexact`.

#![forbid(unsafe_code)]

use zed_ds::{DiGraphBuilder, NodeId as DsNodeId};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_syntax::ast::{
    AstArena, BinOp, CallArg, Decl, DisplayExpr, Expr, ExprId, IndexKey, InitTarget, RecordField,
    Stmt, StmtId, StringPart,
};

use crate::env::TypedUnit;
use crate::infer_step::PunSite;

use super::DeadBranchOracle;

/// Read-only context for constructing dead-branch-excluded call-graph edges.
pub(super) struct EdgeCtx<'a> {
    pub(super) ast: &'a AstArena,
    pub(super) resolved: &'a ResolvedUnit,
    pub(super) typed: &'a TypedUnit,
    pub(super) def_to_idx: &'a FastHashMap<DefId, usize>,
    pub(super) fn_by_name: &'a FastHashMap<SymId, Vec<DefId>>,
    pub(super) def_by_name: &'a FastHashMap<SymId, DefId>,
}

/// Adds live call/reference edges from `from` to every top-level definition reachable
/// from `root`, excluding statically dead branches per `dead`.
pub(super) fn add_live_call_edges<D: DeadBranchOracle>(
    ctx: &EdgeCtx<'_>,
    dead: &D,
    root: ExprId,
    from: DsNodeId,
    builder: &mut DiGraphBuilder,
) {
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        if dead.is_dead(eid) {
            continue;
        }
        let Some(expr) = ctx.ast.expr(eid) else {
            continue;
        };
        record_expr_edges(ctx, eid, expr, from, builder);
        push_live_children(ctx.ast, dead, expr, &mut stack);
    }
}

fn add_edge_if_known(
    def_to_idx: &FastHashMap<DefId, usize>,
    from: DsNodeId,
    did: DefId,
    builder: &mut DiGraphBuilder,
) {
    if let Some(&target_idx) = def_to_idx.get(&did) {
        builder.add_edge(
            from,
            DsNodeId(u32::try_from(target_idx).unwrap_or(u32::MAX)),
        );
    }
}

fn record_expr_edges(
    ctx: &EdgeCtx<'_>,
    eid: ExprId,
    expr: &Expr,
    from: DsNodeId,
    builder: &mut DiGraphBuilder,
) {
    match expr {
        Expr::Name(_) => {
            if let Some(Resolution::Single(did)) = ctx.resolved.expr_resolution(eid) {
                add_edge_if_known(ctx.def_to_idx, from, *did, builder);
            }
        }
        Expr::Call { callee, args } => {
            if let Some(did) = ctx.typed.selected_call(eid) {
                add_edge_if_known(ctx.def_to_idx, from, did, builder);
            } else if let Some(res) = ctx.resolved.expr_resolution(*callee) {
                match res {
                    Resolution::Single(did) => {
                        add_edge_if_known(ctx.def_to_idx, from, *did, builder);
                    }
                    Resolution::Overload(set_id)
                    | Resolution::Ufcs {
                        candidates: set_id, ..
                    } => {
                        for did in ctx.resolved.overloads.candidates_of(*set_id).iter() {
                            add_edge_if_known(ctx.def_to_idx, from, *did, builder);
                        }
                    }
                    Resolution::UnitQual(_) | Resolution::Error => {}
                }
            }
            record_call_arg_pun_edges(ctx, eid, args, from, builder);
        }
        Expr::MethodCall { method, args, .. } | Expr::MutMethodCall { method, args, .. } => {
            record_named_call_edge(ctx, eid, *method, from, builder);
            record_call_arg_pun_edges(ctx, eid, args, from, builder);
        }
        Expr::InfixCall { op, .. } => {
            record_named_call_edge(ctx, eid, *op, from, builder);
        }
        Expr::Record(fields) => record_field_pun_edges(ctx, eid, fields, from, builder),
        _ => {}
    }
}

fn record_named_call_edge(
    ctx: &EdgeCtx<'_>,
    eid: ExprId,
    name: SymId,
    from: DsNodeId,
    builder: &mut DiGraphBuilder,
) {
    if let Some(did) = ctx.typed.selected_call(eid) {
        add_edge_if_known(ctx.def_to_idx, from, did, builder);
    } else if let Some(cands) = ctx.fn_by_name.get(&name) {
        for &did in cands {
            add_edge_if_known(ctx.def_to_idx, from, did, builder);
        }
    }
}

fn record_call_arg_pun_edges(
    ctx: &EdgeCtx<'_>,
    eid: ExprId,
    args: &[CallArg],
    from: DsNodeId,
    builder: &mut DiGraphBuilder,
) {
    for (idx, a) in args.iter().enumerate() {
        if a.value.is_some() {
            continue;
        }
        let site = PunSite::CallArg(eid, u32::try_from(idx).unwrap_or(u32::MAX));
        if let Some(Some(did)) = ctx.typed.selected_pun_entry(site) {
            add_edge_if_known(ctx.def_to_idx, from, did, builder);
        } else if let Some(sym) = a.label
            && let Some(&did) = ctx.def_by_name.get(&sym)
        {
            add_edge_if_known(ctx.def_to_idx, from, did, builder);
        }
    }
}

fn record_field_pun_edges(
    ctx: &EdgeCtx<'_>,
    eid: ExprId,
    fields: &[RecordField],
    from: DsNodeId,
    builder: &mut DiGraphBuilder,
) {
    for (idx, f) in fields.iter().enumerate() {
        if f.value.is_some() {
            continue;
        }
        let site = PunSite::RecordField(eid, u32::try_from(idx).unwrap_or(u32::MAX));
        if let Some(Some(did)) = ctx.typed.selected_pun_entry(site) {
            add_edge_if_known(ctx.def_to_idx, from, did, builder);
        } else if let Some(&did) = ctx.def_by_name.get(&f.name) {
            add_edge_if_known(ctx.def_to_idx, from, did, builder);
        }
    }
}

fn push_live_children<D: DeadBranchOracle>(
    ast: &AstArena,
    dead: &D,
    expr: &Expr,
    stack: &mut Vec<ExprId>,
) {
    match expr {
        Expr::Unary { operand, .. }
        | Expr::Is { expr: operand, .. }
        | Expr::Field {
            receiver: operand, ..
        }
        | Expr::SafeField {
            receiver: operand, ..
        }
        | Expr::ReadFacet {
            receiver: operand, ..
        }
        | Expr::WithFacet { base: operand, .. }
        | Expr::Annotated { expr: operand, .. }
        | Expr::Loop { body: operand, .. }
        | Expr::Lambda { body: operand, .. } => stack.push(*operand),
        Expr::Binary { op, lhs, rhs } => {
            stack.push(*lhs);
            if !matches!(op, BinOp::And | BinOp::Or) || !dead.is_dead(*rhs) {
                stack.push(*rhs);
            }
        }
        Expr::InfixCall { lhs, rhs, .. } => {
            stack.push(*lhs);
            stack.push(*rhs);
        }
        Expr::Range { start, end, .. } => {
            stack.push(*start);
            if let Some(e) = end {
                stack.push(*e);
            }
        }
        Expr::If {
            cond,
            then_branch,
            else_branch,
        } => push_if_children(dead, *cond, *then_branch, *else_branch, stack),
        Expr::Match { scrutinee, arms } => push_match_children(dead, *scrutinee, arms, stack),
        Expr::Else { expr: base, arms } => {
            stack.push(*base);
            stack.extend(
                arms.iter()
                    .filter(|a| !dead.is_dead(a.body))
                    .map(|a| a.body),
            );
        }
        Expr::Call { callee, args } => {
            stack.push(*callee);
            stack.extend(args.iter().filter_map(|a| a.value));
        }
        Expr::MethodCall { receiver, args, .. } | Expr::MutMethodCall { receiver, args, .. } => {
            stack.push(*receiver);
            stack.extend(args.iter().filter_map(|a| a.value));
        }
        Expr::Index { receiver, index } => {
            stack.push(*receiver);
            stack.push(*index);
        }
        Expr::Block { stmts, tail } => push_block_children(ast, stmts, *tail, stack),
        other => push_live_composite(dead, other, stack),
    }
}

fn push_live_composite<D: DeadBranchOracle>(dead: &D, expr: &Expr, stack: &mut Vec<ExprId>) {
    match expr {
        Expr::With { base, updates } => {
            stack.push(*base);
            stack.extend(updates.iter().map(|u| u.value));
        }
        Expr::For { gens, guard, body } => {
            stack.extend(gens.iter().map(|g| g.iter));
            if let Some(g) = guard {
                stack.push(*g);
            }
            stack.push(*body);
        }
        Expr::Tuple(xs) | Expr::Array(xs) => stack.extend(xs.iter().copied()),
        Expr::ParBool { operands, .. } => {
            stack.extend(operands.iter().copied().filter(|e| !dead.is_dead(*e)));
        }
        Expr::Display(DisplayExpr::Set(xs)) => stack.extend(xs.iter().copied()),
        Expr::Display(DisplayExpr::Map(pairs)) => {
            for (k, v) in pairs {
                stack.push(*k);
                stack.push(*v);
            }
        }
        Expr::Record(fields) => stack.extend(fields.iter().filter_map(|f| f.value)),
        Expr::StringInterp { parts, .. } => {
            for p in parts {
                if let StringPart::Hole(h) = p {
                    stack.push(*h);
                }
            }
        }
        _ => {}
    }
}

fn push_if_children<D: DeadBranchOracle>(
    dead: &D,
    cond: ExprId,
    then_branch: ExprId,
    else_branch: Option<ExprId>,
    stack: &mut Vec<ExprId>,
) {
    stack.push(cond);
    if !dead.is_dead(then_branch) {
        stack.push(then_branch);
    }
    if let Some(eb) = else_branch
        && !dead.is_dead(eb)
    {
        stack.push(eb);
    }
}

fn push_match_children<D: DeadBranchOracle>(
    dead: &D,
    scrutinee: ExprId,
    arms: &[zed_syntax::ast::MatchArm],
    stack: &mut Vec<ExprId>,
) {
    stack.push(scrutinee);
    for a in arms {
        if !dead.is_dead(a.body) {
            if let Some(g) = a.guard
                && !dead.is_dead(g)
            {
                stack.push(g);
            }
            stack.push(a.body);
        }
    }
}

fn push_index_keys(keys: &[IndexKey], stack: &mut Vec<ExprId>) {
    for k in keys {
        match k {
            IndexKey::Bound { iter, .. } => stack.push(*iter),
            IndexKey::Expr { expr, .. } => stack.push(*expr),
        }
    }
}

fn push_block_children(
    ast: &AstArena,
    stmts: &[StmtId],
    tail: Option<ExprId>,
    stack: &mut Vec<ExprId>,
) {
    for &sid in stmts {
        match ast.stmt(sid) {
            Some(
                Stmt::Bind { value, .. }
                | Stmt::Expr(value)
                | Stmt::While(value)
                | Stmt::Until(value),
            ) => stack.push(*value),
            Some(Stmt::Return(exprs)) => stack.extend(exprs.iter().copied()),
            Some(Stmt::Push { target, value }) => {
                stack.push(*value);
                stack.extend(target.keys.iter().copied());
            }
            Some(Stmt::Initial { target, value, .. }) => {
                stack.push(*value);
                match target {
                    InitTarget::FrameBoundary { keys, .. } | InitTarget::Indexed { keys, .. } => {
                        push_index_keys(keys, stack);
                    }
                    InitTarget::Typed { .. } | InitTarget::Names(_) => {}
                }
            }
            Some(Stmt::IndexedDef {
                keys,
                value,
                boundaries,
                ..
            }) => {
                push_index_keys(keys, stack);
                stack.push(*value);
                for b in boundaries {
                    push_index_keys(&b.keys, stack);
                    stack.push(b.value);
                }
            }
            Some(Stmt::Decl(raw_did)) => {
                let mut did = *raw_did;
                while let Some(Decl::Annotated { decl, .. }) = ast.decl(did) {
                    did = *decl;
                }
                match ast.decl(did) {
                    Some(Decl::Bind { value, .. } | Decl::Expr(value)) => stack.push(*value),
                    Some(Decl::Push { target, value }) => {
                        stack.push(*value);
                        stack.extend(target.keys.iter().copied());
                    }
                    Some(Decl::IndexedDef {
                        keys,
                        value,
                        boundaries,
                        ..
                    }) => {
                        push_index_keys(keys, stack);
                        stack.push(*value);
                        for b in boundaries {
                            push_index_keys(&b.keys, stack);
                            stack.push(b.value);
                        }
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
    if let Some(t) = tail {
        stack.push(t);
    }
}
