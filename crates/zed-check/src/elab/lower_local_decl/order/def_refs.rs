//! Shared intra-block expression def-reference traversal, omitted-default
//! dependency expansion, and Tarjan SCC builder for ZIR and Kernel block ordering.

use std::collections::VecDeque;

use zed_ds::{DiGraphBuilder, NodeId as DsNodeId, tarjan_scc};
use zed_hash::FastHashSet;
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, CallArg, Decl, Expr, ExprId, Param, Stmt, StmtId};

use crate::cone_walk::walk_expr_preorder;
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer};
use crate::elab::{ArgSource, match_call_args, unwrap_annotated};
use crate::env::TypedUnit;
use crate::infer_step::PunSite;

pub(super) const MSG_MUTUAL_LOCAL: &str = "mutually recursive local function";
pub(super) const MSG_STMT_FN_CYCLE: &str =
    "local function used before its captured binding is defined";

pub(super) fn build_sibling_sccs(count: usize, edges: &[Vec<usize>]) -> zed_ds::SccResult {
    let mut gb = DiGraphBuilder::with_nodes(count);
    for (src, dsts) in edges.iter().enumerate() {
        let s = DsNodeId(u32::try_from(src).unwrap_or(u32::MAX));
        for &dst in dsts {
            gb.add_edge(s, DsNodeId(u32::try_from(dst).unwrap_or(u32::MAX)));
        }
    }
    tarjan_scc(&gb.build())
}

pub(super) fn has_unregistered_local_fn(ctx: &ZirLowerer<'_>, work: &[LowerStep]) -> bool {
    for step in work.iter().rev() {
        let LowerStep::ExecStmt(sid) = *step else {
            break;
        };
        if let Some(Stmt::Decl(raw)) = ctx.ast.stmt(sid) {
            let did = unwrap_annotated(ctx.ast, *raw);
            if matches!(ctx.ast.decl(did), Some(Decl::Function { .. }))
                && ctx.resolved.decl_def(did).is_some_and(|d| {
                    !ctx.func_meta.contains_key(&d) && !ctx.local_fn_params.contains_key(&d)
                })
            {
                return true;
            }
        }
    }
    false
}

pub(super) fn propagate_capturing_flags(capturing: &mut [bool], rev_edges: &[Vec<usize>]) {
    let mut queue: VecDeque<usize> = capturing
        .iter()
        .enumerate()
        .filter_map(|(i, &c)| c.then_some(i))
        .collect();
    while let Some(j) = queue.pop_front() {
        for &caller in &rev_edges[j] {
            if !capturing[caller] {
                capturing[caller] = true;
                queue.push_back(caller);
            }
        }
    }
}

pub(super) fn collect_bind_defs(
    ctx: &ZirLowerer<'_>,
    targets: &[BindTarget],
    span: Span,
    out_defs: &mut Vec<DefId>,
    pending: &mut Vec<(SymId, DefId)>,
) {
    for target in targets {
        if let BindTarget::Name(sym) = *target
            && let Some(&d) = ctx.binder_defs.get(&(sym, span))
        {
            out_defs.push(d);
            pending.push((sym, d));
        }
    }
}

pub(super) fn stmt_rhs_expr(ast: &AstArena, sid: StmtId) -> Option<ExprId> {
    match ast.stmt(sid)? {
        Stmt::Bind { value, .. } | Stmt::Expr(value) | Stmt::Push { value, .. } => Some(*value),
        Stmt::Decl(raw) => match ast.decl(unwrap_annotated(ast, *raw))? {
            Decl::Bind { value, .. } | Decl::Expr(value) | Decl::Push { value, .. } => Some(*value),
            _ => None,
        },
        _ => None,
    }
}

pub(in crate::elab::lower_local_decl) fn visit_expr_def_refs(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    root: ExprId,
    on_def: &mut dyn FnMut(DefId) -> bool,
) {
    let mut stop = false;
    walk_expr_preorder(ast, root, |eid| {
        if stop {
            return false;
        }
        let mut emit = |d: DefId| {
            if !stop && !on_def(d) {
                stop = true;
            }
        };
        if let Some(Resolution::Single(d)) = resolved.expr_resolution(eid) {
            emit(*d);
        }
        if let Some(d) = typed.selected_call(eid) {
            emit(d);
        }
        if let Some(hs) = typed.interp_holes(eid) {
            for h in hs {
                if let Some(d) = h.callee {
                    emit(d);
                }
            }
        }
        visit_expr_pun_defs(ast, typed, eid, &mut emit);
        !stop
    });
}

/// Collects all [`DefId`]s referenced by `root`, transitively following ONLY
/// parameter default expressions actually omitted at call/interpolation sites.
pub(super) fn collect_expr_def_refs_with_defaults<'a>(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    root: ExprId,
    lookup_params: &dyn Fn(DefId) -> Option<&'a [Param]>,
    out: &mut FastHashSet<DefId>,
) {
    let mut work = vec![root];
    let mut seen_defaults = FastHashSet::default();
    while let Some(cur_root) = work.pop() {
        walk_expr_preorder(ast, cur_root, |eid| {
            if let Some(Resolution::Single(d)) = resolved.expr_resolution(eid) {
                out.insert(*d);
            }
            if let Some(d) = typed.selected_call(eid) {
                out.insert(d);
                queue_omitted_call_defaults(
                    ast,
                    eid,
                    d,
                    lookup_params,
                    &mut seen_defaults,
                    &mut work,
                );
            }
            if let Some(hs) = typed.interp_holes(eid) {
                for h in hs {
                    if let Some(d) = h.callee {
                        out.insert(d);
                        if let Some(params) = lookup_params(d) {
                            for de in params.iter().skip(1).filter_map(|p| p.default) {
                                if seen_defaults.insert(de) {
                                    work.push(de);
                                }
                            }
                        }
                    }
                }
            }
            visit_expr_pun_defs(ast, typed, eid, &mut |d| {
                out.insert(d);
            });
            true
        });
    }
}

fn visit_expr_pun_defs(
    ast: &AstArena,
    typed: &TypedUnit,
    eid: ExprId,
    on_def: &mut dyn FnMut(DefId),
) {
    match ast.expr(eid) {
        Some(Expr::Call { args, .. } | Expr::MethodCall { args, .. }) => {
            for (idx, a) in args.iter().enumerate() {
                if a.value.is_none()
                    && let Some(d) = typed
                        .selected_pun_entry(PunSite::CallArg(
                            eid,
                            u32::try_from(idx).unwrap_or(u32::MAX),
                        ))
                        .flatten()
                {
                    on_def(d);
                }
            }
        }
        Some(Expr::Record(fields)) => {
            for (idx, f) in fields.iter().enumerate() {
                if f.value.is_none()
                    && let Some(d) = typed
                        .selected_pun_entry(PunSite::RecordField(
                            eid,
                            u32::try_from(idx).unwrap_or(u32::MAX),
                        ))
                        .flatten()
                {
                    on_def(d);
                }
            }
        }
        _ => {}
    }
}

fn queue_omitted_call_defaults<'a>(
    ast: &AstArena,
    call_eid: ExprId,
    callee: DefId,
    lookup_params: &dyn Fn(DefId) -> Option<&'a [Param]>,
    seen_defaults: &mut FastHashSet<ExprId>,
    work: &mut Vec<ExprId>,
) {
    let Some(params) = lookup_params(callee) else {
        return;
    };
    if !params.iter().any(|p| p.default.is_some()) {
        return;
    }
    if matches!(ast.expr(call_eid), Some(Expr::InfixCall { .. })) {
        for de in params.iter().skip(2).filter_map(|p| p.default) {
            if seen_defaults.insert(de) {
                work.push(de);
            }
        }
        return;
    }
    let (receiver, args): (Option<ExprId>, &[CallArg]) = match ast.expr(call_eid) {
        Some(Expr::Call { args, .. }) => (None, args.as_slice()),
        Some(Expr::MethodCall { receiver, args, .. }) => (Some(*receiver), args.as_slice()),
        Some(Expr::Field { receiver, .. }) => (Some(*receiver), &[]),
        _ => return,
    };
    for src in match_call_args(params, false, receiver, args) {
        if let ArgSource::Default(de) = src
            && seen_defaults.insert(de)
        {
            work.push(de);
        }
    }
}
