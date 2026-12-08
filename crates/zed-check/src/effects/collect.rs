//! Phase 0 of external-effect inference: single iterative AST walk collecting
//! callable definitions, lambdas, callable aliases, `@foreign` annotations,
//! scoped `PortSpec` bindings, and port-struct vs pure-struct declarations.

#![forbid(unsafe_code)]

use zed_ds::{DiGraphBuilder, NodeId as DsNodeId};
use zed_hash::FastHashSet;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, CallArg, Decl, DeclId, Expr, ExprId, Stmt, StmtId, TypeId as AstTypeId,
};

use super::ExternalEffects;
use super::annotate::is_hof_call_expr;
use super::direct::{
    classify_ast_type_is_port_struct, extract_bound_port_direction, is_pure_hof_combinator,
};
use super::facts::{
    FactSummary, extract_annot_facts, extract_expr_with_facet_facts, extract_type_facts,
};
use super::graph::{EffNodeKey, GraphBuild};
use super::port_policy::{
    PortCommuteFacet, classify_foreign_annots, extract_expr_port_policy, extract_type_port_policy,
    is_clock_name,
};
use super::walk::push_non_block_children;

pub(super) fn collect_nodes_and_ports(gb: &mut GraphBuild<'_>, top_decls: &[DeclId]) {
    let mut decl_work: Vec<DeclId> = top_decls.iter().rev().copied().collect();
    let mut expr_work: Vec<ExprId> = Vec::new();
    while !decl_work.is_empty() || !expr_work.is_empty() {
        while let Some(raw_decl) = decl_work.pop() {
            collect_decl_node(gb, raw_decl, &mut expr_work);
        }
        while let Some(eid) = expr_work.pop() {
            collect_expr_nodes(gb, eid, &mut decl_work, &mut expr_work);
        }
    }
}

fn collect_decl_node(gb: &mut GraphBuild<'_>, mut decl_id: DeclId, expr_work: &mut Vec<ExprId>) {
    let mut annots = Vec::new();
    while let Some(Decl::Annotated { annots: a, decl }) = gb.ast.decl(decl_id) {
        annots.extend(a.iter().cloned());
        decl_id = *decl;
    }
    let Some(decl) = gb.ast.decl(decl_id) else {
        return;
    };
    let decl_name = match decl {
        Decl::Function { name, .. } | Decl::Method { name, .. } | Decl::Signature { name, .. } => {
            Some(*name)
        }
        _ => None,
    };
    let (foreign_detail, foreign_commute) =
        classify_foreign_annots(gb.ast, &annots, decl_name, gb.interner);
    let (annot_facts, is_sanitizer) =
        extract_annot_facts(gb.ast, &annots, gb.interner, foreign_detail);
    match decl {
        Decl::Function { params, body, .. } | Decl::Method { params, body, .. } => {
            let method_name = match decl {
                Decl::Method { name, .. } => Some(*name),
                _ => None,
            };
            register_callable_node(
                gb,
                decl_id,
                Some((params, *body, method_name)),
                foreign_detail.effects,
                &annot_facts,
                is_sanitizer,
                foreign_commute,
            );
            for p in params {
                if let Some(d) = p.default {
                    expr_work.push(d);
                }
            }
            expr_work.push(*body);
        }
        Decl::Signature { .. } => {
            register_callable_node(
                gb,
                decl_id,
                None,
                foreign_detail.effects,
                &annot_facts,
                is_sanitizer,
                foreign_commute,
            );
        }
        Decl::Bind {
            targets, ty, value, ..
        } => {
            let decl_def = gb.resolved.decl_def(decl_id);
            if let Some(d) = decl_def
                && !annot_facts.is_empty()
            {
                gb.def_var_facts
                    .entry(d)
                    .or_default()
                    .join_in_place(&annot_facts);
            }
            record_bind_port_or_alias(
                gb,
                targets,
                *ty,
                *value,
                decl_def,
                gb.ast.decl_span(decl_id),
            );
            expr_work.push(*value);
        }
        Decl::Expr(e) | Decl::Push { value: e, .. } | Decl::IndexedDef { value: e, .. } => {
            expr_work.push(*e);
        }
        _ => {}
    }
}

fn register_callable_node(
    gb: &mut GraphBuild<'_>,
    decl_id: DeclId,
    fn_info: Option<(&[zed_syntax::ast::Param], ExprId, Option<zed_intern::SymId>)>,
    direct_eff: ExternalEffects,
    annot_facts: &FactSummary,
    is_sanitizer: bool,
    foreign_commute: PortCommuteFacet,
) {
    let Some(def_id) = gb.resolved.decl_def(decl_id) else {
        return;
    };
    let nid = gb.intern_node(EffNodeKey::Def(def_id), fn_info.map(|(_, b, _)| b));
    if let Some((params, _, method_name)) = fn_info {
        gb.register_params(nid, params, method_name.is_some());
        if let Some(mname) = method_name {
            gb.method_defs_by_name.entry(mname).or_default().push(nid);
        }
    }
    gb.nodes[nid as usize].direct |= direct_eff;
    gb.nodes[nid as usize]
        .direct_facts
        .join_in_place(annot_facts);
    gb.nodes[nid as usize].is_sanitizer |= is_sanitizer;
    if foreign_commute != PortCommuteFacet::None {
        gb.port_commutes.insert(def_id, foreign_commute);
    }
}

fn record_bind_port_or_alias(
    gb: &mut GraphBuild<'_>,
    targets: &[BindTarget],
    ty: Option<AstTypeId>,
    value: ExprId,
    decl_def: Option<DefId>,
    stmt_span: Option<Span>,
) {
    let Some(BindTarget::Name(sym)) = targets.first().copied() else {
        return;
    };
    let def_id = decl_def.or_else(|| stmt_span.and_then(|sp| gb.env.binder_def(sym, sp)));
    let Some(def_id) = def_id else {
        return;
    };
    let name_is_clock = gb.interner.resolve(sym).is_some_and(is_clock_name);
    if let Some(dir) = extract_bound_port_direction(gb.ast, value, sym, gb.interner) {
        gb.port_dirs.insert(def_id, dir);
    }
    let (expr_oi, expr_comm, expr_clock) = extract_expr_port_policy(gb.ast, value, gb.interner);
    let (ty_oi, ty_comm, ty_clock) = ty.map_or((false, PortCommuteFacet::None, false), |tid| {
        extract_type_port_policy(gb.ast, tid, gb.interner)
    });
    if (expr_oi || ty_oi) && !name_is_clock && !expr_clock && !ty_clock {
        gb.order_independent_ports.insert(def_id);
    }
    let comm = if expr_comm != PortCommuteFacet::None {
        expr_comm
    } else {
        ty_comm
    };
    if comm != PortCommuteFacet::None {
        gb.port_commutes.insert(def_id, comm);
        gb.port_commutes_by_name.insert(sym, comm);
    }
    if targets.len() != 1 {
        return;
    }
    if let Some(ty_id) = ty {
        let tf = extract_type_facts(gb.ast, ty_id, gb.interner);
        if !tf.is_empty() {
            gb.def_var_facts
                .entry(def_id)
                .or_default()
                .join_in_place(&tf);
        }
        match classify_ast_type_is_port_struct(gb.ast, ty_id, gb.interner) {
            Some(true) => {
                gb.port_struct_defs.insert(def_id);
            }
            Some(false) => {
                gb.pure_struct_defs.insert(def_id);
            }
            None => {}
        }
    } else if matches!(gb.ast.expr(value), Some(Expr::Record(_))) {
        gb.pure_struct_defs.insert(def_id);
    }
    let wf = extract_expr_with_facet_facts(gb.ast, value, gb.interner);
    if !wf.is_empty() {
        gb.def_var_facts
            .entry(def_id)
            .or_default()
            .join_in_place(&wf);
    }
    if is_callable_alias_rhs(gb.ast, gb.resolved, value) {
        let nid = gb.intern_node(EffNodeKey::Def(def_id), Some(value));
        gb.nodes[nid as usize].is_callable_alias = true;
    } else if decl_def.is_some() {
        gb.value_binds.push((def_id, value));
    }
}

fn is_callable_alias_rhs(ast: &AstArena, resolved: &ResolvedUnit, value: ExprId) -> bool {
    if matches!(ast.expr(value), Some(Expr::Lambda { .. })) {
        return true;
    }
    matches!(
        resolved.expr_resolution(value),
        Some(Resolution::Single(_) | Resolution::Overload(_))
    ) && matches!(ast.expr(value), Some(Expr::Name(_)))
}

fn collect_expr_nodes(
    gb: &mut GraphBuild<'_>,
    eid: ExprId,
    decl_work: &mut Vec<DeclId>,
    expr_work: &mut Vec<ExprId>,
) {
    let Some(expr) = gb.ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Lambda { params, body } => {
            let nid = gb.intern_node(EffNodeKey::Lambda(eid), Some(*body));
            gb.register_params(nid, params, false);
            for p in params {
                if let Some(d) = p.default {
                    expr_work.push(d);
                }
            }
            expr_work.push(*body);
        }
        Expr::Block { stmts, tail } => {
            if let Some(t) = tail {
                expr_work.push(*t);
            }
            for &sid in stmts {
                collect_stmt_nodes(gb, sid, decl_work, expr_work);
            }
        }
        _ => push_non_block_children(expr, expr_work),
    }
}

fn collect_stmt_nodes(
    gb: &mut GraphBuild<'_>,
    sid: StmtId,
    decl_work: &mut Vec<DeclId>,
    expr_work: &mut Vec<ExprId>,
) {
    let Some(stmt) = gb.ast.stmt(sid) else {
        return;
    };
    match stmt {
        Stmt::Bind {
            targets, ty, value, ..
        } => {
            record_bind_port_or_alias(gb, targets, *ty, *value, None, gb.ast.stmt_span(sid));
            expr_work.push(*value);
        }
        Stmt::Initial { value, .. }
        | Stmt::While(value)
        | Stmt::Until(value)
        | Stmt::Expr(value)
        | Stmt::Emit {
            target: None,
            value,
        }
        | Stmt::IndexedDef { value, .. } => expr_work.push(*value),
        Stmt::Push { target, value }
        | Stmt::Emit {
            target: Some(target),
            value,
        } => {
            expr_work.push(*value);
            expr_work.extend(target.keys.iter().copied());
        }
        Stmt::Return(vs) => expr_work.extend(vs.iter().copied()),
        Stmt::Decl(did) => decl_work.push(*did),
        Stmt::Break | Stmt::Error => {}
    }
}

pub(super) fn add_call_effect_edges(
    gb: &GraphBuild<'_>,
    caller: DsNodeId,
    eid: ExprId,
    called_params: &FastHashSet<(u32, usize)>,
    builder: &mut DiGraphBuilder,
    targets: &mut Vec<u32>,
    arg_targets: &mut Vec<u32>,
) {
    let Some(expr) = gb.ast.expr(eid) else {
        return;
    };
    match expr {
        Expr::Call { callee, args } => {
            targets.clear();
            gb.resolve_call_callees(eid, Some(*callee), targets);
            let is_hof = is_hof_call_expr(gb, *callee);
            wire_call_and_callbacks(
                gb,
                caller,
                args,
                0,
                is_hof,
                targets,
                called_params,
                builder,
                arg_targets,
            );
        }
        Expr::MethodCall { method, args, .. } | Expr::MutMethodCall { method, args, .. } => {
            targets.clear();
            gb.resolve_method_callees(eid, *method, targets);
            let is_hof = gb
                .interner
                .resolve(*method)
                .is_some_and(is_pure_hof_combinator);
            wire_call_and_callbacks(
                gb,
                caller,
                args,
                1,
                is_hof,
                targets,
                called_params,
                builder,
                arg_targets,
            );
        }
        Expr::InfixCall { .. } => {
            targets.clear();
            gb.resolve_call_callees(eid, None, targets);
            for &t in targets.iter() {
                builder.add_edge(caller, DsNodeId(t));
            }
        }
        _ => {}
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "call-edge connector threads graph context, caller, args, offset, hof flag, callees, mask, builder, and buffer"
)]
fn wire_call_and_callbacks(
    gb: &GraphBuild<'_>,
    caller: DsNodeId,
    args: &[CallArg],
    pos_offset: usize,
    is_hof: bool,
    callees: &[u32],
    called_params: &FastHashSet<(u32, usize)>,
    builder: &mut DiGraphBuilder,
    arg_targets: &mut Vec<u32>,
) {
    for &t in callees {
        builder.add_edge(caller, DsNodeId(t));
    }
    for (pos, arg) in args.iter().enumerate() {
        let Some(val) = arg.value else {
            continue;
        };
        let invokes_arg = is_hof
            || callees.iter().any(|&cn| {
                let pidx = gb.match_arg_param_idx(cn, arg, pos + pos_offset);
                called_params.contains(&(cn, pidx))
            });
        if !invokes_arg {
            continue;
        }
        arg_targets.clear();
        gb.resolve_callable_targets(val, arg_targets);
        for &at in arg_targets.iter() {
            builder.add_edge(caller, DsNodeId(at));
        }
    }
}
