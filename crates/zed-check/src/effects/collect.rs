//! Phase 0 of external-effect inference: single iterative AST walk collecting
//! callable definitions, lambdas, callable aliases, `@foreign` annotations,
//! scoped `PortSpec` bindings, and port-struct vs pure-struct declarations.

#![forbid(unsafe_code)]

use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, Decl, DeclId, Expr, ExprId, Stmt, StmtId, TypeId as AstTypeId,
};

use super::direct::{
    classify_ast_type_is_port_struct, extract_bound_port_direction, foreign_annot_effects,
};
use super::facts::{extract_annot_facts, extract_expr_with_facet_facts, extract_type_facts};
use super::graph::{EffNodeKey, GraphBuild};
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
    let foreign_eff = foreign_annot_effects(gb.ast, &annots, gb.interner);
    let (annot_facts, is_sanitizer) =
        extract_annot_facts(gb.ast, &annots, gb.interner, foreign_eff);
    match decl {
        Decl::Function { params, body, .. } | Decl::Method { params, body, .. } => {
            let method_name = match decl {
                Decl::Method { name, .. } => Some(*name),
                _ => None,
            };
            if let Some(def_id) = gb.resolved.decl_def(decl_id) {
                let nid = gb.intern_node(EffNodeKey::Def(def_id), Some(*body));
                gb.register_params(nid, params, method_name.is_some());
                gb.nodes[nid as usize].direct |= foreign_eff;
                gb.nodes[nid as usize]
                    .direct_facts
                    .join_in_place(&annot_facts);
                gb.nodes[nid as usize].is_sanitizer |= is_sanitizer;
                if let Some(mname) = method_name {
                    gb.method_defs_by_name.entry(mname).or_default().push(nid);
                }
            }
            for p in params {
                if let Some(d) = p.default {
                    expr_work.push(d);
                }
            }
            expr_work.push(*body);
        }
        Decl::Signature { .. } => {
            if let Some(def_id) = gb.resolved.decl_def(decl_id) {
                let nid = gb.intern_node(EffNodeKey::Def(def_id), None);
                gb.nodes[nid as usize].direct |= foreign_eff;
                gb.nodes[nid as usize]
                    .direct_facts
                    .join_in_place(&annot_facts);
                gb.nodes[nid as usize].is_sanitizer |= is_sanitizer;
            }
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
    if let Some(dir) = extract_bound_port_direction(gb.ast, value, sym, gb.interner) {
        gb.port_dirs.insert(def_id, dir);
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
        | Stmt::IndexedDef { value, .. } => expr_work.push(*value),
        Stmt::Push { target, value } => {
            expr_work.push(*value);
            expr_work.extend(target.keys.iter().copied());
        }
        Stmt::Return(vs) => expr_work.extend(vs.iter().copied()),
        Stmt::Decl(did) => decl_work.push(*did),
        Stmt::Break | Stmt::Error => {}
    }
}
