//! Phase C of external-effect inference: strictly `O(|AST|)` iterative
//! post-order annotation populating [`EffectTable`] for every expression,
//! callable definition, value binding, and lambda body.

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_syntax::ast::{CallArg, Decl, DeclId, Expr, ExprId, Stmt, StmtId};

use super::direct::{
    builtin_call_effects, direct_facet_read_effects, direct_field_read_effects,
    direct_method_effects, direct_name_or_index_read_effects, is_builtin_or_unresolved_callee,
    is_primed_loop_push, is_pure_hof_combinator,
};
use super::graph::{EffNodeKey, GraphBuild};
use super::walk::{
    push_all_expr_children_for_annotation, push_decl_roots_for_annotation, push_non_block_children,
};
use super::{EffectTable, ExternalEffects};

struct AnnotScratch {
    targets: Vec<u32>,
    arg_targets: Vec<u32>,
    kids: Vec<ExprId>,
}

impl AnnotScratch {
    fn new() -> Self {
        Self {
            targets: Vec::new(),
            arg_targets: Vec::new(),
            kids: Vec::new(),
        }
    }
}

pub(super) fn annotate_all_expr_effects(
    gb: &GraphBuild<'_>,
    called_params: &FastHashSet<(u32, usize)>,
    node_effs: &[ExternalEffects],
    top_decls: &[DeclId],
) -> EffectTable {
    let mut table = EffectTable::new();
    for (nid, meta) in gb.nodes.iter().enumerate() {
        let eff = node_effs[nid];
        match meta.key {
            EffNodeKey::Def(d) => {
                let _ = table.def_effects.insert(d, eff);
            }
            EffNodeKey::Lambda(e) => {
                let _ = table.lambda_effects.insert(e.0, eff);
            }
        }
    }
    let mut roots = Vec::new();
    for &did in top_decls {
        push_decl_roots_for_annotation(gb.ast, did, &mut roots);
    }
    let mut stack: Vec<(ExprId, bool)> = roots.into_iter().map(|e| (e, false)).collect();
    let mut scratch = AnnotScratch::new();
    while let Some((eid, expanded)) = stack.pop() {
        if !expanded {
            if table.expr_effects.contains_key(eid.0) {
                continue;
            }
            stack.push((eid, true));
            push_all_expr_children_for_annotation(gb.ast, eid, &mut stack, &mut scratch.kids);
            continue;
        }
        let eff =
            compute_single_expr_effect(gb, eid, called_params, node_effs, &table, &mut scratch);
        let _ = table.expr_effects.insert(eid.0, eff);
    }
    for &(def_id, rhs) in &gb.value_binds {
        let eff = table.expr_effects(rhs);
        let _ = table.def_effects.insert(def_id, eff);
    }
    table
}

fn compute_single_expr_effect(
    gb: &GraphBuild<'_>,
    eid: ExprId,
    called_params: &FastHashSet<(u32, usize)>,
    node_effs: &[ExternalEffects],
    table: &EffectTable,
    scratch: &mut AnnotScratch,
) -> ExternalEffects {
    let Some(expr) = gb.ast.expr(eid) else {
        return ExternalEffects::PURE;
    };
    if matches!(expr, Expr::Lambda { .. }) {
        // Creating a closure value does not execute its body; callable effect lives in `lambda_effects`.
        return ExternalEffects::PURE;
    }
    let mut eff = direct_expr_effect(gb, eid);
    match expr {
        Expr::Block { stmts, tail } => {
            if let Some(t) = tail {
                eff |= table.expr_effects(*t);
            }
            for &sid in stmts {
                eff |= stmt_eval_effect(gb, sid, table);
            }
        }
        Expr::Call { .. }
        | Expr::MethodCall { .. }
        | Expr::MutMethodCall { .. }
        | Expr::InfixCall { .. } => {
            eff |= call_expr_effect(gb, eid, expr, called_params, node_effs, table, scratch);
        }
        _ => {
            scratch.kids.clear();
            push_non_block_children(expr, &mut scratch.kids);
            for &k in &scratch.kids {
                eff |= table.expr_effects(k);
            }
        }
    }
    eff
}

fn call_expr_effect(
    gb: &GraphBuild<'_>,
    eid: ExprId,
    expr: &Expr,
    called_params: &FastHashSet<(u32, usize)>,
    node_effs: &[ExternalEffects],
    table: &EffectTable,
    scratch: &mut AnnotScratch,
) -> ExternalEffects {
    let mut eff = ExternalEffects::PURE;
    match expr {
        Expr::Call { callee, args } => {
            eff |= table.expr_effects(*callee);
            eff |= args_eval_effect(args, table);
            scratch.targets.clear();
            gb.resolve_call_callees(eid, Some(*callee), &mut scratch.targets);
            for &t in &scratch.targets {
                eff |= node_effs[t as usize];
            }
            let is_hof = is_hof_call_expr(gb, *callee);
            eff |= callback_args_effect(gb, args, 0, is_hof, called_params, node_effs, scratch);
        }
        Expr::MethodCall {
            receiver,
            method,
            args,
        }
        | Expr::MutMethodCall {
            receiver,
            method,
            args,
        } => {
            eff |= table.expr_effects(*receiver);
            eff |= args_eval_effect(args, table);
            scratch.targets.clear();
            gb.resolve_method_callees(eid, *method, &mut scratch.targets);
            for &t in &scratch.targets {
                eff |= node_effs[t as usize];
            }
            let is_hof = gb
                .interner
                .resolve(*method)
                .is_some_and(is_pure_hof_combinator);
            eff |= callback_args_effect(gb, args, 1, is_hof, called_params, node_effs, scratch);
        }
        Expr::InfixCall { lhs, rhs, .. } => {
            eff |= table.expr_effects(*lhs) | table.expr_effects(*rhs);
            scratch.targets.clear();
            gb.resolve_call_callees(eid, None, &mut scratch.targets);
            for &t in &scratch.targets {
                eff |= node_effs[t as usize];
            }
        }
        _ => {}
    }
    eff
}

fn args_eval_effect(args: &[CallArg], table: &EffectTable) -> ExternalEffects {
    let mut eff = ExternalEffects::PURE;
    for arg in args {
        if let Some(v) = arg.value {
            eff |= table.expr_effects(v);
        }
    }
    eff
}

fn callback_args_effect(
    gb: &GraphBuild<'_>,
    args: &[CallArg],
    pos_offset: usize,
    is_hof: bool,
    called_params: &FastHashSet<(u32, usize)>,
    node_effs: &[ExternalEffects],
    scratch: &mut AnnotScratch,
) -> ExternalEffects {
    let mut eff = ExternalEffects::PURE;
    for (pos, arg) in args.iter().enumerate() {
        let Some(val) = arg.value else {
            continue;
        };
        let invokes = is_hof
            || scratch.targets.iter().any(|&cn| {
                let pidx = gb.match_arg_param_idx(cn, arg, pos + pos_offset);
                called_params.contains(&(cn, pidx))
            });
        if !invokes {
            continue;
        }
        scratch.arg_targets.clear();
        gb.resolve_callable_targets(val, &mut scratch.arg_targets);
        for &at in &scratch.arg_targets {
            eff |= node_effs[at as usize];
        }
    }
    eff
}

fn stmt_eval_effect(gb: &GraphBuild<'_>, sid: StmtId, table: &EffectTable) -> ExternalEffects {
    let Some(stmt) = gb.ast.stmt(sid) else {
        return ExternalEffects::PURE;
    };
    match stmt {
        Stmt::Bind { value, .. }
        | Stmt::Initial { value, .. }
        | Stmt::While(value)
        | Stmt::Until(value)
        | Stmt::Expr(value)
        | Stmt::IndexedDef { value, .. } => table.expr_effects(*value),
        Stmt::Push { target, value } => {
            let mut eff = if is_primed_loop_push(target, gb.interner) {
                ExternalEffects::PURE
            } else {
                ExternalEffects::WRITES
            };
            eff |= table.expr_effects(*value);
            for &k in &target.keys {
                eff |= table.expr_effects(k);
            }
            eff
        }
        Stmt::Return(vs) => vs
            .iter()
            .fold(ExternalEffects::PURE, |acc, &e| acc | table.expr_effects(e)),
        Stmt::Decl(did) => local_decl_eval_effect(gb, *did, table),
        Stmt::Break | Stmt::Error => ExternalEffects::PURE,
    }
}

fn local_decl_eval_effect(
    gb: &GraphBuild<'_>,
    mut did: DeclId,
    table: &EffectTable,
) -> ExternalEffects {
    while let Some(Decl::Annotated { decl, .. }) = gb.ast.decl(did) {
        did = *decl;
    }
    match gb.ast.decl(did) {
        Some(Decl::Bind { value, .. } | Decl::Expr(value) | Decl::IndexedDef { value, .. }) => {
            table.expr_effects(*value)
        }
        Some(Decl::Push { target, value }) => {
            let mut eff = if is_primed_loop_push(target, gb.interner) {
                ExternalEffects::PURE
            } else {
                ExternalEffects::WRITES
            };
            eff |= table.expr_effects(*value);
            for &k in &target.keys {
                eff |= table.expr_effects(k);
            }
            eff
        }
        _ => ExternalEffects::PURE,
    }
}

pub(super) fn direct_expr_effect(gb: &GraphBuild<'_>, eid: ExprId) -> ExternalEffects {
    let Some(expr) = gb.ast.expr(eid) else {
        return ExternalEffects::PURE;
    };
    match expr {
        Expr::Call { callee, .. } => {
            if let Some(Expr::Name(sym)) = gb.ast.expr(*callee)
                && is_builtin_or_unresolved_callee(gb.resolved, *callee)
                && let Some(name) = gb.interner.resolve(*sym)
            {
                return builtin_call_effects(name);
            }
            ExternalEffects::PURE
        }
        Expr::MethodCall {
            receiver, method, ..
        }
        | Expr::MutMethodCall {
            receiver, method, ..
        } => direct_method_effects(gb, *receiver, *method),
        Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
            direct_field_read_effects(gb, *receiver, *field)
        }
        Expr::ReadFacet { receiver, facet } => direct_facet_read_effects(gb, *receiver, *facet),
        Expr::Name(_) | Expr::Index { .. } => direct_name_or_index_read_effects(gb, eid),
        _ => ExternalEffects::PURE,
    }
}

pub(super) fn is_hof_call_expr(gb: &GraphBuild<'_>, callee: ExprId) -> bool {
    let Some(Expr::Name(sym)) = gb.ast.expr(callee) else {
        return false;
    };
    is_builtin_or_unresolved_callee(gb.resolved, callee)
        && gb
            .interner
            .resolve(*sym)
            .is_some_and(is_pure_hof_combinator)
}
