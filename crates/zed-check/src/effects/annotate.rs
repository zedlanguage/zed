//! Phase C of external-effect and unified fact inference: strictly `O(|AST|)`
//! iterative post-order annotation populating [`EffectTable`] for live
//! expressions, definitions, and lambdas while tracking `pruned_effectful`
//! blocks (`design/05-02 §2.5`).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_syntax::ast::{CallArg, Decl, DeclId, Expr, ExprId, Stmt, StmtId};

use super::direct::{
    builtin_call_effect_detail, direct_facet_read_detail, direct_field_read_detail,
    direct_method_detail, direct_name_or_index_detail, is_builtin_or_unresolved_callee,
    is_primed_loop_push, is_pure_hof_combinator,
};
use super::facts::{FactSummary, direct_expr_facts, stmt_direct_push_grant};
use super::graph::{EffNodeKey, GraphBuild, SolvedNodes};
use super::port_policy::{DirectEffectDetail, PortCommuteFacet, is_builtin_keypath_push_target};
use super::walk::{
    push_all_expr_children_for_annotation, push_decl_roots_for_annotation, push_non_block_children,
};
use super::{EffectTable, ExternalEffects};

struct AnnotScratch {
    targets: Vec<u32>,
    arg_targets: Vec<u32>,
    kids: Vec<ExprId>,
    syn_writes: FastHashSet<ExprId>,
    pruned_effectful: FastHashSet<ExprId>,
}

impl AnnotScratch {
    fn new() -> Self {
        Self {
            targets: Vec::new(),
            arg_targets: Vec::new(),
            kids: Vec::new(),
            syn_writes: FastHashSet::default(),
            pruned_effectful: FastHashSet::default(),
        }
    }
}

#[derive(Default)]
struct ExprEvalOut {
    eff: ExternalEffects,
    facts: FactSummary,
    syn_write: bool,
    pruned_eff: bool,
}

impl ExprEvalOut {
    fn join_child(
        &mut self,
        gb: &GraphBuild<'_>,
        child: ExprId,
        table: &EffectTable,
        scratch: &AnnotScratch,
        parent_dead: bool,
    ) {
        let child_syn = scratch.syn_writes.contains(&child);
        self.syn_write |= child_syn;
        if !parent_dead {
            self.eff |= table.expr_effects(child);
            self.facts.join_in_place(table.expr_fact_summary(child));
            if scratch.pruned_effectful.contains(&child)
                || (gb.dead.is_branch_dead(child) && child_syn)
            {
                self.pruned_eff = true;
            }
        }
    }

    fn join_node(&mut self, solved: &SolvedNodes, nid: usize, parent_dead: bool) {
        let te = solved.effs[nid];
        self.syn_write |= te.writes_external || solved.pruned_writes[nid];
        if !parent_dead {
            self.eff |= te;
            self.facts.join_in_place(&solved.facts[nid]);
            self.pruned_eff |= solved.pruned_writes[nid];
        }
    }
}

pub(super) fn annotate_all_expr_effects(
    gb: &GraphBuild<'_>,
    called_params: &FastHashSet<(u32, usize)>,
    solved: &SolvedNodes,
    top_decls: &[DeclId],
) -> (EffectTable, FastHashSet<ExprId>) {
    let mut table = EffectTable::new();
    for (nid, meta) in gb.nodes.iter().enumerate() {
        let eff = solved.effs[nid];
        let facts = &solved.facts[nid];
        match meta.key {
            EffNodeKey::Def(d) => {
                let _ = table.def_effects.insert(d, eff);
                if !facts.is_empty() {
                    let _ = table.def_facts.insert(d, facts.clone());
                }
            }
            EffNodeKey::Lambda(e) => {
                let _ = table.lambda_effects.insert(e.0, eff);
                if !facts.is_empty() {
                    let _ = table.lambda_facts.insert(e.0, facts.clone());
                }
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
        let out = compute_single_expr(gb, eid, called_params, solved, &table, &mut scratch);
        if out.syn_write {
            scratch.syn_writes.insert(eid);
        }
        if gb.dead.is_branch_dead(eid) {
            let _ = table.expr_effects.insert(eid.0, ExternalEffects::PURE);
            if out.syn_write {
                scratch.pruned_effectful.insert(eid);
            }
        } else {
            let _ = table.expr_effects.insert(eid.0, out.eff);
            if !out.facts.is_empty() {
                let _ = table.expr_facts.insert(eid.0, out.facts);
            }
            if out.pruned_eff {
                scratch.pruned_effectful.insert(eid);
            }
        }
    }
    for &(def_id, rhs) in &gb.value_binds {
        let _ = table.def_effects.insert(def_id, table.expr_effects(rhs));
        let f = table.expr_fact_summary(rhs);
        if !f.is_empty() {
            let _ = table.def_facts.insert(def_id, f.clone());
        }
    }
    (table, scratch.pruned_effectful)
}

fn compute_single_expr(
    gb: &GraphBuild<'_>,
    eid: ExprId,
    called_params: &FastHashSet<(u32, usize)>,
    solved: &SolvedNodes,
    table: &EffectTable,
    scratch: &mut AnnotScratch,
) -> ExprEvalOut {
    let Some(expr) = gb.ast.expr(eid) else {
        return ExprEvalOut::default();
    };
    if matches!(expr, Expr::Lambda { .. }) {
        return ExprEvalOut::default();
    }
    let is_dead = gb.dead.is_branch_dead(eid);
    let mut out = ExprEvalOut::default();
    if is_dead {
        out.syn_write = direct_expr_effect(gb, eid).writes_external;
    } else {
        out.facts = direct_expr_facts(gb, eid);
        out.eff = out.facts.effects;
        out.syn_write = out.eff.writes_external;
    }
    match expr {
        Expr::Block { stmts, tail } => {
            if let Some(t) = tail {
                out.join_child(gb, *t, table, scratch, is_dead);
            }
            for &sid in stmts {
                join_stmt_eval(gb, sid, table, scratch, is_dead, &mut out);
            }
        }
        Expr::Call { .. }
        | Expr::MethodCall { .. }
        | Expr::MutMethodCall { .. }
        | Expr::InfixCall { .. } => {
            eval_call_expr(
                gb,
                eid,
                expr,
                called_params,
                solved,
                table,
                scratch,
                is_dead,
                &mut out,
            );
        }
        _ => {
            scratch.kids.clear();
            push_non_block_children(expr, &mut scratch.kids);
            for idx in 0..scratch.kids.len() {
                let k = scratch.kids[idx];
                out.join_child(gb, k, table, scratch, is_dead);
            }
        }
    }
    out.facts.effects |= out.eff;
    out
}

#[expect(
    clippy::too_many_arguments,
    reason = "call evaluator threads graph context, expr, callee mask, solved nodes, table, scratch, dead flag, and output"
)]
fn eval_call_expr(
    gb: &GraphBuild<'_>,
    eid: ExprId,
    expr: &Expr,
    called_params: &FastHashSet<(u32, usize)>,
    solved: &SolvedNodes,
    table: &EffectTable,
    scratch: &mut AnnotScratch,
    is_dead: bool,
    out: &mut ExprEvalOut,
) {
    let (args, offset, is_hof): (&[CallArg], usize, bool) = match expr {
        Expr::Call { callee, args } => {
            out.join_child(gb, *callee, table, scratch, is_dead);
            scratch.targets.clear();
            gb.resolve_call_callees(eid, Some(*callee), &mut scratch.targets);
            (args.as_slice(), 0, is_hof_call_expr(gb, *callee))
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
            out.join_child(gb, *receiver, table, scratch, is_dead);
            scratch.targets.clear();
            gb.resolve_method_callees(eid, *method, &mut scratch.targets);
            let hof = gb
                .interner
                .resolve(*method)
                .is_some_and(is_pure_hof_combinator);
            (args.as_slice(), 1, hof)
        }
        Expr::InfixCall { lhs, rhs, .. } => {
            out.join_child(gb, *lhs, table, scratch, is_dead);
            out.join_child(gb, *rhs, table, scratch, is_dead);
            scratch.targets.clear();
            gb.resolve_call_callees(eid, None, &mut scratch.targets);
            (&[], 0, false)
        }
        _ => (&[], 0, false),
    };

    for arg in args {
        if let Some(v) = arg.value {
            out.join_child(gb, v, table, scratch, is_dead);
        }
    }
    for &t in &scratch.targets {
        out.join_node(solved, t as usize, is_dead);
    }
    for (pos, arg) in args.iter().enumerate() {
        let Some(val) = arg.value else {
            continue;
        };
        let invokes = is_hof
            || scratch.targets.iter().any(|&cn| {
                let pidx = gb.match_arg_param_idx(cn, arg, pos + offset);
                called_params.contains(&(cn, pidx))
            });
        if !invokes {
            continue;
        }
        scratch.arg_targets.clear();
        gb.resolve_callable_targets(val, &mut scratch.arg_targets);
        for &at in &scratch.arg_targets {
            out.join_node(solved, at as usize, is_dead);
        }
    }
}

fn join_stmt_eval(
    gb: &GraphBuild<'_>,
    sid: StmtId,
    table: &EffectTable,
    scratch: &AnnotScratch,
    parent_dead: bool,
    out: &mut ExprEvalOut,
) {
    let Some(stmt) = gb.ast.stmt(sid) else {
        return;
    };
    match stmt {
        Stmt::Bind { value, .. }
        | Stmt::Initial { value, .. }
        | Stmt::While(value)
        | Stmt::Until(value)
        | Stmt::Expr(value)
        | Stmt::IndexedDef { value, .. } => {
            out.join_child(gb, *value, table, scratch, parent_dead);
        }
        Stmt::Push { target, value }
        | Stmt::Emit {
            target: Some(target),
            value,
        } => {
            record_push_stmt(gb, sid, target, *value, table, scratch, parent_dead, out);
        }
        Stmt::Emit {
            target: None,
            value,
        } => {
            out.eff.writes_external = true;
            out.join_child(gb, *value, table, scratch, parent_dead);
        }
        Stmt::Return(vs) => {
            for &e in vs {
                out.join_child(gb, e, table, scratch, parent_dead);
            }
        }
        Stmt::Decl(did) => join_local_decl_eval(gb, *did, sid, table, scratch, parent_dead, out),
        Stmt::Break | Stmt::Error => {}
    }
}

fn join_local_decl_eval(
    gb: &GraphBuild<'_>,
    mut did: DeclId,
    sid: StmtId,
    table: &EffectTable,
    scratch: &AnnotScratch,
    parent_dead: bool,
    out: &mut ExprEvalOut,
) {
    while let Some(Decl::Annotated { decl, .. }) = gb.ast.decl(did) {
        did = *decl;
    }
    match gb.ast.decl(did) {
        Some(Decl::Bind { value, .. } | Decl::Expr(value) | Decl::IndexedDef { value, .. }) => {
            out.join_child(gb, *value, table, scratch, parent_dead);
        }
        Some(Decl::Push { target, value }) => {
            record_push_stmt(gb, sid, target, *value, table, scratch, parent_dead, out);
        }
        _ => {}
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "push statement evaluator threads graph context, stmt id, target, value, table, scratch, dead flag, and output"
)]
fn record_push_stmt(
    gb: &GraphBuild<'_>,
    sid: StmtId,
    target: &zed_syntax::ast::PushTarget,
    value: ExprId,
    table: &EffectTable,
    scratch: &AnnotScratch,
    parent_dead: bool,
    out: &mut ExprEvalOut,
) {
    if !is_primed_loop_push(target, gb.interner) {
        out.syn_write = true;
        if !parent_dead {
            out.eff |= ExternalEffects::WRITES;
            out.facts.effects |= ExternalEffects::WRITES;
            if !push_target_is_keypath(gb, target) {
                out.facts.writes_non_keypath_external = true;
            }
            if let Some(grant) = stmt_direct_push_grant(gb.ast, sid, gb.interner) {
                out.facts.insert_capability_grant(grant);
            }
        }
    }
    out.join_child(gb, value, table, scratch, parent_dead);
    for &k in &target.keys {
        out.join_child(gb, k, table, scratch, parent_dead);
    }
}

pub(super) fn stmt_push_is_keypath(gb: &GraphBuild<'_>, sid: StmtId) -> bool {
    match gb.ast.stmt(sid) {
        Some(Stmt::Push { target, .. }) => push_target_is_keypath(gb, target),
        Some(&Stmt::Decl(mut did)) => {
            while let Some(Decl::Annotated { decl, .. }) = gb.ast.decl(did) {
                did = *decl;
            }
            matches!(gb.ast.decl(did), Some(Decl::Push { target, .. }) if push_target_is_keypath(gb, target))
        }
        _ => false,
    }
}

pub(super) fn push_target_is_keypath(
    gb: &GraphBuild<'_>,
    target: &zed_syntax::ast::PushTarget,
) -> bool {
    if is_builtin_keypath_push_target(target, gb.interner) {
        return true;
    }
    if target.path.len() == 1
        && target.port.is_none()
        && let Some(&sym) = target.path.first()
        && let Some(&comm) = gb.port_commutes_by_name.get(&sym)
        && matches!(comm, PortCommuteFacet::All | PortCommuteFacet::Keypath)
    {
        return true;
    }
    false
}

pub(super) fn direct_expr_effect(gb: &GraphBuild<'_>, eid: ExprId) -> ExternalEffects {
    direct_expr_effect_detail(gb, eid).effects
}

pub(super) fn direct_expr_effect_detail(gb: &GraphBuild<'_>, eid: ExprId) -> DirectEffectDetail {
    let Some(expr) = gb.ast.expr(eid) else {
        return DirectEffectDetail::PURE;
    };
    match expr {
        Expr::Call { callee, .. } => {
            if let Some(Expr::Name(sym)) = gb.ast.expr(*callee)
                && is_builtin_or_unresolved_callee(gb.resolved, *callee)
                && let Some(name) = gb.interner.resolve(*sym)
            {
                return builtin_call_effect_detail(name);
            }
            DirectEffectDetail::PURE
        }
        Expr::MethodCall {
            receiver, method, ..
        }
        | Expr::MutMethodCall {
            receiver, method, ..
        } => direct_method_detail(gb, *receiver, *method),
        Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
            direct_field_read_detail(gb, *receiver, *field)
        }
        Expr::ReadFacet { receiver, facet } => direct_facet_read_detail(gb, *receiver, *facet),
        Expr::Name(_) | Expr::Index { .. } => direct_name_or_index_detail(gb, eid),
        _ => DirectEffectDetail::PURE,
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
