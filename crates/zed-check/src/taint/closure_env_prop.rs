//! Field-sensitive closure environment propagation (`ClosureEnvMap`),
//! pattern-binder projection, and indirect `Ty::Fn` call-site classification
//! (`R6-R8-U4`, `R6-R8-U5`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId, Pat, PatId, Stmt};

use super::analyze::TaintBuilder;
use super::closure_env::{ClosureEnvMap, PathClosureEnv};
use super::param_flow::collect_block_exposed_and_returns;
use super::sink_nested::MAX_FIELD_PATH_DEPTH;

impl ClosureEnvMap {
    /// Propagates field-sensitive closure capture environments across non-call
    /// expressions (`Name`, `Field`, `Record`, `With`, `If`, `Match`, `Else`,
    /// `Block`, etc.) with an `O(1)` empty fast path (`R6-R8-U4`).
    pub(super) fn propagate_non_call(
        &mut self,
        ast: &AstArena,
        resolved: &ResolvedUnit,
        value_bind_nodes: &FastHashMap<DefId, u32>,
        node_ret_closure_env: &[PathClosureEnv],
        eid: ExprId,
    ) {
        let Some(expr) = ast.expr(eid) else {
            return;
        };
        if let Expr::Name(_) = expr {
            if let Some(Resolution::Single(d)) = resolved.expr_resolution(eid) {
                self.copy_local_to_expr(*d, eid);
                if let Some(&vnid) = value_bind_nodes.get(d)
                    && let Some(env) = node_ret_closure_env.get(vnid as usize)
                    && !env.is_empty()
                {
                    self.merge_expr_env(eid, env);
                }
            }
            return;
        }
        if self.is_empty() && (value_bind_nodes.is_empty() || !matches!(expr, Expr::Record(_))) {
            return;
        }
        match expr {
            Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
                if let Some(env) = self.expr_env.get(&receiver.0) {
                    let proj = env.project_path(&[*field]);
                    if !proj.is_empty() {
                        self.merge_expr_env(eid, &proj);
                    }
                }
            }
            Expr::Annotated { expr: receiver, .. }
            | Expr::WithFacet { base: receiver, .. }
            | Expr::Unary {
                operand: receiver, ..
            }
            | Expr::Index { receiver, .. } => self.copy_expr_to_expr(*receiver, eid),
            _ => self.propagate_compound(
                ast,
                resolved,
                value_bind_nodes,
                node_ret_closure_env,
                eid,
                expr,
            ),
        }
    }

    fn propagate_compound(
        &mut self,
        ast: &AstArena,
        resolved: &ResolvedUnit,
        value_bind_nodes: &FastHashMap<DefId, u32>,
        node_ret_closure_env: &[PathClosureEnv],
        eid: ExprId,
        expr: &Expr,
    ) {
        match expr {
            Expr::With { base, updates } => {
                let excluded: Vec<Vec<SymId>> = updates.iter().map(|u| u.path.clone()).collect();
                if let Some(base_env) = self.expr_env.get(&base.0) {
                    let kept = base_env.filter_excluded(&excluded);
                    self.merge_expr_env(eid, &kept);
                }
                for u in updates {
                    if let Some(uv) = self.expr_env.get(&u.value.0).cloned() {
                        self.attach_expr_field_env(eid, &u.path, &uv);
                    }
                }
            }
            Expr::If {
                then_branch,
                else_branch,
                ..
            } => {
                self.copy_expr_to_expr(*then_branch, eid);
                if let Some(eb) = else_branch {
                    self.copy_expr_to_expr(*eb, eid);
                }
            }
            Expr::Match { arms, .. } => {
                for arm in arms {
                    self.copy_expr_to_expr(arm.body, eid);
                }
            }
            Expr::Else { expr: inner, arms } => {
                self.copy_expr_to_expr(*inner, eid);
                for arm in arms {
                    self.copy_expr_to_expr(arm.body, eid);
                }
            }
            Expr::Block { stmts, tail } => self.propagate_block_env(ast, eid, stmts, *tail),
            Expr::Tuple(xs) | Expr::Array(xs) => {
                for &x in xs {
                    self.copy_expr_to_expr(x, eid);
                }
            }
            Expr::Record(fs) => {
                for (pos, f) in fs.iter().enumerate() {
                    let child = if let Some(v) = f.value {
                        self.expr_env.get(&v.0).cloned()
                    } else if let Some(Resolution::Single(d)) =
                        resolved.record_field_pun_resolution(eid, pos)
                    {
                        self.get_def(*d, value_bind_nodes, node_ret_closure_env)
                            .cloned()
                    } else {
                        None
                    };
                    if let Some(c) = child {
                        self.attach_expr_field_env(eid, &[f.name], &c);
                    }
                }
            }
            _ => {}
        }
    }

    fn propagate_block_env(
        &mut self,
        ast: &AstArena,
        eid: ExprId,
        stmts: &[zed_syntax::ast::StmtId],
        tail: Option<ExprId>,
    ) {
        if let Some(t) = tail {
            self.copy_expr_to_expr(t, eid);
            for &sid in stmts {
                if let Some(Stmt::Return(es)) = ast.stmt(sid) {
                    for &re in es {
                        self.copy_expr_to_expr(re, eid);
                    }
                }
            }
        } else {
            let (fields, roots) = collect_block_exposed_and_returns(ast, stmts);
            for (fname, fexpr) in fields {
                if let Some(fe) = self.expr_env.get(&fexpr.0).cloned() {
                    self.attach_expr_field_env(eid, &[fname], &fe);
                }
            }
            for re in roots {
                self.copy_expr_to_expr(re, eid);
            }
        }
    }
}

/// Projects field-sensitive closure capture environments across `match`/`else`
/// pattern binders (`match WBox(w: wrap(mysink)) { WBox(w: cb) -> cb(u) }`).
pub(super) fn bind_match_closure_envs(
    ast: &AstArena,
    binder_defs: &FastHashMap<(SymId, Span), DefId>,
    pat: PatId,
    src: ExprId,
    closure_envs: &mut ClosureEnvMap,
) {
    let Some(src_env) = closure_envs
        .expr_env
        .get(&src.0)
        .filter(|e| !e.is_empty())
        .cloned()
    else {
        return;
    };
    let mut stack = vec![(pat, Vec::new())];
    while let Some((pid, path)) = stack.pop() {
        let span = ast.pat_span(pid).unwrap_or_else(Span::synthetic);
        let Some(p) = ast.pat(pid) else {
            continue;
        };
        match p {
            Pat::Name(sym)
            | Pat::Is {
                binder: Some(sym), ..
            } => {
                if let Some(&d) = binder_defs.get(&(*sym, span)) {
                    let proj = src_env.project_path(&path);
                    if !proj.is_empty() {
                        closure_envs
                            .local_env
                            .entry(d)
                            .or_default()
                            .merge_from(&proj);
                    }
                }
            }
            Pat::Ctor { fields, .. } | Pat::Record(fields) => {
                push_field_pat_closure_envs(
                    fields,
                    &path,
                    &src_env,
                    binder_defs,
                    closure_envs,
                    &mut stack,
                );
            }
            Pat::Tuple(ps) | Pat::Or(ps) => {
                for &sub_p in ps {
                    stack.push((sub_p, path.clone()));
                }
            }
            Pat::List { items, .. } => {
                for &sub_p in items {
                    stack.push((sub_p, path.clone()));
                }
            }
            Pat::Atom {
                fields, positional, ..
            } => {
                for &sub_p in positional {
                    stack.push((sub_p, path.clone()));
                }
                push_field_pat_closure_envs(
                    fields,
                    &path,
                    &src_env,
                    binder_defs,
                    closure_envs,
                    &mut stack,
                );
            }
            _ => {}
        }
    }
}

fn push_field_pat_closure_envs(
    fields: &[zed_syntax::ast::PatField],
    path: &[SymId],
    src_env: &PathClosureEnv,
    binder_defs: &FastHashMap<(SymId, Span), DefId>,
    closure_envs: &mut ClosureEnvMap,
    stack: &mut Vec<(PatId, Vec<SymId>)>,
) {
    if path.len() >= MAX_FIELD_PATH_DEPTH {
        return;
    }
    for f in fields {
        let mut sub = path.to_vec();
        sub.push(f.name);
        if let Some(sp) = f.pat {
            stack.push((sp, sub));
        } else if let Some(&d) = binder_defs.get(&(f.name, f.span)) {
            let proj = src_env.project_path(&sub);
            if !proj.is_empty() {
                closure_envs
                    .local_env
                    .entry(d)
                    .or_default()
                    .merge_from(&proj);
            }
        }
    }
}

impl TaintBuilder<'_> {
    /// Returns `true` iff `call_eid` calling `callee` is an indirect `Ty::Fn`
    /// value invocation (arguments bind strictly positionally, ignoring call-site
    /// labels, matching `zed-check` and all 4 runtime backends, `R6-R8-U5`).
    pub(super) fn is_indirect_call_site(&self, call_eid: ExprId, callee: ExprId) -> bool {
        if let Some(sel) = self.selected_calls
            && let Some(&def_id) = sel.get(call_eid.0)
            && let Some(info) = self.resolved.def(def_id)
            && matches!(
                info.kind,
                DefKind::Func | DefKind::Method { .. } | DefKind::Prelude { .. }
            )
        {
            return false;
        }
        if !matches!(self.ast.expr(callee), Some(Expr::Name(_))) {
            return true;
        }
        match self.resolved.expr_resolution(callee) {
            Some(Resolution::Single(def_id)) => self.resolved.def(*def_id).is_none_or(|info| {
                !matches!(
                    info.kind,
                    DefKind::Func | DefKind::Method { .. } | DefKind::Prelude { .. }
                )
            }),
            _ => false,
        }
    }
}
