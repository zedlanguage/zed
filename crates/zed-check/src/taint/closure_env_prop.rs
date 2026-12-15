//! Field-sensitive closure environment propagation (`ClosureEnvMap`),
//! pattern-binder projection, and indirect `Ty::Fn` call-site classification
//! (`R6-R8-U4`, `R6-R8-U5`, `R6-R9-U1`, `R6-R9-U4`).

#![forbid(unsafe_code)]

use zed_diag::DiagBag;
use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, DefKind, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, BoundaryItem, Decl, DeclId, Expr, ExprId, IndexKey, Pat, PatId, Stmt,
    StmtId,
};

use super::analyze::{TaintBuilder, TaintNodeKey};
use super::closure_env::{ClosureEnvMap, PathClosureEnv};
use super::closure_env_map::{ClosureEnvArena, EnvId};
use super::hof_carry::push_indexed_extra_exprs;
use super::outer_calls::CallChainMap;
use super::param_flow::collect_block_exposed_and_returns;
use super::sinks::TaintViolation;
use super::transfer::{DeclTaintAnnots, TaintVal};
use super::{TaintSummary, TaintTable, compute_taint_summary_digest, tv_to_summary};

impl ClosureEnvMap {
    /// Propagates field-sensitive closure capture environments across non-call
    /// expressions (`Name`, `Field`, `Record`, `With`, `Without`, `If`, `Match`,
    /// `Else`, `Block`, etc.) with an `O(1)` empty fast path.
    pub(super) fn propagate_non_call(
        &mut self,
        arena: &mut ClosureEnvArena,
        ast: &AstArena,
        resolved: &ResolvedUnit,
        value_bind_nodes: &FastHashMap<DefId, u32>,
        node_ret_closure_env: &[EnvId],
        eid: ExprId,
    ) {
        let Some(expr) = ast.expr(eid) else {
            return;
        };
        if let Expr::Name(_) = expr {
            if let Some(Resolution::Single(d)) = resolved.expr_resolution(eid) {
                self.copy_local_to_expr(arena, *d, eid);
                if let Some(&vnid) = value_bind_nodes.get(d)
                    && let Some(&env) = node_ret_closure_env.get(vnid as usize)
                    && !env.is_empty()
                {
                    self.merge_expr_env(arena, eid, env);
                }
            }
            return;
        }
        if self.is_empty() && (value_bind_nodes.is_empty() || !matches!(expr, Expr::Record(_))) {
            return;
        }
        match expr {
            Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
                if let Some(env) = self.expr_env.get(&receiver.0).copied() {
                    let proj = arena.project(env, &[*field]);
                    self.merge_expr_env(arena, eid, proj);
                }
            }
            Expr::Annotated { expr: receiver, .. }
            | Expr::WithFacet { base: receiver, .. }
            | Expr::Without { base: receiver, .. }
            | Expr::Unary {
                operand: receiver, ..
            }
            | Expr::For { body: receiver, .. }
            | Expr::Index { receiver, .. } => self.copy_expr_to_expr(arena, *receiver, eid),
            Expr::Remap(r) => self.copy_expr_to_expr(arena, r.out_val, eid),
            _ => self.propagate_compound(
                arena,
                ast,
                resolved,
                value_bind_nodes,
                node_ret_closure_env,
                eid,
                expr,
            ),
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "compound expression env propagator handles Record, With, Block, and control forms"
    )]
    fn propagate_compound(
        &mut self,
        arena: &mut ClosureEnvArena,
        ast: &AstArena,
        resolved: &ResolvedUnit,
        value_bind_nodes: &FastHashMap<DefId, u32>,
        node_ret_closure_env: &[EnvId],
        eid: ExprId,
        expr: &Expr,
    ) {
        match expr {
            Expr::With { base, updates } => {
                let excluded: Vec<Vec<SymId>> = updates.iter().map(|u| u.path.clone()).collect();
                let mut acc = self
                    .expr_env
                    .get(&base.0)
                    .copied()
                    .map(|b| arena.filter_excluded(b, &excluded))
                    .map_or_else(PathClosureEnv::default, |id| arena.env(id).clone());
                for u in updates {
                    if let Some(uv) = self.expr_env.get(&u.value.0).copied() {
                        acc.attach_under_path_id(arena, &u.path, uv);
                    }
                }
                let id = arena.alloc_env(acc);
                self.merge_expr_env(arena, eid, id);
            }
            Expr::If {
                then_branch,
                else_branch,
                ..
            } => {
                self.copy_expr_to_expr(arena, *then_branch, eid);
                if let Some(eb) = else_branch {
                    self.copy_expr_to_expr(arena, *eb, eid);
                }
            }
            Expr::Match { arms, .. } => {
                for arm in arms {
                    self.copy_expr_to_expr(arena, arm.body, eid);
                }
            }
            Expr::Else { expr: inner, arms } => {
                self.copy_expr_to_expr(arena, *inner, eid);
                for arm in arms {
                    self.copy_expr_to_expr(arena, arm.body, eid);
                }
            }
            Expr::Block { stmts, tail } => self.propagate_block_env(arena, ast, eid, stmts, *tail),
            Expr::Tuple(xs) | Expr::Array(xs) => {
                for &x in xs {
                    self.copy_expr_to_expr(arena, x, eid);
                }
            }
            Expr::Record(fs) => {
                let mut acc = PathClosureEnv::default();
                for (pos, f) in fs.iter().enumerate() {
                    let child = if let Some(v) = f.value {
                        self.expr_env.get(&v.0).copied()
                    } else if let Some(Resolution::Single(d)) =
                        resolved.record_field_pun_resolution(eid, pos)
                    {
                        self.get_def(*d, value_bind_nodes, node_ret_closure_env)
                    } else {
                        None
                    };
                    if let Some(c) = child {
                        acc.attach_under_path_id(arena, &[f.name], c);
                    }
                }
                let id = arena.alloc_env(acc);
                self.merge_expr_env(arena, eid, id);
            }
            _ => {}
        }
    }

    fn propagate_block_env(
        &mut self,
        arena: &mut ClosureEnvArena,
        ast: &AstArena,
        eid: ExprId,
        stmts: &[StmtId],
        tail: Option<ExprId>,
    ) {
        if let Some(t) = tail {
            self.copy_expr_to_expr(arena, t, eid);
            for &sid in stmts {
                if let Some(Stmt::Return(es)) = ast.stmt(sid) {
                    for &re in es {
                        self.copy_expr_to_expr(arena, re, eid);
                    }
                }
            }
        } else {
            let (fields, roots) = collect_block_exposed_and_returns(ast, stmts);
            let mut acc = PathClosureEnv::default();
            for (fname, fexpr) in fields {
                if let Some(fe) = self.expr_env.get(&fexpr.0).copied() {
                    acc.attach_under_path_id(arena, &[fname], fe);
                }
            }
            let id = arena.alloc_env(acc);
            self.merge_expr_env(arena, eid, id);
            for re in roots {
                self.copy_expr_to_expr(arena, re, eid);
            }
        }
    }
}

/// Projects field-sensitive closure capture environments across `match`/`else`
/// pattern binders (`match WBox(w: wrap(mysink)) { WBox(w: cb) -> cb(u) }`).
pub(super) fn bind_match_closure_envs(
    arena: &mut ClosureEnvArena,
    ast: &AstArena,
    binder_defs: &FastHashMap<(SymId, Span), DefId>,
    pat: PatId,
    src: ExprId,
    closure_envs: &mut ClosureEnvMap,
) {
    let Some(src_env) = closure_envs
        .expr_env
        .get(&src.0)
        .copied()
        .filter(|e| !e.is_empty())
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
                    let proj = arena.project(src_env, &path);
                    closure_envs.merge_local_env(arena, d, proj);
                }
            }
            Pat::Ctor { fields, .. } | Pat::Record(fields) => {
                push_field_pat_closure_envs(
                    arena,
                    fields,
                    &path,
                    src_env,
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
                    arena,
                    fields,
                    &path,
                    src_env,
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
    arena: &mut ClosureEnvArena,
    fields: &[zed_syntax::ast::PatField],
    path: &[SymId],
    src_env: EnvId,
    binder_defs: &FastHashMap<(SymId, Span), DefId>,
    closure_envs: &mut ClosureEnvMap,
    stack: &mut Vec<(PatId, Vec<SymId>)>,
) {
    for f in fields {
        let mut sub = path.to_vec();
        sub.push(f.name);
        if let Some(sp) = f.pat {
            stack.push((sp, sub));
        } else if let Some(&d) = binder_defs.get(&(f.name, f.span)) {
            let proj = arena.project(src_env, &sub);
            closure_envs.merge_local_env(arena, d, proj);
        }
    }
}

impl<'a> TaintBuilder<'a> {
    pub(super) fn build_local_by_name(
        &self,
        locals: &FastHashMap<DefId, TaintVal>,
    ) -> FastHashMap<&'a str, Vec<DefId>> {
        let mut out: FastHashMap<&'a str, Vec<DefId>> = FastHashMap::default();
        for &d in locals.keys() {
            if let Some(name) = self
                .resolved
                .def(d)
                .and_then(|info| self.interner.resolve(info.name))
            {
                out.entry(name).or_default().push(d);
            }
        }
        out
    }

    pub(super) fn push_stmt_indexed_extras(&self, sid: StmtId, kids: &mut Vec<ExprId>) {
        match self.ast.stmt(sid) {
            Some(Stmt::IndexedDef {
                keys, boundaries, ..
            }) => push_indexed_extra_exprs(keys, boundaries, kids),
            Some(&Stmt::Decl(mut did)) => {
                while let Some(Decl::Annotated { decl, .. }) = self.ast.decl(did) {
                    did = *decl;
                }
                if let Some(Decl::IndexedDef {
                    keys, boundaries, ..
                }) = self.ast.decl(did)
                {
                    push_indexed_extra_exprs(keys, boundaries, kids);
                }
            }
            _ => {}
        }
    }

    pub(super) fn eval_indexed_local_val(
        &self,
        keys: &[IndexKey],
        value: ExprId,
        boundaries: &[BoundaryItem],
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> TaintVal {
        let mut tv = self.live_val(value, expr_vals);
        let mut extras = Vec::new();
        push_indexed_extra_exprs(keys, boundaries, &mut extras);
        for ex in extras {
            tv.join_in_place(&self.live_val(ex, expr_vals));
        }
        tv
    }

    pub(super) fn propagate_call_chain_non_call(
        &self,
        eid: ExprId,
        expr: &Expr,
        call_chains: &mut CallChainMap,
    ) {
        if call_chains.expr_chain.is_empty() && call_chains.local_chain.is_empty() {
            return;
        }
        match expr {
            Expr::Name(_) => {
                if let Some(Resolution::Single(d)) = self.resolved.expr_resolution(eid) {
                    call_chains.copy_local_to_expr(*d, eid);
                }
            }
            Expr::Annotated { expr: inner, .. } => call_chains.copy_expr_to_expr(*inner, eid),
            Expr::Block { tail: Some(t), .. } => call_chains.copy_expr_to_expr(*t, eid),
            _ => {}
        }
    }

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
            return !(self.indirect_arg_orders.is_none()
                && matches!(self.ast.expr(callee), Some(Expr::Lambda { .. })));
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

    #[expect(
        clippy::too_many_arguments,
        reason = "collects top-level and local IndexedDef declarations including key and boundary expressions"
    )]
    pub(super) fn collect_indexed_decl(
        &mut self,
        did: DeclId,
        name: SymId,
        keys: &[IndexKey],
        value: ExprId,
        boundaries: &[BoundaryItem],
        span: Span,
        in_cs: bool,
        is_top: bool,
        parent: Option<u32>,
        meta: DeclTaintAnnots,
        expr_work: &mut Vec<(ExprId, bool, Option<u32>)>,
    ) {
        let mut extras = Vec::new();
        push_indexed_extra_exprs(keys, boundaries, &mut extras);
        let owner = if is_top {
            let dd = self.resolved.decl_def(did);
            let nid = self.register_top_bind(
                did,
                &[BindTarget::Name(name)],
                value,
                extras.clone(),
                dd,
                span,
                in_cs,
                parent,
                meta,
            );
            Some(nid)
        } else {
            parent
        };
        expr_work.push((value, in_cs, owner));
        for ex in extras {
            expr_work.push((ex, in_cs, owner));
        }
    }

    pub(super) fn finish_table(
        self,
        summaries: Vec<TaintSummary>,
        expr_vals: DenseMap<u32, TaintVal>,
        violations: Vec<TaintViolation>,
        diags: DiagBag,
    ) -> TaintTable {
        let mut def_summaries = DenseMap::new();
        let mut lambda_summaries = DenseMap::new();
        for (nid, meta) in self.nodes.iter().enumerate() {
            let mut sum = summaries[nid];
            sum.digest = compute_taint_summary_digest(&sum, &self.lattice);
            match meta.key {
                TaintNodeKey::Def(d) => {
                    let _ = def_summaries.insert(d, sum);
                }
                TaintNodeKey::Lambda(e) => {
                    let _ = lambda_summaries.insert(e.0, sum);
                }
                TaintNodeKey::TopDecl(_)
                | TaintNodeKey::ParamDefault(_)
                | TaintNodeKey::StructFieldDefault(_, _) => {}
            }
        }
        for (&def_id, tv) in &self.def_var_taint {
            if !def_summaries.contains_key(def_id) {
                let _ = def_summaries.insert(def_id, tv_to_summary(tv, &self.lattice));
            }
        }
        let mut expr_summaries = DenseMap::new();
        for (raw_eid, tv) in expr_vals.iter() {
            let _ = expr_summaries.insert(raw_eid, tv_to_summary(tv, &self.lattice));
        }
        TaintTable {
            lattice: self.lattice,
            def_summaries,
            expr_summaries,
            lambda_summaries,
            sanitizers: self.sanitizers,
            violations,
            diags,
        }
    }
}
