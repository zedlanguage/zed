//! Strictly iterative bottom-up expression taint evaluation (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{BindTarget, DisplayExpr, Expr, ExprId, PatId, StmtId, StringPart};

use crate::effects::{push_non_block_children, push_stmt_body_exprs};

use super::TaintSummary;
use super::analyze::{TaintBuilder, TaintNodeKey};
use super::closure_env::ClosureEnvMap;
use super::outer_calls::CallChainMap;
use super::param_flow::ParamPathBind;
use super::sinks::TaintViolation;
use super::transfer::{
    TaintVal, apply_read_facet_taint, apply_with_facet_taint, direct_external_source_taint,
    extract_secret_subset,
};

pub(super) enum EvalWork {
    Enter(ExprId),
    Finish(ExprId),
    PushPc(ExprId),
    PopPc,
    BindStmt(StmtId),
    BindMatchArm {
        pat: PatId,
        src: ExprId,
    },
    BindForGen {
        binders: Vec<BindTarget>,
        iter: ExprId,
        span: Span,
    },
}

impl<'a> TaintBuilder<'a> {
    pub(super) fn eval_expr_tree(
        &mut self,
        root: ExprId,
        in_cs: bool,
        summaries: &[TaintSummary],
        locals: &mut FastHashMap<DefId, TaintVal>,
        expr_vals: &mut DenseMap<u32, TaintVal>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let mut stack = vec![EvalWork::Enter(root)];
        let mut pc_stack: Vec<TaintVal> = Vec::new();
        let mut kids = Vec::new();
        let mut param_paths: FastHashMap<DefId, ParamPathBind> = FastHashMap::default();
        let mut closure_envs = ClosureEnvMap::default();
        let mut call_chains = CallChainMap::default();
        let mut local_by_name = self.build_local_by_name(locals);
        while let Some(item) = stack.pop() {
            match item {
                EvalWork::PushPc(ceid) => self.push_pc_val(ceid, expr_vals, &mut pc_stack),
                EvalWork::PopPc => {
                    let _ = pc_stack.pop();
                }
                EvalWork::BindStmt(sid) => {
                    let cur_pc = pc_stack.last().cloned().unwrap_or(TaintVal::CLEAN);
                    self.bind_stmt_locals(
                        sid,
                        &cur_pc,
                        expr_vals,
                        locals,
                        &mut local_by_name,
                        &mut param_paths,
                        &mut closure_envs,
                        &mut call_chains,
                    );
                }
                EvalWork::BindMatchArm { pat, src } => self.bind_match_arm_locals(
                    pat,
                    src,
                    expr_vals,
                    locals,
                    &mut local_by_name,
                    &mut param_paths,
                    &mut closure_envs,
                ),
                EvalWork::BindForGen {
                    binders,
                    iter,
                    span,
                } => self.bind_for_gen_locals(
                    &binders,
                    iter,
                    span,
                    expr_vals,
                    locals,
                    &mut local_by_name,
                    &mut closure_envs,
                ),
                EvalWork::Enter(eid) => {
                    self.push_enter_children(eid, &mut stack, &mut kids, expr_vals);
                }
                EvalWork::Finish(eid) => {
                    let tv = self.finish_expr(
                        eid,
                        in_cs,
                        summaries,
                        locals,
                        &param_paths,
                        expr_vals,
                        &mut closure_envs,
                        &mut call_chains,
                        violations.as_deref_mut(),
                    );
                    if let Some(Expr::MutMethodCall { receiver, .. }) = self.ast.expr(eid)
                        && let Some(Resolution::Single(rdef)) =
                            self.resolved.expr_resolution(*receiver)
                    {
                        let slot = locals.entry(*rdef).or_insert(TaintVal::CLEAN);
                        *slot = slot.join(&tv);
                    }
                    let _ = expr_vals.insert(eid.0, tv);
                }
            }
        }
        self.record_node_ret_closure_env(root, &closure_envs);
        expr_vals.get(root.0).cloned().unwrap_or(TaintVal::CLEAN)
    }

    fn push_pc_val(
        &self,
        ceid: ExprId,
        expr_vals: &DenseMap<u32, TaintVal>,
        pc_stack: &mut Vec<TaintVal>,
    ) {
        let next_pc = self.live_val(ceid, expr_vals);
        let joined = pc_stack
            .last()
            .map_or_else(|| next_pc.clone(), |p| p.join(&next_pc));
        pc_stack.push(joined);
    }

    fn record_node_ret_closure_env(&mut self, root: ExprId, closure_envs: &ClosureEnvMap) {
        if self.record_flows
            && let Some(cur_nid) = self.cur_eval_nid
            && let Some(&ret_env) = closure_envs.expr_env.get(&root.0)
            && !ret_env.is_empty()
        {
            let prev = self.node_ret_closure_env[cur_nid as usize];
            let next = self.env_arena.merge_ids(prev, ret_env);
            if next != prev {
                self.node_ret_closure_env[cur_nid as usize] = next;
                self.ret_env_changed = true;
            }
        }
    }

    fn push_enter_children(
        &self,
        eid: ExprId,
        stack: &mut Vec<EvalWork>,
        kids: &mut Vec<ExprId>,
        expr_vals: &mut DenseMap<u32, TaintVal>,
    ) {
        if self.effects.is_branch_dead(eid) {
            let _ = expr_vals.insert(eid.0, TaintVal::CLEAN);
            return;
        }
        let Some(expr) = self.ast.expr(eid) else {
            return;
        };
        if matches!(expr, Expr::Lambda { .. }) {
            let mut tv = TaintVal::CLEAN;
            if let Some(&lnid) = self.node_idx.get(&TaintNodeKey::Lambda(eid)) {
                self.apply_captured_outer(lnid as usize, &mut tv);
            }
            let _ = expr_vals.insert(eid.0, tv);
            return;
        }
        stack.push(EvalWork::Finish(eid));
        match expr {
            Expr::Block { stmts, tail } => {
                if let Some(t) = tail {
                    stack.push(EvalWork::Enter(*t));
                }
                for &sid in stmts.iter().rev() {
                    stack.push(EvalWork::BindStmt(sid));
                    kids.clear();
                    push_stmt_body_exprs(self.ast, sid, kids);
                    self.push_stmt_indexed_extras(sid, kids);
                    for &k in kids.iter().rev() {
                        stack.push(EvalWork::Enter(k));
                    }
                }
            }
            Expr::If { .. }
            | Expr::Match { .. }
            | Expr::Else { .. }
            | Expr::For { .. }
            | Expr::Remap(_) => {
                self.push_binder_expr_children(expr, stack);
            }
            _ => {
                kids.clear();
                push_non_block_children(expr, kids);
                for &k in kids.iter().rev() {
                    if !self.effects.is_branch_dead(k) {
                        stack.push(EvalWork::Enter(k));
                    }
                }
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "expression finish evaluates calls, methods, facets, and non-call forms with local state"
    )]
    fn finish_expr(
        &mut self,
        eid: ExprId,
        in_cs: bool,
        summaries: &[TaintSummary],
        locals: &FastHashMap<DefId, TaintVal>,
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &mut ClosureEnvMap,
        call_chains: &mut CallChainMap,
        violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let Some(expr) = self.ast.expr(eid) else {
            return TaintVal::CLEAN;
        };
        let src_t = direct_external_source_taint(
            self.ast,
            self.resolved,
            self.effects,
            &self.port_defs,
            eid,
            self.interner,
        );
        let base_val = TaintVal::from_set(src_t, extract_secret_subset(src_t, &self.lattice));
        let computed = match expr {
            Expr::Call { .. }
            | Expr::MethodCall { .. }
            | Expr::MutMethodCall { .. }
            | Expr::InfixCall { .. } => self.eval_call_like_expr(
                eid,
                expr,
                in_cs,
                summaries,
                locals,
                param_paths,
                expr_vals,
                closure_envs,
                call_chains,
                violations,
            ),
            Expr::WithFacet { base, facet, args } => {
                closure_envs.copy_expr_to_expr(&mut self.env_arena, *base, eid);
                call_chains.copy_expr_to_expr(*base, eid);
                let tv = self.live_val(*base, expr_vals);
                apply_with_facet_taint(self.ast, tv, *facet, args, self.interner, &mut self.lattice)
            }
            Expr::Without { base, args, .. } => {
                self.finish_without_expr(eid, *base, args, expr_vals, closure_envs, call_chains)
            }
            Expr::Remap(r) => {
                let r_cloned = (*r).clone();
                self.finish_remap_expr(
                    eid,
                    &r_cloned,
                    in_cs,
                    summaries,
                    locals,
                    param_paths,
                    expr_vals,
                    closure_envs,
                    call_chains,
                    violations,
                )
            }
            _ => {
                closure_envs.propagate_non_call(
                    &mut self.env_arena,
                    self.ast,
                    self.resolved,
                    &self.value_bind_nodes,
                    &self.node_ret_closure_env,
                    eid,
                );
                self.propagate_call_chain_non_call(eid, expr, call_chains);
                self.eval_non_call_expr(eid, locals, expr_vals)
            }
        };
        base_val.join(&computed)
    }

    fn finish_without_expr(
        &mut self,
        eid: ExprId,
        base: ExprId,
        args: &Option<Vec<zed_syntax::ast::CallArg>>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &mut ClosureEnvMap,
        call_chains: &mut CallChainMap,
    ) -> TaintVal {
        closure_envs.copy_expr_to_expr(&mut self.env_arena, base, eid);
        call_chains.copy_expr_to_expr(base, eid);
        let mut tv = self.live_val(base, expr_vals);
        for arg in args.iter().flatten() {
            if let Some(v) = arg.value {
                tv.join_in_place(&self.live_val(v, expr_vals));
            }
        }
        tv
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "call-like expression dispatcher routes function, method, and infix calls"
    )]
    fn eval_call_like_expr(
        &mut self,
        eid: ExprId,
        expr: &Expr,
        in_cs: bool,
        summaries: &[TaintSummary],
        locals: &FastHashMap<DefId, TaintVal>,
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &mut ClosureEnvMap,
        call_chains: &mut CallChainMap,
        violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        match expr {
            Expr::Call { callee, args } => self.eval_call_taint(
                eid,
                *callee,
                args,
                in_cs,
                summaries,
                locals,
                param_paths,
                expr_vals,
                closure_envs,
                call_chains,
                violations,
            ),
            Expr::MethodCall {
                receiver,
                method,
                args,
            }
            | Expr::MutMethodCall {
                receiver,
                method,
                args,
            } => self.eval_method_taint(
                eid,
                *receiver,
                *method,
                args,
                in_cs,
                summaries,
                locals,
                param_paths,
                expr_vals,
                closure_envs,
                call_chains,
                violations,
            ),
            Expr::InfixCall { op, lhs, rhs } => self.eval_infix_taint(
                eid,
                *op,
                *lhs,
                *rhs,
                in_cs,
                summaries,
                param_paths,
                call_chains,
                expr_vals,
                closure_envs,
                violations,
            ),
            _ => TaintVal::CLEAN,
        }
    }

    fn eval_non_call_expr(
        &mut self,
        eid: ExprId,
        locals: &FastHashMap<DefId, TaintVal>,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> TaintVal {
        let Some(expr) = self.ast.expr(eid) else {
            return TaintVal::CLEAN;
        };
        match expr {
            Expr::Name(_) => {
                let res = self.resolved.expr_resolution(eid).copied();
                self.lookup_resolution_taint(res.as_ref(), locals)
            }
            Expr::This => TaintVal::CLEAN.with_param_bit(0),
            Expr::Unary { operand, .. }
            | Expr::Annotated { expr: operand, .. }
            | Expr::Is { expr: operand, .. }
            | Expr::Field {
                receiver: operand, ..
            }
            | Expr::SafeField {
                receiver: operand, ..
            }
            | Expr::Loop { body: operand, .. } => self.live_val(*operand, expr_vals),
            Expr::ReadFacet { receiver, facet } => {
                apply_read_facet_taint(self.live_val(*receiver, expr_vals), *facet, self.interner)
            }
            Expr::Binary { lhs, rhs, .. }
            | Expr::Index {
                receiver: lhs,
                index: rhs,
            } => self
                .live_val(*lhs, expr_vals)
                .join(&self.live_val(*rhs, expr_vals)),
            Expr::Range { start, end, .. } => {
                if let Some(e) = end {
                    self.live_val(*start, expr_vals)
                        .join(&self.live_val(*e, expr_vals))
                } else {
                    self.live_val(*start, expr_vals)
                }
            }
            Expr::Record(fs) => {
                let fields = fs.clone();
                self.eval_record_taint(eid, &fields, locals, expr_vals)
            }
            Expr::Tuple(_)
            | Expr::Array(_)
            | Expr::ParBool { .. }
            | Expr::Display(DisplayExpr::Set(_) | DisplayExpr::Map(_))
            | Expr::StringInterp { .. }
            | Expr::With { .. } => self.eval_container_taint(expr, expr_vals),
            Expr::If { .. }
            | Expr::Match { .. }
            | Expr::Else { .. }
            | Expr::For { .. }
            | Expr::Block { .. } => self.eval_control_taint(expr, expr_vals),
            _ => TaintVal::CLEAN,
        }
    }

    fn eval_container_taint(&self, expr: &Expr, expr_vals: &DenseMap<u32, TaintVal>) -> TaintVal {
        let mut acc = TaintVal::CLEAN;
        match expr {
            Expr::Tuple(xs)
            | Expr::Array(xs)
            | Expr::ParBool { operands: xs, .. }
            | Expr::Display(DisplayExpr::Set(xs)) => {
                for &x in xs {
                    acc.join_in_place(&self.live_val(x, expr_vals));
                }
            }
            Expr::Display(DisplayExpr::Map(es)) => {
                for &(k, v) in es {
                    let kv = self.live_val(k, expr_vals);
                    acc.domain = acc.domain.join(kv.effective());
                    acc.join_in_place(&kv);
                    acc.join_in_place(&self.live_val(v, expr_vals));
                }
            }
            Expr::StringInterp { parts, .. } => {
                for part in parts {
                    if let StringPart::Hole(h) = part {
                        acc.join_in_place(&self.live_val(*h, expr_vals));
                    }
                }
            }
            Expr::With { base, updates } => {
                acc = self.live_val(*base, expr_vals);
                for u in updates {
                    acc.join_in_place(&self.live_val(u.value, expr_vals));
                }
            }
            _ => {}
        }
        acc
    }

    pub(super) fn live_val(&self, id: ExprId, expr_vals: &DenseMap<u32, TaintVal>) -> TaintVal {
        if self.effects.is_branch_dead(id) {
            TaintVal::CLEAN
        } else {
            expr_vals.get(id.0).cloned().unwrap_or(TaintVal::CLEAN)
        }
    }
}
