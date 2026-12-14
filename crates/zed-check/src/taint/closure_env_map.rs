//! Per-evaluation closure environment map (`ClosureEnvMap`) and strictly
//! iterative owner-slot lookup (`collect_owner_slots`) over [`ClosureEnvArena`]
//! handles (`R6-R9-U4`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{BindTarget, CallArg, ElseArm, Expr, ExprId, MatchArm, RemapClause};

use super::TaintSummary;
use super::analyze::TaintBuilder;
use super::env_arena::ClosureBinding;
pub(super) use super::env_arena::{ClosureEnvArena, EnvId, PathClosureEnv, SlotSetId};
use super::eval::EvalWork;
use super::outer_calls::{CallChainMap, instantiate_slot_id};
use super::param_flow::ParamPathBind;
use super::sinks::TaintViolation;
use super::transfer::TaintVal;

/// Per-evaluation field-sensitive capture environment map storing `Copy`
/// [`EnvId`] handles (`O(1)` copy across expressions and locals, `R6-R9-U4`).
#[derive(Default)]
pub(super) struct ClosureEnvMap {
    pub(super) expr_env: FastHashMap<u32, EnvId>,
    pub(super) local_env: FastHashMap<DefId, EnvId>,
}

impl ClosureEnvMap {
    #[inline]
    pub(super) fn is_empty(&self) -> bool {
        self.expr_env.is_empty() && self.local_env.is_empty()
    }

    pub(super) fn push_expr_binding(
        &mut self,
        arena: &mut ClosureEnvArena,
        eid: ExprId,
        owner: u32,
        slots: SlotSetId,
    ) {
        let single = arena.single_direct(owner, slots);
        self.merge_expr_env(arena, eid, single);
    }

    pub(super) fn merge_expr_env(&mut self, arena: &mut ClosureEnvArena, eid: ExprId, env: EnvId) {
        if let Some(next) = next_merged_env(arena, self.expr_env.get(&eid.0).copied(), env) {
            self.expr_env.insert(eid.0, next);
        }
    }

    pub(super) fn merge_local_env(
        &mut self,
        arena: &mut ClosureEnvArena,
        def_id: DefId,
        env: EnvId,
    ) {
        if let Some(next) = next_merged_env(arena, self.local_env.get(&def_id).copied(), env) {
            self.local_env.insert(def_id, next);
        }
    }

    pub(super) fn attach_expr_field_env(
        &mut self,
        arena: &mut ClosureEnvArena,
        eid: ExprId,
        path: &[SymId],
        child: EnvId,
    ) {
        if child.is_empty() {
            return;
        }
        if path.is_empty() {
            self.merge_expr_env(arena, eid, child);
            return;
        }
        let mut next = self
            .expr_env
            .get(&eid.0)
            .copied()
            .map_or_else(PathClosureEnv::default, |id| arena.env(id).clone());
        if next.attach_under_path_id(arena, path, child) {
            let nid = arena.alloc_env(next);
            self.expr_env.insert(eid.0, nid);
        }
    }

    pub(super) fn get_def(
        &self,
        def_id: DefId,
        value_bind_nodes: &FastHashMap<DefId, u32>,
        node_ret_closure_env: &[EnvId],
    ) -> Option<EnvId> {
        self.local_env
            .get(&def_id)
            .copied()
            .filter(|e| !e.is_empty())
            .or_else(|| {
                value_bind_nodes
                    .get(&def_id)
                    .and_then(|&vnid| node_ret_closure_env.get(vnid as usize).copied())
                    .filter(|e| !e.is_empty())
            })
    }

    pub(super) fn get_expr_or_def(
        &self,
        expr: Option<ExprId>,
        pun_def: Option<DefId>,
        value_bind_nodes: &FastHashMap<DefId, u32>,
        node_ret_closure_env: &[EnvId],
    ) -> Option<EnvId> {
        if let Some(e) = expr {
            self.expr_env.get(&e.0).copied().filter(|id| !id.is_empty())
        } else if let Some(d) = pun_def {
            self.get_def(d, value_bind_nodes, node_ret_closure_env)
        } else {
            None
        }
    }

    pub(super) fn copy_expr_to_expr(
        &mut self,
        arena: &mut ClosureEnvArena,
        from: ExprId,
        to: ExprId,
    ) {
        if let Some(env) = self.expr_env.get(&from.0).copied() {
            self.merge_expr_env(arena, to, env);
        }
    }

    pub(super) fn copy_expr_to_local(
        &mut self,
        arena: &mut ClosureEnvArena,
        from: ExprId,
        to: DefId,
    ) {
        if let Some(env) = self.expr_env.get(&from.0).copied() {
            self.merge_local_env(arena, to, env);
        }
    }

    pub(super) fn copy_local_to_expr(
        &mut self,
        arena: &mut ClosureEnvArena,
        from: DefId,
        to: ExprId,
    ) {
        if let Some(env) = self.local_env.get(&from).copied() {
            self.merge_expr_env(arena, to, env);
        }
    }
}

fn next_merged_env(arena: &mut ClosureEnvArena, cur: Option<EnvId>, env: EnvId) -> Option<EnvId> {
    if env.is_empty() {
        return None;
    }
    match cur {
        None => Some(env),
        Some(existing) if existing == env => None,
        Some(existing) => Some(arena.merge_ids(existing, env)),
    }
}

impl TaintBuilder<'_> {
    pub(super) fn lookup_closure_env(
        &self,
        closure_envs: &ClosureEnvMap,
        expr: Option<ExprId>,
        pun_def: Option<DefId>,
    ) -> Option<EnvId> {
        closure_envs.get_expr_or_def(
            expr,
            pun_def,
            &self.value_bind_nodes,
            &self.node_ret_closure_env,
        )
    }
}

/// Strictly iterative owner-slot lookup through direct bindings and lazy
/// [`super::env_arena::SubstClosureEnv`] chains (`R6-R9-U4`).
pub(super) fn collect_owner_slots(
    arena: &mut ClosureEnvArena,
    env: EnvId,
    owner_nid: u32,
    out: &mut Vec<SlotSetId>,
) {
    if env.is_empty() {
        return;
    }
    let mut stack: Vec<(EnvId, Vec<SlotSetId>)> = vec![(env, Vec::new())];
    let mut visited: FastHashSet<(u32, u32)> = FastHashSet::default();
    while let Some((cur, frames)) = stack.pop() {
        let key = (cur.0, frames.last().map_or(0, |f| f.0));
        if !visited.insert(key) {
            continue;
        }
        let direct = arena.env(cur).direct.clone();
        let substs = arena.env(cur).substs.clone();
        for b in direct {
            if b.owner != owner_nid {
                continue;
            }
            if frames.is_empty() || !b.has_params {
                push_unique_slots(out, b.slots);
            } else {
                let inst = instantiate_slots_through_frames(arena, b.slots, &frames);
                push_unique_slots(out, inst);
            }
        }
        for sc in substs {
            let mut next_frames = frames.clone();
            next_frames.push(sc.args);
            stack.push((sc.inner, next_frames));
        }
    }
}

fn instantiate_slots_through_frames(
    arena: &mut ClosureEnvArena,
    base: SlotSetId,
    frames: &[SlotSetId],
) -> SlotSetId {
    let mut cur = arena.slots(base).to_vec();
    for &frame in frames.iter().rev() {
        cur = cur
            .iter()
            .map(|s| instantiate_slot_id(arena, s, frame))
            .collect();
    }
    arena.alloc_slots(cur)
}

fn push_unique_slots(out: &mut Vec<SlotSetId>, slots: SlotSetId) {
    if !out.contains(&slots) {
        out.push(slots);
    }
}

fn slots_same_origin(arena: &ClosureEnvArena, a: SlotSetId, b: SlotSetId) -> bool {
    if a == b {
        return true;
    }
    let sa = arena.slots(a);
    let sb = arena.slots(b);
    sa.len() == sb.len()
        && sa.iter().zip(sb).all(|(x, y)| {
            x.expr == y.expr
                && x.pun_def == y.pun_def
                && x.src_path == y.src_path
                && x.carried_env == y.carried_env
        })
}

pub(super) fn merge_one_binding(
    arena: &mut ClosureEnvArena,
    dst: &mut Vec<ClosureBinding>,
    src: ClosureBinding,
) -> bool {
    let found = dst
        .iter()
        .position(|b| b.owner == src.owner && slots_same_origin(arena, b.slots, src.slots));
    if let Some(pos) = found {
        let cur = dst[pos];
        if cur.slots == src.slots {
            return false;
        }
        let mut changed = false;
        let mut updated = arena.slots(cur.slots).to_vec();
        let src_slots = arena.slots(src.slots);
        for (c, n) in updated.iter_mut().zip(src_slots.iter()) {
            let joined = c.val.join(&n.val);
            if joined != c.val {
                c.val = joined;
                changed = true;
            }
        }
        if changed {
            dst[pos].slots = arena.alloc_slots(updated);
            dst[pos].has_params |= src.has_params;
        }
        return changed;
    }
    dst.push(src);
    true
}

impl TaintBuilder<'_> {
    pub(super) fn push_binder_expr_children(&self, expr: &Expr, stack: &mut Vec<EvalWork>) {
        match expr {
            Expr::If {
                cond,
                then_branch,
                else_branch,
            } => self.push_if_enter_children(*cond, *then_branch, *else_branch, stack),
            Expr::Match { scrutinee, arms } => {
                self.push_match_enter_children(*scrutinee, arms, stack);
            }
            Expr::Else { expr: base, arms } => {
                self.push_else_enter_children(*base, arms, stack);
            }
            Expr::Remap(r) => self.push_remap_enter_children(r, stack),
            Expr::For { gens, guard, body } => {
                stack.push(EvalWork::Enter(*body));
                if let Some(g) = guard {
                    stack.push(EvalWork::Enter(*g));
                }
                for g in gens.iter().rev() {
                    stack.push(EvalWork::BindForGen {
                        binders: g.binders.clone(),
                        iter: g.iter,
                        span: g.span,
                    });
                    stack.push(EvalWork::Enter(g.iter));
                }
            }
            _ => {}
        }
    }

    fn push_if_enter_children(
        &self,
        cond: ExprId,
        then_branch: ExprId,
        else_branch: Option<ExprId>,
        stack: &mut Vec<EvalWork>,
    ) {
        stack.push(EvalWork::PopPc);
        if let Some(eb) = else_branch
            && !self.effects.is_branch_dead(eb)
        {
            stack.push(EvalWork::Enter(eb));
        }
        if !self.effects.is_branch_dead(then_branch) {
            stack.push(EvalWork::Enter(then_branch));
        }
        stack.push(EvalWork::PushPc(cond));
        if !self.effects.is_branch_dead(cond) {
            stack.push(EvalWork::Enter(cond));
        }
    }

    pub(super) fn push_match_enter_children(
        &self,
        scrutinee: ExprId,
        arms: &[MatchArm],
        stack: &mut Vec<EvalWork>,
    ) {
        stack.push(EvalWork::PopPc);
        for arm in arms.iter().rev() {
            if let Some(g) = arm.guard {
                stack.push(EvalWork::PopPc);
                if !self.effects.is_branch_dead(arm.body) {
                    stack.push(EvalWork::Enter(arm.body));
                }
                stack.push(EvalWork::PushPc(g));
                if !self.effects.is_branch_dead(g) {
                    stack.push(EvalWork::Enter(g));
                }
            } else if !self.effects.is_branch_dead(arm.body) {
                stack.push(EvalWork::Enter(arm.body));
            }
            stack.push(EvalWork::BindMatchArm {
                pat: arm.pat,
                src: scrutinee,
            });
        }
        stack.push(EvalWork::PushPc(scrutinee));
        if !self.effects.is_branch_dead(scrutinee) {
            stack.push(EvalWork::Enter(scrutinee));
        }
    }

    pub(super) fn push_else_enter_children(
        &self,
        base: ExprId,
        arms: &[ElseArm],
        stack: &mut Vec<EvalWork>,
    ) {
        stack.push(EvalWork::PopPc);
        for arm in arms.iter().rev() {
            if !self.effects.is_branch_dead(arm.body) {
                stack.push(EvalWork::Enter(arm.body));
                if let Some(pat) = arm.pat {
                    stack.push(EvalWork::BindMatchArm { pat, src: base });
                }
            }
        }
        stack.push(EvalWork::PushPc(base));
        if !self.effects.is_branch_dead(base) {
            stack.push(EvalWork::Enter(base));
        }
    }

    pub(super) fn push_remap_enter_children(&self, r: &RemapClause, stack: &mut Vec<EvalWork>) {
        if let Some(red) = r.reducer
            && !self.effects.is_branch_dead(red)
        {
            stack.push(EvalWork::Enter(red));
        }
        if !self.effects.is_branch_dead(r.out_val) {
            stack.push(EvalWork::Enter(r.out_val));
        }
        for lv in r.out_keys.iter().rev() {
            if !self.effects.is_branch_dead(lv.expr) {
                stack.push(EvalWork::Enter(lv.expr));
            }
        }
        if let Some(sym) = r.val_binder.name {
            stack.push(EvalWork::BindForGen {
                binders: vec![BindTarget::Name(sym)],
                iter: r.source,
                span: r.val_binder.span,
            });
        }
        for kb in r.key_binders.iter().rev() {
            if let Some(sym) = kb.name {
                stack.push(EvalWork::BindForGen {
                    binders: vec![BindTarget::Name(sym)],
                    iter: r.source,
                    span: kb.span,
                });
            }
        }
        if !self.effects.is_branch_dead(r.source) {
            stack.push(EvalWork::Enter(r.source));
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "remap completion evaluates key domain, value taint, and collision reducer"
    )]
    pub(super) fn finish_remap_expr(
        &mut self,
        eid: ExprId,
        r: &RemapClause,
        in_cs: bool,
        summaries: &[TaintSummary],
        locals: &FastHashMap<DefId, TaintVal>,
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &mut ClosureEnvMap,
        call_chains: &mut CallChainMap,
        violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        closure_envs.copy_expr_to_expr(&mut self.env_arena, r.out_val, eid);
        call_chains.copy_expr_to_expr(r.out_val, eid);
        let src_tv = self.live_val(r.source, expr_vals);
        let mut dom = src_tv.domain;
        let mut res = self.live_val(r.out_val, expr_vals);
        for lv in &r.out_keys {
            let kv = self.live_val(lv.expr, expr_vals);
            dom = dom.join(kv.effective());
            res.join_in_place(&kv);
        }
        if let Some(red) = r.reducer
            && !matches!(self.ast.expr(red), Some(Expr::OpFunc(_)))
        {
            let sp = self
                .ast
                .expr_span(r.out_val)
                .unwrap_or_else(Span::synthetic);
            let arg = CallArg {
                label: None,
                value: Some(r.out_val),
                span: sp,
            };
            let red_tv = self.eval_call_taint(
                red,
                red,
                &[arg.clone(), arg],
                in_cs,
                summaries,
                locals,
                param_paths,
                expr_vals,
                closure_envs,
                call_chains,
                violations,
            );
            res.join_in_place(&red_tv);
        }
        res.domain = res.domain.join(dom);
        res
    }
}
