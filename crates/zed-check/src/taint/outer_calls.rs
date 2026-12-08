//! Outer-captured higher-order parameter calls (`OuterParamFnCall`),
//! context-sensitive returned-closure capture environments (`ClosureEnvMap`),
//! and mixed-branch / lambda-valued struct-default provenance (`R6-R7-U5`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId};

use super::TaintSummary;
use super::analyze::{TaintBuilder, TaintNodeKey};
use super::closure_env::{
    ClosureBinding, ClosureEnvMap, ParamFnCall, ParamFnCallArg, PathClosureEnv,
    instantiate_outer_arg, same_outer_call_shape, strip_outer_owner,
};
pub(super) use super::closure_env::{OuterParamFnCall, OuterParamFnCallArg};
use super::closure_env_ret::outer_slot_range;
use super::hof_carry::{OuterCaptures, param_bit};
use super::lattice::TaintSet;
use super::param_flow::ParamPathBind;
use super::sink_unresolved::MappedArgSlot;
use super::sinks::TaintViolation;
use super::transfer::TaintVal;

pub(super) const MAX_OUTER_DISPATCH_DEPTH: u8 = 8;

impl TaintBuilder<'_> {
    /// Returns the owning callable whose parameter `DefId`s are visible inside
    /// `nid` — for `ParamDefault`, this is the enclosing function/method/lambda
    /// rather than the synthetic default node itself.
    pub(super) fn param_owner_for_node(&self, nid: u32) -> u32 {
        if matches!(self.nodes[nid as usize].key, TaintNodeKey::ParamDefault(_))
            && let Some((owner, _)) = self.nodes[nid as usize].params.iter().find_map(|p| {
                p.def_id
                    .and_then(|d| self.flows.param_def_owner.get(&d).copied())
            })
        {
            return owner;
        }
        nid
    }

    /// Records direct or outer-captured parameter calls for `callee` — even
    /// when `targets` is non-empty (fixing mixed `if`/`match` branches like
    /// `(if c { f } else { safe_id })(u)`, `R6-R7-U5`). Returns the `cur_eval_nid`
    /// parameter mask of any parameter-derived branch so return flow is preserved.
    #[expect(
        clippy::too_many_arguments,
        reason = "callee param-call recorder handles direct, mixed-branch, field-path, and outer-captured calls"
    )]
    pub(super) fn record_callee_param_calls(
        &mut self,
        callee: ExprId,
        callee_val: TaintVal,
        targets_empty: bool,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> u64 {
        if !targets_empty && callee_val.param_mask == 0 && callee_val.outer.is_empty() {
            return 0;
        }
        let Some(cur_nid) = self.cur_eval_nid else {
            return 0;
        };
        let effective_owner = self.param_owner_for_node(cur_nid);
        let flow = self.eval_expr_flow_in(callee, Some(effective_owner));
        let mut extra_pmask = 0u64;
        if !flow.param_refs.is_empty() {
            for r in flow.param_refs {
                if r.owner_nid == effective_owner {
                    let bit = param_bit(r.param_idx);
                    extra_pmask |= bit;
                    self.record_param_fn_call(bit, r.src_path, args, arg_vals);
                } else {
                    self.record_outer_param_fn_call(
                        r.owner_nid,
                        r.param_idx,
                        r.src_path,
                        args,
                        arg_vals,
                    );
                }
            }
            return extra_pmask;
        }
        if !targets_empty {
            return 0;
        }
        if let Some((pmask, fpath)) =
            self.extract_param_field_access(callee, param_paths, expr_vals)
        {
            extra_pmask |= pmask;
            self.record_param_fn_call(pmask, fpath, args, arg_vals);
        } else {
            extra_pmask |= callee_val.param_mask;
            self.record_param_fn_call(callee_val.param_mask, Vec::new(), args, arg_vals);
            for (owner_nid, mask) in callee_val.outer.slots.into_iter().flatten() {
                for p in 0..64 {
                    if (mask >> p) & 1 != 0 {
                        self.record_outer_param_fn_call(owner_nid, p, Vec::new(), args, arg_vals);
                    }
                }
            }
        }
        extra_pmask
    }

    pub(super) fn record_outer_param_fn_call(
        &mut self,
        owner_nid: u32,
        fn_param: usize,
        field_path: Vec<SymId>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
    ) {
        if !self.record_flows {
            return;
        }
        let Some(cur_nid) = self.cur_eval_nid else {
            return;
        };
        let is_lam = matches!(self.nodes[cur_nid as usize].key, TaintNodeKey::Lambda(_));
        let call_args: Vec<OuterParamFnCallArg> = args
            .iter()
            .enumerate()
            .map(|(pos, arg)| {
                let av = arg_vals.get(pos).copied().unwrap_or(TaintVal::CLEAN);
                let lam_param = is_lam && self.is_direct_node_param(cur_nid as usize, arg.value);
                OuterParamFnCallArg {
                    label: None,
                    param_mask: av.param_mask,
                    outer: av.outer,
                    taint: if lam_param {
                        TaintSet::CLEAN
                    } else {
                        av.effective()
                    },
                }
            })
            .collect();
        self.push_outer_param_fn_call(
            cur_nid as usize,
            OuterParamFnCall {
                owner_nid,
                fn_param,
                field_path,
                args: call_args,
            },
        );
    }

    fn is_direct_node_param(&self, nid: usize, expr: Option<ExprId>) -> bool {
        let Some(e) = expr else {
            return false;
        };
        if !matches!(self.ast.expr(e), Some(Expr::Name(_))) {
            return false;
        }
        matches!(
            self.resolved.expr_resolution(e),
            Some(Resolution::Single(d))
                if self.nodes[nid].params.iter().any(|p| p.def_id == Some(*d))
        )
    }

    pub(super) fn push_outer_param_fn_call(&mut self, nid: usize, call: OuterParamFnCall) {
        if let Some(seen) = self.node_outer_param_fn_seen.get_mut(nid)
            && seen.insert(call.clone())
            && let Some(list) = self.node_outer_param_fn_calls.get_mut(nid)
        {
            if let Some(existing) = list.iter_mut().find(|c| same_outer_call_shape(c, &call)) {
                for (ea, na) in existing.args.iter_mut().zip(&call.args) {
                    ea.taint = ea.taint.join(na.taint);
                }
            } else {
                list.push(call);
            }
        }
    }

    /// Joins captured-value taint from `closure_envs` into `call_val` when
    /// invoking `callee_nid` (`konst(u)()`, `(P(a: u).g)()`), falling back to
    /// `callee_val` only when a captured outer owner is unresolved locally.
    pub(super) fn apply_closure_env_captures(
        &self,
        callee_nid: usize,
        callee_expr: Option<ExprId>,
        explicit_env: Option<&PathClosureEnv>,
        callee_val: TaintVal,
        closure_envs: &ClosureEnvMap,
        call_val: &mut TaintVal,
    ) {
        let cap = self
            .node_captured_pmask
            .get(callee_nid)
            .copied()
            .unwrap_or(OuterCaptures::EMPTY);
        if cap.is_empty() {
            return;
        }
        let env =
            explicit_env.or_else(|| callee_expr.and_then(|e| closure_envs.expr_env.get(&e.0)));
        for (owner_nid, mask) in cap.slots.into_iter().flatten() {
            if Some(owner_nid) == self.cur_eval_nid {
                continue;
            }
            let mut matched_any = false;
            if let Some(entries) = env {
                for b in entries.direct.iter().filter(|b| b.owner == owner_nid) {
                    matched_any = true;
                    for (p, slot) in b.slots.iter().enumerate() {
                        if (mask >> p.min(63)) & 1 != 0 {
                            *call_val = call_val.join(slot.val);
                        }
                    }
                }
            }
            if matched_any {
                strip_outer_owner(&mut call_val.outer, owner_nid);
            } else if !self.is_ancestor_of(owner_nid, self.cur_eval_nid.unwrap_or(u32::MAX)) {
                strip_outer_owner(&mut call_val.outer, owner_nid);
                *call_val = call_val.join(callee_val);
            }
        }
    }

    /// Lifts or dispatches recorded [`OuterParamFnCall`]s of `callee_nid`
    /// against `callee_slots` and `closure_envs` (`run_via_closure`, `.map((y) -> f(y))`,
    /// `wrap(mysink)(u)`, `(R(f: mysink).g)(u)`, `wrap(wrap(mysink))(u)`).
    #[expect(
        clippy::too_many_arguments,
        reason = "outer param-call dispatcher lifts calls into enclosing owners or dispatches against captured env slots"
    )]
    pub(super) fn apply_callee_outer_param_calls(
        &mut self,
        callee_nid: usize,
        callee_expr: Option<ExprId>,
        explicit_env: Option<&PathClosureEnv>,
        callee_slots: &[MappedArgSlot],
        callee_span: Span,
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &ClosureEnvMap,
        depth: u8,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        if depth >= MAX_OUTER_DISPATCH_DEPTH
            || self
                .node_outer_param_fn_calls
                .get(callee_nid)
                .is_none_or(Vec::is_empty)
        {
            return TaintVal::CLEAN;
        }
        let ocalls = self.node_outer_param_fn_calls[callee_nid].clone();
        let env = explicit_env
            .cloned()
            .or_else(|| callee_expr.and_then(|e| closure_envs.expr_env.get(&e.0).cloned()));
        let direct_entries = env.as_ref().map(|e| e.direct.as_slice());
        let mut ret_out = TaintVal::CLEAN;
        for oc in ocalls {
            let resolved_args: Vec<(Option<SymId>, TaintVal, Option<ExprId>, Span)> = oc
                .args
                .iter()
                .map(|a| {
                    instantiate_outer_arg(
                        a,
                        callee_slots,
                        direct_entries,
                        self.cur_eval_nid,
                        callee_span,
                    )
                })
                .collect();
            if Some(oc.owner_nid) == self.cur_eval_nid {
                ret_out.param_mask |= self.lift_outer_call_to_owner(oc, &resolved_args);
            } else {
                ret_out = ret_out.join(self.dispatch_outer_call_from_env(
                    oc,
                    direct_entries,
                    &resolved_args,
                    in_cs,
                    summaries,
                    param_paths,
                    expr_vals,
                    closure_envs,
                    depth,
                    violations.as_deref_mut(),
                ));
            }
        }
        ret_out
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "dispatches a single captured outer call from direct env entries or forwards it to cur_eval_nid"
    )]
    fn dispatch_outer_call_from_env(
        &mut self,
        oc: OuterParamFnCall,
        direct_entries: Option<&[ClosureBinding]>,
        resolved_args: &[(Option<SymId>, TaintVal, Option<ExprId>, Span)],
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &ClosureEnvMap,
        depth: u8,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let mut ret_out = TaintVal::CLEAN;
        let mut matched_any = false;
        if let Some(entries) = direct_entries {
            let synth_call = ParamFnCall {
                fn_param: oc.fn_param,
                field_path: oc.field_path.clone(),
                args: Vec::new(),
            };
            for b in entries.iter().filter(|b| b.owner == oc.owner_nid) {
                matched_any = true;
                let range = outer_slot_range(oc.fn_param, b.slots.len());
                for fn_slot in &b.slots[range] {
                    ret_out = ret_out.join(self.dispatch_resolved_param_fn_slot(
                        &synth_call,
                        fn_slot,
                        resolved_args,
                        true,
                        in_cs,
                        summaries,
                        param_paths,
                        expr_vals,
                        closure_envs,
                        depth + 1,
                        violations.as_deref_mut(),
                    ));
                }
            }
        }
        if !matched_any {
            self.forward_outer_call_to_cur(oc, resolved_args);
        }
        ret_out
    }

    fn lift_outer_call_to_owner(
        &mut self,
        oc: OuterParamFnCall,
        resolved_args: &[(Option<SymId>, TaintVal, Option<ExprId>, Span)],
    ) -> u64 {
        if self.record_flows {
            let lifted_args: Vec<ParamFnCallArg> = resolved_args
                .iter()
                .map(|&(label, tv, _, _)| ParamFnCallArg {
                    label,
                    param_mask: tv.param_mask,
                    taint: tv.effective(),
                })
                .collect();
            self.push_param_fn_call(
                oc.owner_nid as usize,
                ParamFnCall {
                    fn_param: oc.fn_param,
                    field_path: oc.field_path,
                    args: lifted_args,
                },
            );
        }
        param_bit(oc.fn_param)
    }

    fn forward_outer_call_to_cur(
        &mut self,
        oc: OuterParamFnCall,
        resolved_args: &[(Option<SymId>, TaintVal, Option<ExprId>, Span)],
    ) {
        if self.record_flows
            && let Some(cur_nid) = self.cur_eval_nid
        {
            let fwd_args: Vec<OuterParamFnCallArg> = resolved_args
                .iter()
                .map(|&(label, tv, _, _)| OuterParamFnCallArg {
                    label,
                    param_mask: tv.param_mask,
                    outer: tv.outer,
                    taint: tv.effective(),
                })
                .collect();
            self.push_outer_param_fn_call(
                cur_nid as usize,
                OuterParamFnCall {
                    owner_nid: oc.owner_nid,
                    fn_param: oc.fn_param,
                    field_path: oc.field_path,
                    args: fwd_args,
                },
            );
        }
    }
}

pub(super) fn instantiate_slot(
    slot: &MappedArgSlot,
    callee_slots: &[MappedArgSlot],
    depth: u8,
) -> MappedArgSlot {
    let mut val = slot.val.strip_param_masks();
    let mut expr = slot.expr;
    let mut pun_def = slot.pun_def;
    let mut src_path = slot.src_path.clone();
    let mut span = slot.span;
    let mut carried_env = slot.carried_env.as_deref().and_then(|ce| {
        let inst = ce.instantiate_with_slots(callee_slots, depth + 1);
        (!inst.is_empty()).then(|| Box::new(inst))
    });
    if slot.val.param_mask != 0 && !callee_slots.is_empty() {
        let mut matched_val = TaintVal::CLEAN;
        let mut matched_one: Option<&MappedArgSlot> = None;
        let mut match_count = 0usize;
        for (p, cs) in callee_slots.iter().enumerate() {
            if (slot.val.param_mask >> p.min(63)) & 1 != 0 {
                matched_val = matched_val.join(cs.val);
                if matched_one.is_none() {
                    matched_one = Some(cs);
                }
                match_count += 1;
            }
        }
        if match_count > 0 {
            val = val.join(matched_val);
            if match_count == 1
                && let Some(cs) = matched_one
            {
                expr = cs.expr;
                pun_def = cs.pun_def;
                let mut combined = cs.src_path.clone();
                combined.extend_from_slice(&slot.src_path);
                src_path = combined;
                span = cs.span;
                if let Some(ce) = &cs.carried_env {
                    let proj = ce.project_path(&slot.src_path);
                    if !proj.is_empty() {
                        carried_env = Some(Box::new(proj));
                    }
                }
            }
        }
    }
    MappedArgSlot {
        expr,
        pun_def,
        src_path,
        val,
        span,
        carried_env,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn instantiate_slot_covers_zero_multi_and_empty_proj_matches() {
        let mut inner = PathClosureEnv::default();
        inner.push_direct(ClosureBinding {
            owner: 1,
            slots: Vec::new(),
        });
        let mut carried = PathClosureEnv::default();
        carried.attach_under_path(&[SymId(1)], &inner);
        let mut s0 = MappedArgSlot::plain(None, None, TaintVal::CLEAN, Span::synthetic());
        s0.carried_env = Some(Box::new(carried));
        let s1 = MappedArgSlot::plain(None, None, TaintVal::CLEAN, Span::synthetic());
        let s2 = MappedArgSlot::plain(None, None, TaintVal::CLEAN, Span::synthetic());
        let callee_slots = [s0, s1, s2];
        let mut multi = MappedArgSlot::plain(None, None, TaintVal::CLEAN, Span::synthetic());
        multi.val.param_mask = 0b110;
        assert_eq!(instantiate_slot(&multi, &callee_slots, 0).val.param_mask, 0);
        let mut miss = MappedArgSlot::plain(None, None, TaintVal::CLEAN, Span::synthetic());
        miss.val.param_mask = 1 << 5;
        assert_eq!(instantiate_slot(&miss, &callee_slots, 0).val.param_mask, 0);
        let mut proj = MappedArgSlot::plain(None, None, TaintVal::CLEAN, Span::synthetic());
        proj.val.param_mask = 1 << 0;
        proj.src_path = vec![SymId(99)];
        assert!(
            instantiate_slot(&proj, &callee_slots, 0)
                .carried_env
                .is_none()
        );
    }
}
