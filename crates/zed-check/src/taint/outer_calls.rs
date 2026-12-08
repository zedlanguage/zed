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
    ClosureEnvMap, ParamFnCall, ParamFnCallArg, instantiate_outer_arg, same_outer_call_shape,
    strip_outer_owner,
};
pub(super) use super::closure_env::{OuterParamFnCall, OuterParamFnCallArg};
use super::hof_carry::{OuterCaptures, param_bit};
use super::lattice::TaintSet;
use super::param_flow::ParamPathBind;
use super::sink_unresolved::MappedArgSlot;
use super::sinks::TaintViolation;
use super::transfer::TaintVal;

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
                    label: arg.label,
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

    /// Returns `true` iff any closure returned by `callee_nid` captures outer
    /// values or outer parameter calls owned by `callee_nid`.
    pub(super) fn returns_capturing_closure(&self, callee_nid: u32) -> Vec<u32> {
        let mut out = Vec::new();
        let mut check_nid = |lnid: u32| {
            let idx = lnid as usize;
            let has_outer_call = self
                .node_outer_param_fn_calls
                .get(idx)
                .is_some_and(|v| v.iter().any(|c| c.owner_nid == callee_nid));
            let has_cap = self
                .node_captured_pmask
                .get(idx)
                .is_some_and(|c| c.slots.iter().flatten().any(|&(o, _)| o == callee_nid));
            if (has_outer_call || has_cap) && !out.contains(&lnid) {
                out.push(lnid);
            }
        };
        if let Some(fns) = self.flows.fn_ret_fns.get(&callee_nid) {
            for &f in fns {
                check_nid(f);
            }
        }
        if let Some(ff) = self.flows.fn_ret_field_fns.get(&callee_nid) {
            for (_, fns) in ff.iter() {
                for &f in fns {
                    check_nid(f);
                }
            }
        }
        out
    }

    /// Records captured argument slots in `closure_envs` when calling `callee_nid`
    /// returns a closure capturing `callee_nid`'s parameters (`wrap(mysink)`, `konst(u)`),
    /// and forwards multi-hop wrapper captures (`wrap2(g) = wrap(g)`).
    #[expect(
        clippy::too_many_arguments,
        reason = "records returned closure capture env and forwards multi-hop wrapper outer calls"
    )]
    pub(super) fn record_returned_closure_env(
        &mut self,
        call_eid: ExprId,
        callee_nid: usize,
        receiver_expr: Option<ExprId>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        param_offset: usize,
        recv_span: Span,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &mut ClosureEnvMap,
    ) {
        let ret_lams = self.returns_capturing_closure(callee_nid as u32);
        if ret_lams.is_empty() {
            return;
        }
        let (slots, _) = self.build_mapped_slots(
            callee_nid,
            call_eid,
            receiver_expr,
            args,
            arg_vals,
            param_offset,
            recv_span,
            summaries,
        );
        closure_envs.push_expr_binding(call_eid, callee_nid as u32, slots.clone());
        if self.record_flows
            && let Some(cur_nid) = self.cur_eval_nid
        {
            self.forward_returned_closure_captures(cur_nid, callee_nid as u32, &ret_lams, &slots);
            self.forward_returned_closure_outer_calls(
                cur_nid,
                callee_nid as u32,
                &ret_lams,
                &slots,
                param_paths,
                expr_vals,
            );
        }
    }

    fn forward_returned_closure_outer_calls(
        &mut self,
        cur_nid: u32,
        callee_nid: u32,
        ret_lams: &[u32],
        slots: &[MappedArgSlot],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) {
        for &lnid in ret_lams {
            let ocalls = self.node_outer_param_fn_calls[lnid as usize].clone();
            for oc in ocalls {
                if oc.owner_nid != callee_nid {
                    continue;
                }
                let Some(slot) = slots.get(oc.fn_param) else {
                    continue;
                };
                let access = if let Some(e) = slot.expr {
                    self.extract_param_field_access(e, param_paths, expr_vals)
                } else {
                    (slot.val.param_mask != 0).then_some((slot.val.param_mask, Vec::new()))
                };
                let Some((pmask, mut prefix)) = access else {
                    continue;
                };
                prefix.extend_from_slice(&slot.src_path);
                prefix.extend_from_slice(&oc.field_path);
                for p in 0..64 {
                    if (pmask >> p) & 1 != 0 {
                        self.push_outer_param_fn_call(
                            lnid as usize,
                            OuterParamFnCall {
                                owner_nid: cur_nid,
                                fn_param: p,
                                field_path: prefix.clone(),
                                args: oc.args.clone(),
                            },
                        );
                    }
                }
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
        let env = callee_expr.and_then(|e| closure_envs.expr_env.get(&e.0));
        for (owner_nid, mask) in cap.slots.into_iter().flatten() {
            if Some(owner_nid) == self.cur_eval_nid {
                continue;
            }
            let mut matched_any = false;
            if let Some(entries) = env {
                for (_, owner_slots) in entries.iter().filter(|(o, _)| *o == owner_nid) {
                    matched_any = true;
                    for (p, slot) in owner_slots.iter().enumerate() {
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
    /// `wrap(mysink)(u)`, `(R(f: mysink).g)(u)`).
    #[expect(
        clippy::too_many_arguments,
        reason = "outer param-call dispatcher lifts calls into enclosing owners or dispatches against captured env slots"
    )]
    pub(super) fn apply_callee_outer_param_calls(
        &mut self,
        callee_nid: usize,
        callee_expr: Option<ExprId>,
        callee_slots: &[MappedArgSlot],
        callee_span: Span,
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &ClosureEnvMap,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        if self
            .node_outer_param_fn_calls
            .get(callee_nid)
            .is_none_or(Vec::is_empty)
        {
            return TaintVal::CLEAN;
        }
        let ocalls = self.node_outer_param_fn_calls[callee_nid].clone();
        let env = callee_expr
            .and_then(|e| closure_envs.expr_env.get(&e.0))
            .cloned();
        let mut ret_out = TaintVal::CLEAN;
        for oc in ocalls {
            let resolved_args: Vec<(Option<SymId>, TaintVal, Option<ExprId>, Span)> = oc
                .args
                .iter()
                .map(|a| {
                    instantiate_outer_arg(
                        a,
                        callee_slots,
                        env.as_deref(),
                        self.cur_eval_nid,
                        callee_span,
                    )
                })
                .collect();
            if Some(oc.owner_nid) == self.cur_eval_nid {
                ret_out.param_mask |= self.lift_outer_call_to_owner(oc, &resolved_args);
            } else {
                let mut matched_any = false;
                if let Some(entries) = env.as_deref() {
                    let synth_call = ParamFnCall {
                        fn_param: oc.fn_param,
                        field_path: oc.field_path.clone(),
                        args: Vec::new(),
                    };
                    for (_, owner_slots) in entries.iter().filter(|(o, _)| *o == oc.owner_nid) {
                        matched_any = true;
                        if let Some(fn_slot) = owner_slots.get(oc.fn_param) {
                            ret_out = ret_out.join(self.dispatch_resolved_param_fn_slot(
                                &synth_call,
                                fn_slot,
                                &resolved_args,
                                true,
                                in_cs,
                                summaries,
                                param_paths,
                                expr_vals,
                                closure_envs,
                                violations.as_deref_mut(),
                            ));
                        }
                    }
                }
                if !matched_any {
                    self.forward_outer_call_to_cur(oc, &resolved_args);
                }
            }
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
