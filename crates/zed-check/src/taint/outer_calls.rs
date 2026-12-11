//! Outer-captured higher-order parameter calls (`OuterParamFnCall`),
//! chained indirect call-return tracking (`CallChainMap`),
//! closure capture reading, and arena-shared slot instantiation (`R6-R9-U4`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_syntax::ast::{CallArg, Expr, ExprId};

use super::analyze::{TaintBuilder, TaintNodeKey};
pub(super) use super::call_chains::CallChainMap;
use super::closure_env::{
    ClosureEnvArena, ClosureEnvMap, EnvId, ParamFnCall, ParamFnCallArg, SlotSetId,
    same_outer_call_shape,
};
pub(super) use super::closure_env::{OuterParamFnCall, OuterParamFnCallArg};
use super::closure_env_ret::collect_owner_slots;
use super::lattice::TaintSet;
use super::param_flow::ParamPathBind;
use super::param_mask::{OuterCaptures, ParamMask};
use super::sink_unresolved::{MappedArgSlot, ResolvedCallArg};
use super::transfer::TaintVal;

impl TaintBuilder<'_> {
    /// Records direct, chained-return (`force`), or outer-captured parameter
    /// calls for `callee`, returning the `cur_eval_nid` parameter mask of any
    /// parameter-derived branch so return flow is preserved.
    #[expect(
        clippy::too_many_arguments,
        reason = "callee param-call recorder handles direct, chained, mixed-branch, field-path, and outer calls"
    )]
    pub(super) fn record_callee_param_calls(
        &mut self,
        call_eid: ExprId,
        callee: ExprId,
        callee_val: &TaintVal,
        targets_empty: bool,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        call_chains: &mut CallChainMap,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> ParamMask {
        if let Some(prev_chain) = call_chains.expr_chain.get(&callee.0).cloned() {
            return self.extend_and_record_call_chain(
                call_eid,
                prev_chain,
                args,
                arg_vals,
                call_chains,
            );
        }
        if !targets_empty && callee_val.param_mask.is_empty() && callee_val.outer.is_empty() {
            return ParamMask::EMPTY;
        }
        let Some(cur_nid) = self.cur_eval_nid else {
            return ParamMask::EMPTY;
        };
        let effective_owner = self.param_owner_for_node(cur_nid);
        let flow = self.eval_expr_flow_in(callee, Some(effective_owner));
        if !flow.param_refs.is_empty() {
            return self.record_flow_param_refs(
                call_eid,
                effective_owner,
                flow.param_refs,
                args,
                arg_vals,
                call_chains,
            );
        }
        if !targets_empty {
            return ParamMask::EMPTY;
        }
        self.record_fallback_param_calls(
            call_eid,
            callee,
            callee_val,
            args,
            arg_vals,
            param_paths,
            call_chains,
            expr_vals,
        )
    }

    fn record_flow_param_refs(
        &mut self,
        call_eid: ExprId,
        effective_owner: u32,
        param_refs: Vec<super::param_flow::ParamFlowRef>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        call_chains: &mut CallChainMap,
    ) -> ParamMask {
        let mut extra_pmask = ParamMask::EMPTY;
        let mut local_mask = ParamMask::EMPTY;
        let mut local_path: Option<Vec<SymId>> = None;
        let mut outer_chain: Option<(u32, usize, Vec<SymId>)> = None;
        for r in param_refs {
            if r.owner_nid == effective_owner {
                let bit = ParamMask::single(r.param_idx);
                extra_pmask.union_assign(&bit);
                local_mask.union_assign(&bit);
                if local_path.is_none() {
                    local_path = Some(r.src_path.clone());
                }
                self.record_param_fn_call(&bit, r.src_path, args, arg_vals);
            } else {
                if outer_chain.is_none() {
                    outer_chain = Some((r.owner_nid, r.param_idx, r.src_path.clone()));
                }
                self.record_outer_param_fn_call(
                    r.owner_nid,
                    r.param_idx,
                    r.src_path,
                    args,
                    arg_vals,
                    Vec::new(),
                );
            }
        }
        if !local_mask.is_empty() {
            let p = local_path.unwrap_or_default();
            self.seed_call_chain(call_eid, None, local_mask, p, args, arg_vals, call_chains);
        } else if let Some((owner_nid, param_idx, path)) = outer_chain {
            let m = ParamMask::single(param_idx);
            self.seed_call_chain(
                call_eid,
                Some(owner_nid),
                m,
                path,
                args,
                arg_vals,
                call_chains,
            );
        }
        extra_pmask
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "fallback parameter call recorder handles field-path and outer-capture calls"
    )]
    fn record_fallback_param_calls(
        &mut self,
        call_eid: ExprId,
        callee: ExprId,
        callee_val: &TaintVal,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        call_chains: &mut CallChainMap,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> ParamMask {
        if let Some((pmask, fpath)) =
            self.extract_param_field_access(callee, param_paths, expr_vals)
        {
            self.record_param_fn_call(&pmask, fpath.clone(), args, arg_vals);
            self.seed_call_chain(
                call_eid,
                None,
                pmask.clone(),
                fpath,
                args,
                arg_vals,
                call_chains,
            );
            return pmask;
        }
        for (owner_nid, mask) in callee_val.outer.entries() {
            let mut ps = Vec::new();
            mask.for_each_bit(|p| ps.push(p));
            for p in ps {
                self.record_outer_param_fn_call(
                    *owner_nid,
                    p,
                    Vec::new(),
                    args,
                    arg_vals,
                    Vec::new(),
                );
            }
        }
        if let Some((owner_nid, mask)) = callee_val.outer.entries().first() {
            self.seed_call_chain(
                call_eid,
                Some(*owner_nid),
                mask.clone(),
                Vec::new(),
                args,
                arg_vals,
                call_chains,
            );
        }
        ParamMask::EMPTY
    }

    pub(super) fn forward_outer_slot_call(
        &mut self,
        outer: &OuterCaptures,
        field_path: &[SymId],
        resolved_args: &[ResolvedCallArg],
        remaining_chain: &[Vec<ResolvedCallArg>],
    ) {
        let Some(cur_nid) = self.cur_eval_nid else {
            return;
        };
        let to_oarg = |r: &ResolvedCallArg| OuterParamFnCallArg {
            label: None,
            param_mask: r.slot.val.param_mask.clone(),
            outer: r.slot.val.outer.clone(),
            taint: r.slot.val.effective(),
        };
        let fwd_args: Vec<OuterParamFnCallArg> = resolved_args.iter().map(to_oarg).collect();
        let fwd_chain: Vec<Vec<OuterParamFnCallArg>> = remaining_chain
            .iter()
            .map(|step| step.iter().map(to_oarg).collect())
            .collect();
        for (owner_nid, mask) in outer.entries() {
            let mut ps = Vec::new();
            mask.for_each_bit(|p| ps.push(p));
            for fn_param in ps {
                self.push_outer_param_fn_call(
                    cur_nid as usize,
                    OuterParamFnCall {
                        owner_nid: *owner_nid,
                        fn_param,
                        field_path: field_path.to_vec(),
                        args: fwd_args.clone(),
                        chained_args: fwd_chain.clone(),
                    },
                );
            }
        }
    }

    pub(super) fn record_outer_param_fn_call(
        &mut self,
        owner_nid: u32,
        fn_param: usize,
        field_path: Vec<SymId>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        chained_args: Vec<Vec<OuterParamFnCallArg>>,
    ) {
        if !self.record_flows {
            return;
        }
        let Some(cur_nid) = self.cur_eval_nid else {
            return;
        };
        let is_lam = matches!(self.nodes[cur_nid as usize].key, TaintNodeKey::Lambda(_));
        let raw_args: Vec<OuterParamFnCallArg> = args
            .iter()
            .enumerate()
            .map(|(pos, arg)| {
                let av = arg_vals.get(pos).unwrap_or(&TaintVal::CLEAN);
                let lam_param = is_lam && self.is_direct_node_param(cur_nid as usize, arg.value);
                OuterParamFnCallArg {
                    label: None,
                    param_mask: av.param_mask.clone(),
                    outer: av.outer.clone(),
                    taint: if lam_param {
                        TaintSet::CLEAN
                    } else {
                        av.effective()
                    },
                }
            })
            .collect();
        let call_args = self.scatter_cur_call_args(raw_args);
        self.push_outer_param_fn_call(
            cur_nid as usize,
            OuterParamFnCall {
                owner_nid,
                fn_param,
                field_path,
                args: call_args,
                chained_args,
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
                if self.flows.param_def_owner.get(d).is_some_and(|&(o, _)| o == nid as u32)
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
                for (es, ns) in existing.chained_args.iter_mut().zip(&call.chained_args) {
                    for (ea, na) in es.iter_mut().zip(ns) {
                        ea.taint = ea.taint.join(na.taint);
                    }
                }
            } else {
                list.push(call);
            }
        }
    }

    /// Joins captured-value taint from `closure_envs` into `call_val` when
    /// invoking `callee_nid` (`konst(u)()`, `(P(a: u).g)()`).
    pub(super) fn apply_closure_env_captures(
        &mut self,
        callee_nid: usize,
        callee_expr: Option<ExprId>,
        explicit_env: Option<EnvId>,
        callee_val: &TaintVal,
        closure_envs: &ClosureEnvMap,
        call_val: &mut TaintVal,
    ) {
        let Some(cap) = self.node_captured_pmask.get(callee_nid).cloned() else {
            return;
        };
        if cap.is_empty() {
            return;
        }
        let env = explicit_env
            .or_else(|| callee_expr.and_then(|e| closure_envs.expr_env.get(&e.0).copied()));
        let mut bound = Vec::new();
        for (owner_nid, mask) in cap.entries() {
            if Some(*owner_nid) == self.cur_eval_nid {
                continue;
            }
            bound.clear();
            if let Some(env_id) = env {
                collect_owner_slots(&mut self.env_arena, env_id, *owner_nid, &mut bound);
            }
            if !bound.is_empty() {
                for &b_slots_id in &bound {
                    let b_slots = self.env_arena.slots(b_slots_id);
                    mask.for_each_bit(|p| {
                        if let Some(slot) = b_slots.get(p) {
                            call_val.join_in_place(&slot.val);
                        }
                    });
                }
                call_val.outer = call_val.outer.without_owner(*owner_nid);
            } else if !self.is_ancestor_of(*owner_nid, self.cur_eval_nid.unwrap_or(u32::MAX)) {
                call_val.outer = call_val.outer.without_owner(*owner_nid);
                call_val.join_in_place(callee_val);
            }
        }
    }

    pub(super) fn lift_outer_call_to_owner(
        &mut self,
        oc: OuterParamFnCall,
        resolved_args: &[ResolvedCallArg],
        remaining_chain: &[Vec<ResolvedCallArg>],
    ) -> ParamMask {
        if self.record_flows {
            let to_arg = |r: &ResolvedCallArg| ParamFnCallArg {
                label: r.label,
                param_mask: r.slot.val.param_mask.clone(),
                taint: r.slot.val.effective(),
            };
            let lifted_args: Vec<ParamFnCallArg> = resolved_args.iter().map(to_arg).collect();
            let lifted_chain: Vec<Vec<ParamFnCallArg>> = remaining_chain
                .iter()
                .map(|step| step.iter().map(to_arg).collect())
                .collect();
            self.push_param_fn_call(
                oc.owner_nid as usize,
                ParamFnCall {
                    fn_param: oc.fn_param,
                    field_path: oc.field_path,
                    args: lifted_args,
                    chained_args: lifted_chain,
                },
            );
        }
        ParamMask::single(oc.fn_param)
    }

    pub(super) fn forward_outer_call_to_cur(
        &mut self,
        oc: OuterParamFnCall,
        resolved_args: &[ResolvedCallArg],
        remaining_chain: &[Vec<ResolvedCallArg>],
    ) {
        if self.record_flows
            && let Some(cur_nid) = self.cur_eval_nid
        {
            let to_oarg = |r: &ResolvedCallArg| OuterParamFnCallArg {
                label: r.label,
                param_mask: r.slot.val.param_mask.clone(),
                outer: r.slot.val.outer.clone(),
                taint: r.slot.val.effective(),
            };
            let fwd_args: Vec<OuterParamFnCallArg> = resolved_args.iter().map(to_oarg).collect();
            let fwd_chain: Vec<Vec<OuterParamFnCallArg>> = remaining_chain
                .iter()
                .map(|step| step.iter().map(to_oarg).collect())
                .collect();
            self.push_outer_param_fn_call(
                cur_nid as usize,
                OuterParamFnCall {
                    owner_nid: oc.owner_nid,
                    fn_param: oc.fn_param,
                    field_path: oc.field_path,
                    args: fwd_args,
                    chained_args: fwd_chain,
                },
            );
        }
    }
}

/// Instantiates a single [`MappedArgSlot`] against `callee_slots` using `O(1)`
/// arena-shared or lazy-substituted `carried_env` and exact [`ParamMask`] bit
/// iteration (`R6-R9-U4`).
pub(super) fn instantiate_slot_id(
    arena: &mut ClosureEnvArena,
    slot: &MappedArgSlot,
    callee_slots: SlotSetId,
) -> MappedArgSlot {
    let mut val = slot.val.strip_param_masks();
    let mut expr = slot.expr;
    let mut pun_def = slot.pun_def;
    let mut src_path = slot.src_path.clone();
    let mut span = slot.span;
    let mut carried_env = slot.carried_env.and_then(|ce| {
        let inst = arena.instantiate(ce, callee_slots);
        (!inst.is_empty()).then_some(inst)
    });
    if !slot.val.param_mask.is_empty() && !arena.slots(callee_slots).is_empty() {
        let mut matched_val = TaintVal::CLEAN;
        let mut matched_one: Option<MappedArgSlot> = None;
        let mut match_count = 0usize;
        {
            let cslots = arena.slots(callee_slots);
            slot.val.param_mask.for_each_bit(|p| {
                if let Some(cs) = cslots.get(p) {
                    matched_val.join_in_place(&cs.val);
                    if matched_one.is_none() {
                        matched_one = Some(cs.clone());
                    }
                    match_count += 1;
                }
            });
        }
        if match_count > 0 {
            val.join_in_place(&matched_val);
            if match_count == 1
                && let Some(cs) = matched_one
            {
                expr = cs.expr;
                pun_def = cs.pun_def;
                let mut combined = cs.src_path;
                combined.extend_from_slice(&slot.src_path);
                src_path = combined;
                span = cs.span;
                if let Some(ce) = cs.carried_env {
                    let proj = arena.project(ce, &slot.src_path);
                    arena.merge_opt(&mut carried_env, proj);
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
