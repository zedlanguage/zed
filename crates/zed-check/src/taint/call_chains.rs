//! Chained indirect call-return tracking (`CallChainMap`, `ParamCallChain`)
//! and return-target collection for multi-hop thunks/curried callables (`R6-R9-U4`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{CallArg, ExprId};

use super::analyze::TaintBuilder;
use super::closure_env::{
    ClosureEnvMap, EnvId, OuterParamFnCall, OuterParamFnCallArg, ParamFnCall, ParamFnCallArg,
    SlotSetId, instantiate_outer_arg,
};
use super::closure_env_ret::collect_owner_slots;
use super::dispatch_work::{DispatchCtx, DispatchTask};
use super::param_mask::{OuterCaptures, ParamMask};
use super::sink_unresolved::{MappedArgSlot, ResolvedCallArg};
use super::sinks::TaintViolation;
use super::transfer::TaintVal;

/// Tracks a value produced by calling a parameter (or outer-captured parameter)
/// callable one or more times (`local d = t(); d(x)` / `t()(x)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct ParamCallChain {
    pub(super) owner_nid: Option<u32>,
    pub(super) fn_param_mask: ParamMask,
    pub(super) field_path: Vec<SymId>,
    pub(super) prior_steps: Vec<Vec<ParamFnCallArg>>,
}

/// Per-evaluation map tracking call-return origins across expressions and locals.
#[derive(Default)]
pub(super) struct CallChainMap {
    pub(super) expr_chain: FastHashMap<u32, ParamCallChain>,
    pub(super) local_chain: FastHashMap<DefId, ParamCallChain>,
}

impl CallChainMap {
    pub(super) fn copy_expr_to_expr(&mut self, from: ExprId, to: ExprId) {
        if let Some(c) = self.expr_chain.get(&from.0).cloned() {
            self.expr_chain.insert(to.0, c);
        }
    }

    pub(super) fn copy_expr_to_local(&mut self, from: ExprId, to: DefId) {
        if let Some(c) = self.expr_chain.get(&from.0).cloned() {
            self.local_chain.insert(to, c);
        }
    }

    pub(super) fn copy_local_to_expr(&mut self, from: DefId, to: ExprId) {
        if let Some(c) = self.local_chain.get(&from).cloned() {
            self.expr_chain.insert(to.0, c);
        }
    }

    pub(super) fn get_expr_or_def(
        &self,
        expr: Option<ExprId>,
        pun_def: Option<DefId>,
    ) -> Option<&ParamCallChain> {
        if let Some(e) = expr {
            self.expr_chain.get(&e.0)
        } else if let Some(d) = pun_def {
            self.local_chain.get(&d)
        } else {
            None
        }
    }
}

impl TaintBuilder<'_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "records initial ParamCallChain entry for a parameter call result"
    )]
    pub(super) fn seed_call_chain(
        &self,
        call_eid: ExprId,
        owner_nid: Option<u32>,
        fn_param_mask: ParamMask,
        field_path: Vec<SymId>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        call_chains: &mut CallChainMap,
    ) {
        let step = self.scatter_cur_call_args(build_param_call_args(args.len(), arg_vals));
        call_chains.expr_chain.insert(
            call_eid.0,
            ParamCallChain {
                owner_nid,
                fn_param_mask,
                field_path,
                prior_steps: vec![step],
            },
        );
    }

    pub(super) fn extend_and_record_call_chain(
        &mut self,
        call_eid: ExprId,
        mut chain: ParamCallChain,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        call_chains: &mut CallChainMap,
    ) -> ParamMask {
        let next_step = self.scatter_cur_call_args(build_param_call_args(args.len(), arg_vals));
        let first_step = chain.prior_steps.first().cloned().unwrap_or_default();
        let mut chained_args: Vec<Vec<ParamFnCallArg>> =
            chain.prior_steps.iter().skip(1).cloned().collect();
        chained_args.push(next_step.clone());
        if self.record_flows
            && let Some(cur_nid) = self.cur_eval_nid
        {
            self.record_extended_chain_calls(cur_nid as usize, &chain, &first_step, &chained_args);
        }
        let ret_mask = if chain.owner_nid.is_none() {
            chain.fn_param_mask.clone()
        } else {
            ParamMask::EMPTY
        };
        chain.prior_steps.push(next_step);
        call_chains.expr_chain.insert(call_eid.0, chain);
        ret_mask
    }

    fn record_extended_chain_calls(
        &mut self,
        cur_nid: usize,
        chain: &ParamCallChain,
        first_step: &[ParamFnCallArg],
        chained_args: &[Vec<ParamFnCallArg>],
    ) {
        let mut params = Vec::new();
        chain.fn_param_mask.for_each_bit(|p| params.push(p));
        for fn_param in params {
            if let Some(owner) = chain.owner_nid {
                let o_first: Vec<OuterParamFnCallArg> =
                    first_step.iter().map(param_arg_to_outer).collect();
                let o_chain: Vec<Vec<OuterParamFnCallArg>> = chained_args
                    .iter()
                    .map(|s| s.iter().map(param_arg_to_outer).collect())
                    .collect();
                self.push_outer_param_fn_call(
                    cur_nid,
                    OuterParamFnCall {
                        owner_nid: owner,
                        fn_param,
                        field_path: chain.field_path.clone(),
                        args: o_first,
                        chained_args: o_chain,
                    },
                );
            } else {
                self.push_param_fn_call(
                    cur_nid,
                    ParamFnCall {
                        fn_param,
                        field_path: chain.field_path.clone(),
                        args: first_step.to_vec(),
                        chained_args: chained_args.to_vec(),
                    },
                );
            }
        }
    }

    pub(super) fn forward_call_chain_slot(
        &mut self,
        chain: &ParamCallChain,
        resolved_args: &[ResolvedCallArg],
        remaining_chain: &[Vec<ResolvedCallArg>],
    ) {
        let Some(cur_nid) = self.cur_eval_nid else {
            return;
        };
        let to_arg = |r: &ResolvedCallArg| ParamFnCallArg {
            label: None,
            param_mask: r.slot.val.param_mask.clone(),
            taint: r.slot.val.effective(),
        };
        let first_step = chain.prior_steps.first().cloned().unwrap_or_default();
        let mut chained: Vec<Vec<ParamFnCallArg>> =
            chain.prior_steps.iter().skip(1).cloned().collect();
        chained.push(resolved_args.iter().map(to_arg).collect());
        for extra in remaining_chain {
            chained.push(extra.iter().map(to_arg).collect());
        }
        let mut params = Vec::new();
        chain.fn_param_mask.for_each_bit(|p| params.push(p));
        for fn_param in params {
            self.push_param_fn_call(
                cur_nid as usize,
                ParamFnCall {
                    fn_param,
                    field_path: chain.field_path.clone(),
                    args: first_step.clone(),
                    chained_args: chained.clone(),
                },
            );
        }
    }

    pub(super) fn collect_chain_return_targets(
        &mut self,
        tid: usize,
        slot_env_proj: Option<EnvId>,
        cb_slots: SlotSetId,
    ) -> (Vec<String>, Vec<u32>, Option<EnvId>) {
        let tid_u32 = tid as u32;
        let mut ret_sinks = self
            .flows
            .fn_ret_sinks
            .get(&tid_u32)
            .cloned()
            .unwrap_or_default();
        let mut ret_fns = self
            .flows
            .fn_ret_fns
            .get(&tid_u32)
            .cloned()
            .unwrap_or_default();
        let mut ret_env: Option<EnvId> = None;
        if let Some(&stored) = self.node_ret_closure_env.get(tid)
            && !stored.is_empty()
        {
            let inst = self.env_arena.instantiate(stored, cb_slots);
            self.env_arena.merge_opt(&mut ret_env, inst);
        }
        if let Some(parent_env) = slot_env_proj
            && !ret_fns.is_empty()
        {
            self.env_arena.merge_opt(&mut ret_env, parent_env);
        }
        if !self.returns_capturing_closure(tid_u32).is_empty() {
            let bind_env = self.env_arena.single_direct(tid_u32, cb_slots);
            self.env_arena.merge_opt(&mut ret_env, bind_env);
        }
        self.merge_chain_pflow_targets(
            tid_u32,
            cb_slots,
            &mut ret_sinks,
            &mut ret_fns,
            &mut ret_env,
        );
        (ret_sinks, ret_fns, ret_env)
    }

    fn merge_chain_pflow_targets(
        &mut self,
        tid_u32: u32,
        cb_slots: SlotSetId,
        ret_sinks: &mut Vec<String>,
        ret_fns: &mut Vec<u32>,
        ret_env: &mut Option<EnvId>,
    ) {
        let Some(pflows) = self.flows.fn_ret_param_flows.get(&tid_u32).cloned() else {
            return;
        };
        for rf in pflows.into_vec() {
            if !rf.dst_path.is_empty() {
                continue;
            }
            let Some(arg_slot) = self.env_arena.slots(cb_slots).get(rf.param_idx).cloned() else {
                continue;
            };
            if rf.src_path.is_empty() && arg_slot.src_path.is_empty() {
                self.collect_slot_sinks(&arg_slot, ret_sinks);
                self.collect_slot_fn_targets(&arg_slot, ret_fns);
            } else {
                self.collect_slot_path_flows(&arg_slot, &rf.src_path, ret_sinks, ret_fns);
            }
            if let Some(ce) = arg_slot.carried_env {
                let mut combined = arg_slot.src_path;
                combined.extend_from_slice(&rf.src_path);
                let proj = self.env_arena.project(ce, &combined);
                self.env_arena.merge_opt(ret_env, proj);
            }
        }
    }

    pub(super) fn build_resolved_cb_slots(
        &mut self,
        resolved_args: &[ResolvedCallArg],
        closure_envs: &ClosureEnvMap,
    ) -> SlotSetId {
        let slots: Vec<MappedArgSlot> = resolved_args
            .iter()
            .map(|arg| {
                let mut slot = arg.slot.clone();
                if slot.carried_env.is_none() {
                    slot.carried_env =
                        self.lookup_closure_env(closure_envs, slot.expr, slot.pun_def);
                }
                slot
            })
            .collect();
        self.env_arena.alloc_slots(slots)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "dispatches outer param calls for one callee against its captured env"
    )]
    pub(super) fn step_outer_calls_task(
        &mut self,
        callee_nid: usize,
        env: Option<EnvId>,
        callee_slots: SlotSetId,
        callee_span: Span,
        flows_ret: bool,
        ctx: &DispatchCtx<'_>,
        work: &mut Vec<DispatchTask>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let Some(ocalls) = self.node_outer_param_fn_calls.get(callee_nid).cloned() else {
            return TaintVal::CLEAN;
        };
        let mut ret_out = TaintVal::CLEAN;
        for oc in ocalls {
            let resolved_args: Vec<ResolvedCallArg> = oc
                .args
                .iter()
                .map(|a| {
                    instantiate_outer_arg(
                        &mut self.env_arena,
                        a,
                        callee_slots,
                        env,
                        self.cur_eval_nid,
                        callee_span,
                    )
                })
                .collect();
            let remaining_chain: Vec<Vec<ResolvedCallArg>> = oc
                .chained_args
                .iter()
                .map(|step| {
                    step.iter()
                        .map(|a| {
                            instantiate_outer_arg(
                                &mut self.env_arena,
                                a,
                                callee_slots,
                                env,
                                self.cur_eval_nid,
                                callee_span,
                            )
                        })
                        .collect()
                })
                .collect();
            if Some(oc.owner_nid) == self.cur_eval_nid {
                let lifted = self.lift_outer_call_to_owner(oc, &resolved_args, &remaining_chain);
                ret_out.param_mask.union_assign(&lifted);
                continue;
            }
            let mut matched = Vec::new();
            if let Some(e) = env {
                collect_owner_slots(&mut self.env_arena, e, oc.owner_nid, &mut matched);
            }
            if matched.is_empty() {
                self.forward_outer_call_to_cur(oc, &resolved_args, &remaining_chain);
                continue;
            }
            for bound_slots in matched {
                if let Some(fn_slot) = self.env_arena.slots(bound_slots).get(oc.fn_param).cloned() {
                    self.enqueue_resolved_slot(
                        &oc.field_path,
                        &fn_slot,
                        resolved_args.clone(),
                        remaining_chain.clone(),
                        flows_ret,
                        ctx,
                        work,
                        violations.as_deref_mut(),
                    );
                }
            }
        }
        ret_out
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "propagates returned sinks, fns, and closure environments across chained indirect calls"
    )]
    pub(super) fn enqueue_returned_chain_step(
        &mut self,
        tid: usize,
        fn_slot: &MappedArgSlot,
        slot_env_proj: Option<EnvId>,
        cb_slots: SlotSetId,
        next_args: &[ResolvedCallArg],
        tail_chain: &[Vec<ResolvedCallArg>],
        flows_ret: bool,
        ctx: &DispatchCtx<'_>,
        work: &mut Vec<DispatchTask>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let (ret_sinks, ret_fns, ret_env) =
            self.collect_chain_return_targets(tid, slot_env_proj, cb_slots);
        let next_labels: Vec<Option<SymId>> = vec![None; next_args.len()];
        for sink_name in &ret_sinks {
            self.check_hof_sink_call(
                sink_name,
                &next_labels,
                next_args,
                fn_slot.span,
                ctx.summaries,
                ctx.expr_vals,
                violations.as_deref_mut(),
            );
        }
        for ret_nid in ret_fns {
            if ret_sinks
                .iter()
                .any(|s| s == &self.nodes[ret_nid as usize].name)
            {
                continue;
            }
            let ret_slot = MappedArgSlot {
                expr: None,
                pun_def: None,
                src_path: Vec::new(),
                val: TaintVal::CLEAN,
                span: fn_slot.span,
                carried_env: ret_env,
            };
            work.push(DispatchTask::Target {
                tid: ret_nid as usize,
                fn_slot: ret_slot,
                slot_env_proj: ret_env,
                resolved_args: next_args.to_vec(),
                remaining_chain: tail_chain.to_vec(),
                flows_ret,
            });
        }
    }
}

impl TaintBuilder<'_> {
    pub(super) fn cur_call_indirect_perm(&self, arg_len: usize) -> Option<&[usize]> {
        self.indirect_arg_orders?
            .get(&self.cur_call_eid?)
            .filter(|p| p.len() == arg_len)
            .map(Vec::as_slice)
    }

    pub(super) fn call_arg_param_indices(
        &self,
        meta: &super::analyze::CallableMeta,
        args: &[CallArg],
        param_offset: usize,
        positional: bool,
    ) -> Vec<usize> {
        if let Some(perm) = self.cur_call_indirect_perm(args.len()) {
            return perm.iter().map(|&slot| param_offset + slot).collect();
        }
        super::sink_demand::map_call_arg_param_indices_mode(meta, args, param_offset, positional)
    }

    pub(super) fn scatter_cur_call_args<T: Clone>(&self, items: Vec<T>) -> Vec<T> {
        let Some(perm) = self.cur_call_indirect_perm(items.len()) else {
            return items;
        };
        let mut ordered = items.clone();
        for (&slot, item) in perm.iter().zip(items) {
            if let Some(dst) = ordered.get_mut(slot) {
                *dst = item;
            }
        }
        ordered
    }
}

fn build_param_call_args(count: usize, arg_vals: &[TaintVal]) -> Vec<ParamFnCallArg> {
    (0..count)
        .map(|pos| {
            let av = arg_vals.get(pos).unwrap_or(&TaintVal::CLEAN);
            ParamFnCallArg {
                label: None,
                param_mask: av.param_mask.clone(),
                taint: av.effective(),
            }
        })
        .collect()
}

fn param_arg_to_outer(a: &ParamFnCallArg) -> OuterParamFnCallArg {
    OuterParamFnCallArg {
        label: a.label,
        param_mask: a.param_mask.clone(),
        outer: OuterCaptures::EMPTY,
        taint: a.taint,
    }
}
