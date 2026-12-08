//! Strictly iterative higher-order parameter-call, outer-captured closure, and
//! chained-return callable dispatcher (`force(() -> mysink, u)`, `wrap^n(mysink)(u)`,
//! `curry(mysink)("x")(u)`) with cycle/DAG memoization and zero arbitrary depth
//! cutoffs (`R6-R9-U4`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::ExprId;

use super::TaintSummary;
use super::analyze::TaintBuilder;
use super::call_chains::CallChainMap;
use super::closure_env::{ClosureEnvMap, EnvId, ParamFnCall, SlotSetId};
use super::hof_carry::gather_call_arg;
use super::param_flow::ParamPathBind;
use super::sink_unresolved::{MappedArgSlot, ResolvedCallArg};
use super::sinks::TaintViolation;
use super::transfer::TaintVal;

#[derive(Clone, Copy, PartialEq, Eq, Hash)]
struct OuterVisitKey {
    callee_nid: usize,
    env: Option<EnvId>,
    callee_slots: SlotSetId,
    flows_ret: bool,
}

#[derive(PartialEq, Eq, Hash)]
struct TargetVisitKey {
    tid: usize,
    env: Option<EnvId>,
    flows_ret: bool,
    fn_slot: MappedArgSlot,
    resolved_args: Vec<ResolvedCallArg>,
    remaining_chain: Vec<Vec<ResolvedCallArg>>,
}

#[derive(Default)]
struct DispatchVisited {
    outers: FastHashSet<OuterVisitKey>,
    targets: FastHashSet<TargetVisitKey>,
}

pub(super) enum DispatchTask {
    ParamCall {
        call: ParamFnCall,
        slots: SlotSetId,
        flows_ret: bool,
    },
    OuterCalls {
        callee_nid: usize,
        env: Option<EnvId>,
        callee_slots: SlotSetId,
        callee_span: Span,
        flows_ret: bool,
    },
    Target {
        tid: usize,
        fn_slot: MappedArgSlot,
        slot_env_proj: Option<EnvId>,
        resolved_args: Vec<ResolvedCallArg>,
        remaining_chain: Vec<Vec<ResolvedCallArg>>,
        flows_ret: bool,
    },
}

pub(super) struct DispatchCtx<'a> {
    pub(super) in_cs: bool,
    pub(super) summaries: &'a [TaintSummary],
    pub(super) param_paths: &'a FastHashMap<DefId, ParamPathBind>,
    pub(super) call_chains: &'a CallChainMap,
    pub(super) expr_vals: &'a DenseMap<u32, TaintVal>,
    pub(super) closure_envs: &'a ClosureEnvMap,
}

impl TaintBuilder<'_> {
    #[expect(
        clippy::too_many_arguments,
        reason = "iterative entry point for ParamFnCall dispatch across mapped caller slots"
    )]
    pub(super) fn dispatch_param_fn_call(
        &mut self,
        call: &ParamFnCall,
        slots: SlotSetId,
        flows_ret: bool,
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        call_chains: &CallChainMap,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &ClosureEnvMap,
        violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let ctx = DispatchCtx {
            in_cs,
            summaries,
            param_paths,
            call_chains,
            expr_vals,
            closure_envs,
        };
        let work = vec![DispatchTask::ParamCall {
            call: call.clone(),
            slots,
            flows_ret,
        }];
        self.run_dispatch_worklist(work, &ctx, violations)
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "iterative entry point for OuterParamFnCall dispatch against captured closure envs"
    )]
    pub(super) fn apply_callee_outer_param_calls(
        &mut self,
        callee_nid: usize,
        callee_expr: Option<ExprId>,
        explicit_env: Option<EnvId>,
        callee_slots: SlotSetId,
        callee_span: Span,
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        call_chains: &CallChainMap,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &ClosureEnvMap,
        violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        if self
            .node_outer_param_fn_calls
            .get(callee_nid)
            .is_none_or(Vec::is_empty)
        {
            return TaintVal::CLEAN;
        }
        let env = explicit_env
            .or_else(|| callee_expr.and_then(|e| closure_envs.expr_env.get(&e.0).copied()));
        let ctx = DispatchCtx {
            in_cs,
            summaries,
            param_paths,
            call_chains,
            expr_vals,
            closure_envs,
        };
        let work = vec![DispatchTask::OuterCalls {
            callee_nid,
            env,
            callee_slots,
            callee_span,
            flows_ret: true,
        }];
        self.run_dispatch_worklist(work, &ctx, violations)
    }

    fn run_dispatch_worklist(
        &mut self,
        mut work: Vec<DispatchTask>,
        ctx: &DispatchCtx<'_>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let mut out = TaintVal::CLEAN;
        let mut visited = DispatchVisited::default();
        while let Some(task) = work.pop() {
            if let Some(ret) = self.run_one_dispatch_task(
                task,
                ctx,
                &mut work,
                &mut visited,
                violations.as_deref_mut(),
            ) {
                out.join_in_place(&ret);
            }
        }
        out
    }

    fn run_one_dispatch_task(
        &mut self,
        task: DispatchTask,
        ctx: &DispatchCtx<'_>,
        work: &mut Vec<DispatchTask>,
        visited: &mut DispatchVisited,
        violations: Option<&mut Vec<TaintViolation>>,
    ) -> Option<TaintVal> {
        match task {
            DispatchTask::ParamCall {
                call,
                slots,
                flows_ret,
            } => {
                self.step_param_call_task(&call, slots, flows_ret, ctx, work, violations);
                None
            }
            DispatchTask::OuterCalls {
                callee_nid,
                env,
                callee_slots,
                callee_span,
                flows_ret,
            } => {
                let key = OuterVisitKey {
                    callee_nid,
                    env,
                    callee_slots,
                    flows_ret,
                };
                if !visited.outers.insert(key) {
                    return None;
                }
                let ret = self.step_outer_calls_task(
                    callee_nid,
                    env,
                    callee_slots,
                    callee_span,
                    flows_ret,
                    ctx,
                    work,
                    violations,
                );
                flows_ret.then_some(ret)
            }
            DispatchTask::Target {
                tid,
                fn_slot,
                slot_env_proj,
                resolved_args,
                remaining_chain,
                flows_ret,
            } => {
                let key = TargetVisitKey {
                    tid,
                    env: slot_env_proj,
                    flows_ret,
                    fn_slot,
                    resolved_args,
                    remaining_chain,
                };
                if visited.targets.contains(&key) {
                    return None;
                }
                let ret = self.step_target_task(
                    tid,
                    &key.fn_slot,
                    slot_env_proj,
                    &key.resolved_args,
                    &key.remaining_chain,
                    flows_ret,
                    ctx,
                    work,
                    violations,
                );
                visited.targets.insert(key);
                flows_ret.then_some(ret)
            }
        }
    }

    fn step_param_call_task(
        &mut self,
        call: &ParamFnCall,
        slots_id: SlotSetId,
        flows_ret: bool,
        ctx: &DispatchCtx<'_>,
        work: &mut Vec<DispatchTask>,
        violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let Some(fn_slot) = self.env_arena.slots(slots_id).get(call.fn_param).cloned() else {
            return;
        };
        let (resolved_args, remaining_chain) = {
            let slots = self.env_arena.slots(slots_id);
            let r_args: Vec<ResolvedCallArg> = call
                .args
                .iter()
                .map(|a| gather_call_arg(a, slots, fn_slot.span))
                .collect();
            let rem_chain: Vec<Vec<ResolvedCallArg>> = call
                .chained_args
                .iter()
                .map(|step| {
                    step.iter()
                        .map(|a| gather_call_arg(a, slots, fn_slot.span))
                        .collect()
                })
                .collect();
            (r_args, rem_chain)
        };
        self.enqueue_resolved_slot(
            &call.field_path,
            &fn_slot,
            resolved_args,
            remaining_chain,
            flows_ret,
            ctx,
            work,
            violations,
        );
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "resolves concrete sink and callable targets for one mapped slot and queues target tasks"
    )]
    pub(super) fn enqueue_resolved_slot(
        &mut self,
        field_path: &[SymId],
        fn_slot: &MappedArgSlot,
        resolved_args: Vec<ResolvedCallArg>,
        remaining_chain: Vec<Vec<ResolvedCallArg>>,
        flows_ret: bool,
        ctx: &DispatchCtx<'_>,
        work: &mut Vec<DispatchTask>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let labels: Vec<Option<SymId>> = vec![None; resolved_args.len()];
        let (mut sink_names, mut fn_nodes) = (Vec::new(), Vec::new());
        if field_path.is_empty() && fn_slot.src_path.is_empty() {
            self.collect_slot_sinks(fn_slot, &mut sink_names);
            self.collect_slot_fn_targets(fn_slot, &mut fn_nodes);
        } else {
            self.collect_slot_path_flows(fn_slot, field_path, &mut sink_names, &mut fn_nodes);
        }
        for sink_name in &sink_names {
            self.check_hof_sink_call(
                sink_name,
                &labels,
                &resolved_args,
                fn_slot.span,
                ctx.summaries,
                ctx.expr_vals,
                violations.as_deref_mut(),
            );
        }
        if self.record_flows {
            self.maybe_forward_slot_call(
                fn_slot,
                field_path,
                &resolved_args,
                &remaining_chain,
                ctx.param_paths,
                ctx.call_chains,
                ctx.expr_vals,
            );
        }
        let slot_env_proj = fn_slot
            .carried_env
            .or_else(|| self.lookup_closure_env(ctx.closure_envs, fn_slot.expr, fn_slot.pun_def))
            .and_then(|ce| {
                let mut combined = fn_slot.src_path.clone();
                combined.extend_from_slice(field_path);
                let proj = self.env_arena.project(ce, &combined);
                (!proj.is_empty()).then_some(proj)
            });
        for target_nid in fn_nodes {
            if sink_names
                .iter()
                .any(|s| s == &self.nodes[target_nid as usize].name)
            {
                continue;
            }
            work.push(DispatchTask::Target {
                tid: target_nid as usize,
                fn_slot: fn_slot.clone(),
                slot_env_proj,
                resolved_args: resolved_args.clone(),
                remaining_chain: remaining_chain.clone(),
                flows_ret,
            });
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "evaluates one concrete target contract, queues nested calls, and returns callback taint"
    )]
    fn step_target_task(
        &mut self,
        tid: usize,
        fn_slot: &MappedArgSlot,
        slot_env_proj: Option<EnvId>,
        resolved_args: &[ResolvedCallArg],
        remaining_chain: &[Vec<ResolvedCallArg>],
        flows_ret: bool,
        ctx: &DispatchCtx<'_>,
        work: &mut Vec<DispatchTask>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let labels: Vec<Option<SymId>> = vec![None; resolved_args.len()];
        self.check_hof_target_contract(
            tid,
            &labels,
            resolved_args,
            ctx.summaries,
            violations.as_deref_mut(),
        );
        self.enqueue_target_subtasks(
            tid,
            fn_slot,
            slot_env_proj,
            resolved_args,
            remaining_chain,
            flows_ret,
            ctx,
            work,
            violations,
        );
        if flows_ret && remaining_chain.is_empty() {
            self.eval_hof_callback_ret_val(
                tid,
                fn_slot.expr,
                slot_env_proj,
                &fn_slot.val,
                &labels,
                resolved_args,
                ctx.in_cs,
                ctx.summaries,
                ctx.closure_envs,
            )
        } else {
            TaintVal::CLEAN
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "queues outer, inner, and chained-return subtasks for a resolved target callable"
    )]
    fn enqueue_target_subtasks(
        &mut self,
        tid: usize,
        fn_slot: &MappedArgSlot,
        slot_env_proj: Option<EnvId>,
        resolved_args: &[ResolvedCallArg],
        remaining_chain: &[Vec<ResolvedCallArg>],
        flows_ret: bool,
        ctx: &DispatchCtx<'_>,
        work: &mut Vec<DispatchTask>,
        violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let has_outer = self
            .node_outer_param_fn_calls
            .get(tid)
            .is_some_and(|v| !v.is_empty());
        let has_inner = self
            .node_param_fn_calls
            .get(tid)
            .is_some_and(|v| !v.is_empty());
        if !has_outer && !has_inner && remaining_chain.is_empty() {
            return;
        }
        let cbs = self.build_resolved_cb_slots(resolved_args, ctx.closure_envs);
        if has_outer {
            work.push(DispatchTask::OuterCalls {
                callee_nid: tid,
                env: slot_env_proj,
                callee_slots: cbs,
                callee_span: fn_slot.span,
                flows_ret,
            });
        }
        if has_inner && let Some(inner_calls) = self.node_param_fn_calls.get(tid).cloned() {
            let ret_mask = self.node_ret_pmask[tid].clone();
            for ic in inner_calls {
                work.push(DispatchTask::ParamCall {
                    flows_ret: flows_ret && ret_mask.contains(ic.fn_param),
                    call: ic,
                    slots: cbs,
                });
            }
        }
        if let Some((next_args, tail_chain)) = remaining_chain.split_first() {
            self.enqueue_returned_chain_step(
                tid,
                fn_slot,
                slot_env_proj,
                cbs,
                next_args,
                tail_chain,
                flows_ret,
                ctx,
                work,
                violations,
            );
        }
    }
}
