//! Returned-closure environment forwarding (`record_returned_closure_env`),
//! curried callee-env forwarding, and omitted struct-default
//! closure binding attachment (`R6-R9-U4`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{CallArg, DeclId, ExprId};

use super::TaintSummary;
use super::analyze::{CallableMeta, TaintBuilder};
use super::closure_env::{ClosureEnvMap, PathClosureEnv};
pub(super) use super::closure_env_map::collect_owner_slots;
use super::closure_env_map::{EnvId, SlotSetId};
use super::hof_carry::carried_for_sanitizer_hof;
use super::lattice::TaintSet;
use super::outer_calls::CallChainMap;
use super::param_flow::{ParamPathBind, map_sink_call_arg_slots};
use super::sink_demand::map_labels_to_meta_indices;
use super::sink_val::resolve_pun_def;
use super::sinks::{TaintSinkRule, TaintViolation};
use super::transfer::{TaintVal, extract_secret_subset};

impl TaintBuilder<'_> {
    /// Records arena-shared captured argument slots in `closure_envs` when
    /// calling `callee_nid` returns a closure (`wrap(mysink)`, `konst(u)`),
    /// propagates stored callee-return closure envs (`mkw()`, `wchain`),
    /// carries `callee_expr`'s own closure env onto returned closures (`curry`),
    /// and forwards `fn_ret_param_flows` (`id_fn(wrap(mysink))`).
    #[expect(
        clippy::too_many_arguments,
        reason = "records returned closure capture env, stored return env, curried callee env, and param-forwarded env"
    )]
    pub(super) fn record_returned_closure_env(
        &mut self,
        call_eid: ExprId,
        callee_nid: usize,
        callee_expr: Option<ExprId>,
        receiver_expr: Option<ExprId>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        param_offset: usize,
        positional: bool,
        recv_span: Span,
        summaries: &[TaintSummary],
        closure_envs: &mut ClosureEnvMap,
    ) {
        let callee_u32 = callee_nid as u32;
        if let Some(ce) = callee_expr
            .and_then(|e| closure_envs.expr_env.get(&e.0).copied())
            .filter(|id| !id.is_empty())
        {
            self.carry_curried_callee_env(call_eid, callee_u32, ce, closure_envs);
        }
        let ret_lams = self.returns_capturing_closure(callee_u32);
        let stored_env = self
            .node_ret_closure_env
            .get(callee_nid)
            .copied()
            .unwrap_or(EnvId::EMPTY);
        let has_stored_env = !stored_env.is_empty();
        let has_default_env = self.nodes[callee_nid].params.iter().any(|p| {
            p.default_nid.is_some_and(|d| {
                self.node_ret_closure_env
                    .get(d as usize)
                    .is_some_and(|e| !e.is_empty())
            })
        });
        let has_pflow_env = (!closure_envs.is_empty() || has_default_env)
            && self
                .flows
                .fn_ret_param_flows
                .get(&callee_u32)
                .is_some_and(|v| !v.is_empty());
        if ret_lams.is_empty() && !has_stored_env && !has_pflow_env {
            return;
        }
        let (slots, _) = self.build_mapped_slots(
            callee_nid,
            call_eid,
            receiver_expr,
            args,
            arg_vals,
            param_offset,
            positional,
            recv_span,
            summaries,
            closure_envs,
        );
        if has_stored_env {
            let inst = self.env_arena.instantiate(stored_env, slots);
            closure_envs.merge_expr_env(&mut self.env_arena, call_eid, inst);
        }
        if has_pflow_env {
            self.attach_pflow_closure_envs(call_eid, callee_u32, slots, closure_envs);
        }
        if !ret_lams.is_empty() {
            self.attach_returned_closure_lams(call_eid, callee_u32, &ret_lams, slots, closure_envs);
        }
    }

    /// Carries the closure environment of a called closure (`c("x")` in
    /// `curry(mysink)("x")(u)`) onto its returned closures (`R6-R9-U4`).
    fn carry_curried_callee_env(
        &mut self,
        call_eid: ExprId,
        callee_u32: u32,
        callee_env: EnvId,
        closure_envs: &mut ClosureEnvMap,
    ) {
        if self
            .flows
            .fn_ret_fns
            .get(&callee_u32)
            .is_some_and(|fns| !fns.is_empty())
        {
            closure_envs.merge_expr_env(&mut self.env_arena, call_eid, callee_env);
        }
        if let Some(ff) = self.flows.fn_ret_field_fns.get(&callee_u32) {
            let paths: Vec<Vec<SymId>> = ff
                .iter()
                .filter(|(_, fns)| !fns.is_empty())
                .map(|(p, _)| p.clone())
                .collect();
            for path in paths {
                closure_envs.attach_expr_field_env(
                    &mut self.env_arena,
                    call_eid,
                    &path,
                    callee_env,
                );
            }
        }
    }

    fn attach_pflow_closure_envs(
        &mut self,
        call_eid: ExprId,
        callee_u32: u32,
        slots_id: SlotSetId,
        closure_envs: &mut ClosureEnvMap,
    ) {
        let Some(pflows) = self
            .flows
            .fn_ret_param_flows
            .get(&callee_u32)
            .map(|v| v.as_slice().to_vec())
        else {
            return;
        };
        for rf in pflows {
            let slot_info = self
                .env_arena
                .slots(slots_id)
                .get(rf.param_idx)
                .and_then(|slot| {
                    let ce = slot.carried_env?;
                    let mut combined = slot.src_path.clone();
                    combined.extend_from_slice(&rf.src_path);
                    Some((ce, combined))
                });
            if let Some((ce, combined)) = slot_info {
                let proj = self.env_arena.project(ce, &combined);
                let filtered = self.env_arena.filter_excluded(proj, &rf.excluded_paths);
                closure_envs.attach_expr_field_env(
                    &mut self.env_arena,
                    call_eid,
                    &rf.dst_path,
                    filtered,
                );
            }
        }
    }

    fn attach_returned_closure_lams(
        &mut self,
        call_eid: ExprId,
        callee_u32: u32,
        ret_lams: &[u32],
        slots: SlotSetId,
        closure_envs: &mut ClosureEnvMap,
    ) {
        let direct_has = self
            .flows
            .fn_ret_fns
            .get(&callee_u32)
            .is_some_and(|fns| fns.iter().any(|f| ret_lams.contains(f)));
        if direct_has {
            closure_envs.push_expr_binding(&mut self.env_arena, call_eid, callee_u32, slots);
        }
        let field_paths: Vec<Vec<SymId>> = self
            .flows
            .fn_ret_field_fns
            .get(&callee_u32)
            .map(|ff| {
                ff.iter()
                    .filter(|(_, fns)| fns.iter().any(|f| ret_lams.contains(f)))
                    .map(|(p, _)| p.clone())
                    .collect()
            })
            .unwrap_or_default();
        if !field_paths.is_empty() {
            let child = self.env_arena.single_direct(callee_u32, slots);
            for path in field_paths {
                closure_envs.attach_expr_field_env(&mut self.env_arena, call_eid, &path, child);
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "dispatches recorded parameter calls inside an omitted struct default"
    )]
    pub(super) fn dispatch_struct_default_calls(
        &mut self,
        dnid_usize: usize,
        prev_slots: SlotSetId,
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        call_chains: &CallChainMap,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &ClosureEnvMap,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let mut out = TaintVal::CLEAN;
        let dcalls = self.node_param_fn_calls[dnid_usize].clone();
        for call in dcalls {
            out.join_in_place(&self.dispatch_param_fn_call(
                &call,
                prev_slots,
                true,
                in_cs,
                summaries,
                param_paths,
                call_chains,
                expr_vals,
                closure_envs,
                violations.as_deref_mut(),
            ));
        }
        out
    }

    /// Builds the closure environment produced by an omitted struct-field
    /// default so BOTH `closure_envs[call_eid]` and `field_slots[fname].carried_env`
    /// receive it (chained sibling struct defaults, `R6-R9-U4`).
    pub(super) fn collect_struct_default_closure_env(
        &mut self,
        origin: (DeclId, SymId),
        dnid: u32,
        prev_slots: SlotSetId,
        base_env: Option<EnvId>,
    ) -> Option<EnvId> {
        let mut field_env = base_env;
        let mut bind_id: Option<EnvId> = None;
        if self
            .flows
            .struct_default_fns
            .get(&origin)
            .is_some_and(|v| v.iter().any(|&f| self.closure_captures_owner(f, dnid)))
        {
            let bid =
                *bind_id.get_or_insert_with(|| self.env_arena.single_direct(dnid, prev_slots));
            self.env_arena.merge_opt(&mut field_env, bid);
        }
        let sub_paths: Vec<Vec<SymId>> = self
            .flows
            .struct_default_field_fns
            .get(&origin)
            .map(|ff| {
                ff.iter()
                    .filter(|(_, fns)| fns.iter().any(|&f| self.closure_captures_owner(f, dnid)))
                    .map(|(sub, _)| sub.clone())
                    .collect()
            })
            .unwrap_or_default();
        if !sub_paths.is_empty() {
            let bid =
                *bind_id.get_or_insert_with(|| self.env_arena.single_direct(dnid, prev_slots));
            let mut nested = PathClosureEnv::default();
            for sub in sub_paths {
                nested.attach_under_path_id(&mut self.env_arena, &sub, bid);
            }
            let nid = self.env_arena.alloc_env(nested);
            self.env_arena.merge_opt(&mut field_env, nid);
        }
        field_env
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "sanitizer callback accounts invocation, lowers value taint, and preserves cryptosafe secret"
    )]
    pub(super) fn eval_hof_sanitizer_cb(
        &mut self,
        mname: &str,
        arg_pos: usize,
        arg_label: Option<SymId>,
        nid: usize,
        cb: TaintSummary,
        recv_val: &TaintVal,
        extra_val: &TaintVal,
        cb_arg_taints: &[TaintSet],
        carried_secret: TaintSet,
        in_cs: bool,
        count_use: bool,
    ) -> TaintVal {
        let carry = carried_for_sanitizer_hof(
            mname,
            arg_pos,
            arg_label,
            self.interner,
            recv_val,
            extra_val,
        );
        if count_use {
            let joined = cb_arg_taints
                .iter()
                .copied()
                .fold(TaintSet::CLEAN, TaintSet::join);
            self.record_user_sanitizer_use(nid, joined);
        }
        let out_t = cb.declared_return_taint.unwrap_or(TaintSet::CLEAN);
        let sec = if in_cs && self.config.strict_cryptosafe_secrets {
            carried_secret.join(cb.secret_taint)
        } else {
            extract_secret_subset(out_t, &self.lattice)
        };
        TaintVal {
            val: out_t.join(carry.val),
            domain: recv_val.domain.join(carry.domain),
            secret: sec.join(carry.secret),
            param_mask: carry.param_mask,
            outer: carry.outer,
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "non-sanitizer callee finisher validates param bounds and joins mapped, captured, and callback outputs"
    )]
    pub(super) fn finish_non_sanitizer_callee(
        &mut self,
        nid: usize,
        sum: &TaintSummary,
        callee_expr: Option<ExprId>,
        callee_val: &TaintVal,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        param_offset: usize,
        positional: bool,
        recv_span: Span,
        call_span: Span,
        all_in_secret: TaintSet,
        summaries: &[TaintSummary],
        closure_envs: &ClosureEnvMap,
        violations: Option<&mut Vec<TaintViolation>>,
        cb_ret: &TaintVal,
        outer_ret: &TaintVal,
    ) -> TaintVal {
        if let Some(vs) = violations {
            self.check_callee_param_bounds(
                nid,
                args,
                arg_vals,
                param_offset,
                positional,
                recv_span,
                call_span,
                summaries,
                vs,
            );
        }
        let (mut call_val, mapped_taints) = self.apply_single_callee_mapped(
            nid,
            sum,
            args,
            arg_vals,
            param_offset,
            positional,
            all_in_secret,
            summaries,
        );
        self.apply_captured_and_lambda_flows(nid, &mut call_val, &mapped_taints);
        self.apply_closure_env_captures(
            nid,
            callee_expr,
            None,
            callee_val,
            closure_envs,
            &mut call_val,
        );
        call_val.join(cb_ret).join(outer_ret)
    }

    pub(super) fn propagate_atom_ctor_closure_envs(
        &mut self,
        call_eid: ExprId,
        args: &[CallArg],
        closure_envs: &mut ClosureEnvMap,
    ) {
        let mut next = closure_envs
            .expr_env
            .get(&call_eid.0)
            .copied()
            .map_or_else(PathClosureEnv::default, |id| self.env_arena.env(id).clone());
        let mut changed = false;
        for (pos, arg) in args.iter().enumerate() {
            let pun_def = resolve_pun_def(self.resolved, call_eid, pos, arg);
            if let Some(ce) = closure_envs.get_expr_or_def(
                arg.value,
                pun_def,
                &self.value_bind_nodes,
                &self.node_ret_closure_env,
            ) {
                if let Some(label) = arg.label {
                    changed |= next.attach_under_path_id(&mut self.env_arena, &[label], ce);
                } else {
                    let child = self.env_arena.env(ce).clone();
                    changed |= next.merge_from(&mut self.env_arena, &child);
                }
            }
        }
        if changed {
            let id = self.env_arena.alloc_env(next);
            closure_envs.expr_env.insert(call_eid.0, id);
        }
    }
}

pub(super) fn is_method_meta(meta: &CallableMeta) -> bool {
    meta.params
        .first()
        .is_some_and(|p| p.name == SymId(u32::MAX))
}

/// Maps sink-call argument labels to canonical slots using the sink's declared
/// parameter list when present (`assign_arg_slots`), falling back to a fail-closed
/// mapping for undeclared built-in/custom sinks.
pub(super) fn map_sink_or_meta_slots(
    decl_meta: Option<&CallableMeta>,
    rule: &TaintSinkRule,
    interner: &Interner,
    labels: &[Option<SymId>],
    slot_offset: usize,
) -> Vec<usize> {
    if let Some(meta) = decl_meta {
        if slot_offset == 0 && is_method_meta(meta) {
            return map_labels_to_meta_indices(meta, labels, 1)
                .into_iter()
                .map(|i| i.saturating_sub(1))
                .collect();
        }
        return map_labels_to_meta_indices(meta, labels, slot_offset);
    }
    map_sink_call_arg_slots(rule, interner, labels, slot_offset)
}
