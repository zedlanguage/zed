//! Returned-closure environment forwarding (`record_returned_closure_env`),
//! multi-hop outer-call forwarding, and omitted struct-default closure binding
//! attachment (`R6-R8-U4`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{CallArg, DeclId, ExprId};

use super::TaintSummary;
use super::analyze::{CallableMeta, TaintBuilder};
use super::closure_env::{ClosureBinding, ClosureEnvMap, OuterParamFnCall, PathClosureEnv};
use super::hof_carry::carried_for_sanitizer_hof;
use super::lattice::TaintSet;
use super::param_flow::{ParamPathBind, map_sink_call_arg_slots};
use super::sink_demand::map_labels_to_meta_indices;
use super::sink_unresolved::MappedArgSlot;
use super::sinks::{TaintSinkRule, TaintViolation};
use super::transfer::{TaintVal, extract_secret_subset};

impl TaintBuilder<'_> {
    /// Records captured argument slots in `closure_envs` when calling `callee_nid`
    /// returns a closure capturing `callee_nid`'s parameters (`wrap(mysink)`, `konst(u)`),
    /// propagates stored callee-return closure envs (`mkw()`, `mkw2()`) and
    /// `fn_ret_param_flows` (`id_fn(wrap(mysink))`), and forwards multi-hop wrapper
    /// captures (`wrap2(g) = wrap(g)`).
    #[expect(
        clippy::too_many_arguments,
        reason = "records returned closure capture env, stored return env, and param-forwarded env"
    )]
    pub(super) fn record_returned_closure_env(
        &mut self,
        call_eid: ExprId,
        callee_nid: usize,
        receiver_expr: Option<ExprId>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        param_offset: usize,
        positional: bool,
        recv_span: Span,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &mut ClosureEnvMap,
    ) {
        let callee_u32 = callee_nid as u32;
        let ret_lams = self.returns_capturing_closure(callee_u32);
        let has_stored_env = self
            .node_ret_closure_env
            .get(callee_nid)
            .is_some_and(|e| !e.is_empty());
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
            let inst = self.node_ret_closure_env[callee_nid].instantiate_with_slots_filtered(
                &slots,
                0,
                |b| {
                    ret_lams.is_empty()
                        || !b.slots.iter().any(|s| s.val.param_mask != 0)
                        || !self.is_forwarded_owner(&ret_lams, b.owner)
                },
            );
            closure_envs.merge_expr_env(call_eid, &inst);
        }
        if has_pflow_env {
            self.attach_pflow_closure_envs(call_eid, callee_u32, &slots, closure_envs);
        }
        if !ret_lams.is_empty() {
            self.attach_returned_closure_lams(
                call_eid,
                callee_u32,
                &ret_lams,
                &slots,
                param_paths,
                expr_vals,
                closure_envs,
            );
        }
    }

    fn attach_pflow_closure_envs(
        &self,
        call_eid: ExprId,
        callee_u32: u32,
        slots: &[MappedArgSlot],
        closure_envs: &mut ClosureEnvMap,
    ) {
        let Some(pflows) = self.flows.fn_ret_param_flows.get(&callee_u32) else {
            return;
        };
        for rf in pflows {
            if let Some(slot) = slots.get(rf.param_idx)
                && let Some(ce) = &slot.carried_env
            {
                let mut combined = slot.src_path.clone();
                combined.extend_from_slice(&rf.src_path);
                let proj = ce
                    .project_path(&combined)
                    .filter_excluded(&rf.excluded_paths);
                closure_envs.attach_expr_field_env(call_eid, &rf.dst_path, &proj);
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "attaches direct and field-sensitive closure bindings and forwards multi-hop captures"
    )]
    fn attach_returned_closure_lams(
        &mut self,
        call_eid: ExprId,
        callee_u32: u32,
        ret_lams: &[u32],
        slots: &[MappedArgSlot],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &mut ClosureEnvMap,
    ) {
        let direct_has = self
            .flows
            .fn_ret_fns
            .get(&callee_u32)
            .is_some_and(|fns| fns.iter().any(|f| ret_lams.contains(f)));
        if direct_has {
            closure_envs.push_expr_binding(call_eid, callee_u32, slots.to_vec());
        }
        if let Some(ff) = self.flows.fn_ret_field_fns.get(&callee_u32) {
            for (path, fns) in ff.iter() {
                if fns.iter().any(|f| ret_lams.contains(f)) {
                    let mut child = PathClosureEnv::default();
                    child.push_direct(ClosureBinding {
                        owner: callee_u32,
                        slots: slots.to_vec(),
                    });
                    closure_envs.attach_expr_field_env(call_eid, path, &child);
                }
            }
        }
        if self.record_flows
            && let Some(cur_nid) = self.cur_eval_nid
        {
            self.forward_returned_closure_captures(cur_nid, callee_u32, ret_lams, slots);
            self.forward_returned_closure_outer_calls(
                cur_nid,
                callee_u32,
                ret_lams,
                slots,
                param_paths,
                expr_vals,
            );
        }
    }

    fn is_forwarded_owner(&self, ret_lams: &[u32], owner: u32) -> bool {
        ret_lams.iter().any(|&lnid| {
            let idx = lnid as usize;
            self.node_outer_param_fn_calls
                .get(idx)
                .is_some_and(|v| v.iter().any(|c| c.owner_nid == owner))
                || self
                    .node_captured_pmask
                    .get(idx)
                    .is_some_and(|c| c.slots.iter().flatten().any(|&(o, _)| o == owner))
        })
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
                let range = outer_slot_range(oc.fn_param, slots.len());
                for slot in &slots[range] {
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
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "dispatches recorded parameter calls inside an omitted struct default"
    )]
    pub(super) fn dispatch_struct_default_calls(
        &mut self,
        dnid_usize: usize,
        prev_slots: &[MappedArgSlot],
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &ClosureEnvMap,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let mut out = TaintVal::CLEAN;
        let dcalls = self.node_param_fn_calls[dnid_usize].clone();
        for call in dcalls {
            out = out.join(self.dispatch_param_fn_call(
                &call,
                prev_slots,
                true,
                in_cs,
                summaries,
                param_paths,
                expr_vals,
                closure_envs,
                violations.as_deref_mut(),
            ));
        }
        out
    }

    pub(super) fn attach_struct_default_closure_bindings(
        &self,
        call_eid: ExprId,
        fname: SymId,
        origin: (DeclId, SymId),
        dnid: u32,
        prev_slots: &[MappedArgSlot],
        closure_envs: &mut ClosureEnvMap,
    ) {
        let captures = |lnid: u32| {
            let idx = lnid as usize;
            self.node_outer_param_fn_calls
                .get(idx)
                .is_some_and(|v| v.iter().any(|c| c.owner_nid == dnid))
                || self
                    .node_captured_pmask
                    .get(idx)
                    .is_some_and(|c| c.slots.iter().flatten().any(|&(o, _)| o == dnid))
        };
        if self
            .flows
            .struct_default_fns
            .get(&origin)
            .is_some_and(|v| v.iter().any(|&f| captures(f)))
        {
            closure_envs.push_expr_field_binding(call_eid, fname, dnid, prev_slots.to_vec());
        }
        if let Some(ff) = self.flows.struct_default_field_fns.get(&origin) {
            for (sub, fns) in ff.iter() {
                if fns.iter().any(|&f| captures(f)) {
                    let mut path = Vec::with_capacity(1 + sub.len());
                    path.push(fname);
                    path.extend_from_slice(sub);
                    let mut child = PathClosureEnv::default();
                    child.push_direct(ClosureBinding {
                        owner: dnid,
                        slots: prev_slots.to_vec(),
                    });
                    closure_envs.attach_expr_field_env(call_eid, &path, &child);
                }
            }
        }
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
        recv_val: TaintVal,
        extra_val: TaintVal,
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
}

pub(super) fn outer_slot_range(fn_param: usize, len: usize) -> std::ops::Range<usize> {
    if fn_param >= 63 {
        63.min(len)..len
    } else if fn_param < len {
        fn_param..(fn_param + 1)
    } else {
        0..0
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
