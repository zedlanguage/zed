//! Interprocedural higher-order function parameter-call recording and
//! omitted-default HOF contract entry points (`design/04-04 §6.1`, `R6-R9-U4`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{BindTarget, CallArg, ExprId};

use super::TaintSummary;
use super::analyze::TaintBuilder;
use super::closure_env::{ClosureEnvMap, ParamFnCall, ParamFnCallArg, SlotSetId};
pub(super) use super::hof_carry::is_non_flow_leaf;
use super::lattice::TaintSet;
use super::outer_calls::CallChainMap;
use super::param_flow::ParamPathBind;
use super::param_mask::{OuterCaptures, ParamMask};
use super::sinks::TaintViolation;
use super::transfer::{TaintVal, extract_secret_subset};

impl TaintBuilder<'_> {
    /// Records that every parameter bit carried by `tv` reaches a clean-only
    /// sink, including all exact outer parameters captured across nested callables.
    pub(super) fn record_sink_demand(&mut self, tv: &TaintVal) {
        self.cur_sink_pmask.union_assign(&tv.param_mask);
        for (owner, pm) in tv.outer.entries() {
            if let Some(mask) = self.node_sink_pmask.get_mut(*owner as usize)
                && mask.union_assign(pm)
            {
                self.dirty_nodes.push(*owner as usize);
            }
        }
    }

    /// Records direct or struct-field calls through a parameter value
    /// (`f(x)`, `(h.f)(x)`, `{ local cb = h.f; cb(x) }`) using exact `ParamMask`.
    pub(super) fn record_param_fn_call(
        &mut self,
        callee_pmask: &ParamMask,
        field_path: Vec<SymId>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
    ) {
        if !self.record_flows || callee_pmask.is_empty() {
            return;
        }
        let Some(cur_nid) = self.cur_eval_nid else {
            return;
        };
        let raw_args: Vec<ParamFnCallArg> = (0..args.len())
            .map(|pos| {
                let av = arg_vals.get(pos).unwrap_or(&TaintVal::CLEAN);
                ParamFnCallArg {
                    label: None,
                    param_mask: av.param_mask.clone(),
                    taint: av.effective(),
                }
            })
            .collect();
        let call_args = self.scatter_cur_call_args(raw_args);
        let mut params = Vec::new();
        callee_pmask.for_each_bit(|p| params.push(p));
        for fn_param in params {
            self.push_param_fn_call(
                cur_nid as usize,
                ParamFnCall {
                    fn_param,
                    field_path: field_path.clone(),
                    args: call_args.clone(),
                    chained_args: Vec::new(),
                },
            );
        }
    }

    /// Records a synthetic call through a parameter or struct-parameter field
    /// (used by interprocedural collection HOFs `xs.map(f)` / `xs.map(h.f)`).
    pub(super) fn record_synthetic_param_fn_call(
        &mut self,
        callee_pmask: &ParamMask,
        field_path: Vec<SymId>,
        call_args: &[ParamFnCallArg],
    ) {
        if !self.record_flows || callee_pmask.is_empty() {
            return;
        }
        let Some(cur_nid) = self.cur_eval_nid else {
            return;
        };
        let mut params = Vec::new();
        callee_pmask.for_each_bit(|p| params.push(p));
        for fn_param in params {
            self.push_param_fn_call(
                cur_nid as usize,
                ParamFnCall {
                    fn_param,
                    field_path: field_path.clone(),
                    args: call_args.to_vec(),
                    chained_args: Vec::new(),
                },
            );
        }
    }

    /// Returns `true` iff `call_eid` is a UFCS method call (not bound to a
    /// `Decl::Method`) whose method name matches an enclosing parameter in `O(1)`.
    pub(super) fn is_param_ufcs_call(&self, call_eid: ExprId, method: SymId) -> bool {
        let selected_is_method = self
            .selected_calls
            .and_then(|s| s.get(call_eid.0))
            .and_then(|d| self.resolved.def(*d))
            .is_some_and(|info| matches!(info.kind, zed_resolve::DefKind::Method { .. }));
        !selected_is_method
            && self.cur_eval_nid.is_some_and(|nid| {
                self.nodes[nid as usize]
                    .param_name_to_idx
                    .contains_key(&method)
            })
    }

    /// Records UFCS method calls where the method name matches a parameter (`x.f(...)`).
    pub(super) fn record_param_ufcs_call(
        &mut self,
        method: SymId,
        recv_val: &TaintVal,
        args: &[CallArg],
        arg_vals: &[TaintVal],
    ) {
        if !self.record_flows {
            return;
        }
        let Some(cur_nid) = self.cur_eval_nid else {
            return;
        };
        let Some(&fn_param) = self.nodes[cur_nid as usize].param_name_to_idx.get(&method) else {
            return;
        };
        let mut call_args = Vec::with_capacity(args.len() + 1);
        call_args.push(ParamFnCallArg {
            label: None,
            param_mask: recv_val.param_mask.clone(),
            taint: recv_val.effective(),
        });
        let tail: Vec<ParamFnCallArg> = (0..args.len())
            .map(|pos| {
                let av = arg_vals.get(pos).unwrap_or(&TaintVal::CLEAN);
                ParamFnCallArg {
                    label: None,
                    param_mask: av.param_mask.clone(),
                    taint: av.effective(),
                }
            })
            .collect();
        call_args.extend(self.scatter_cur_call_args(tail));
        self.push_param_fn_call(
            cur_nid as usize,
            ParamFnCall {
                fn_param,
                field_path: Vec::new(),
                args: call_args,
                chained_args: Vec::new(),
            },
        );
    }

    pub(super) fn push_param_fn_call(&mut self, nid: usize, call: ParamFnCall) {
        if let Some(seen) = self.node_param_fn_seen.get_mut(nid)
            && seen.insert(call.clone())
            && let Some(list) = self.node_param_fn_calls.get_mut(nid)
        {
            list.push(call);
        }
    }

    /// Applies recorded [`ParamFnCall`] contracts of callee `callee_nid` (and
    /// any omitted parameter defaults) via the iterative dispatcher in
    /// [`super::dispatch_work`].
    #[expect(
        clippy::too_many_arguments,
        reason = "HOF sink dispatch maps receiver/args onto callee parameter-call sites, joins return taint, and reports violations"
    )]
    pub(super) fn apply_callee_param_fn_calls(
        &mut self,
        call_eid: ExprId,
        callee_nid: usize,
        receiver_expr: Option<ExprId>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        param_offset: usize,
        positional: bool,
        recv_span: Span,
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        call_chains: &CallChainMap,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &ClosureEnvMap,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let has_callee = self
            .node_param_fn_calls
            .get(callee_nid)
            .is_some_and(|v| !v.is_empty());
        let has_default = self.nodes[callee_nid].params.iter().any(|p| {
            p.default_nid.is_some_and(|d| {
                self.node_param_fn_calls
                    .get(d as usize)
                    .is_some_and(|v| !v.is_empty())
            })
        });
        if !has_callee && !has_default {
            return TaintVal::CLEAN;
        }
        let (slots, supplied) = self.build_mapped_slots(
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
        let mut ret_out = TaintVal::CLEAN;
        let ret_mask = self.node_ret_pmask[callee_nid].clone();
        let calls = self.node_param_fn_calls[callee_nid].clone();
        for call in calls {
            let flows_ret = ret_mask.contains(call.fn_param);
            ret_out.join_in_place(&self.dispatch_param_fn_call(
                &call,
                slots,
                flows_ret,
                in_cs,
                summaries,
                param_paths,
                call_chains,
                expr_vals,
                closure_envs,
                violations.as_deref_mut(),
            ));
        }
        if has_default {
            ret_out.join_in_place(&self.dispatch_omitted_default_param_calls(
                callee_nid,
                &ret_mask,
                slots,
                &supplied,
                in_cs,
                summaries,
                param_paths,
                call_chains,
                expr_vals,
                closure_envs,
                violations,
            ));
        }
        ret_out
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "dispatches recorded parameter calls inside omitted default expressions"
    )]
    fn dispatch_omitted_default_param_calls(
        &mut self,
        callee_nid: usize,
        ret_mask: &ParamMask,
        slots: SlotSetId,
        supplied: &[bool],
        in_cs: bool,
        summaries: &[TaintSummary],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        call_chains: &CallChainMap,
        expr_vals: &DenseMap<u32, TaintVal>,
        closure_envs: &ClosureEnvMap,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) -> TaintVal {
        let mut ret_out = TaintVal::CLEAN;
        let defaults: Vec<(usize, u32)> = self.nodes[callee_nid]
            .params
            .iter()
            .enumerate()
            .filter_map(|(i, p)| {
                (i < supplied.len() && !supplied[i])
                    .then_some(p.default_nid)
                    .flatten()
                    .map(|d| (i, d))
            })
            .collect();
        for (pidx, dnid) in defaults {
            let dcalls = self.node_param_fn_calls[dnid as usize].clone();
            let flows_ret = ret_mask.contains(pidx);
            for call in dcalls {
                ret_out.join_in_place(&self.dispatch_param_fn_call(
                    &call,
                    slots,
                    flows_ret,
                    in_cs,
                    summaries,
                    param_paths,
                    call_chains,
                    expr_vals,
                    closure_envs,
                    violations.as_deref_mut(),
                ));
            }
        }
        ret_out
    }

    /// `O(1)` lookup of preceding sibling parameter / struct-field taint inside
    /// `ParamDefault`, `StructFieldDefault`, or a lambda nested in a
    /// `StructFieldDefault` (zero `O(N^2)` pre-seeding, `R6-R9-U4`).
    pub(super) fn lookup_default_preceding_taint(&self, def_id: DefId) -> Option<TaintVal> {
        let cur = self.cur_eval_nid?;
        if let Some(&(owner_nid, limit)) = self.param_default_owner.get(&cur)
            && let Some(&(o, pidx)) = self.flows.param_def_owner.get(&def_id)
            && o == owner_nid
            && pidx < limit
        {
            let base = self.nodes[owner_nid as usize]
                .params
                .get(pidx)
                .and_then(|p| p.declared_taint)
                .unwrap_or(TaintSet::CLEAN);
            let sec = extract_secret_subset(base, &self.lattice);
            return Some(TaintVal::from_set(base, sec).with_param_bit(pidx));
        }
        if let Some(&(decl_id, limit)) = self.struct_default_owner.get(&cur)
            && let Some(&fidx) = self.struct_field_def_idx.get(&(decl_id, def_id))
            && fidx < limit
        {
            let base = self
                .struct_fields_meta
                .get(&decl_id)
                .and_then(|fs| fs.get(fidx))
                .and_then(|f| f.declared_taint)
                .unwrap_or(TaintSet::CLEAN);
            let sec = extract_secret_subset(base, &self.lattice);
            return Some(TaintVal::from_set(base, sec).with_param_bit(fidx));
        }
        let mut anc = self.node_parent.get(cur as usize).copied().flatten();
        while let Some(anid) = anc {
            if let Some(&(decl_id, limit)) = self.struct_default_owner.get(&anid)
                && let Some(&fidx) = self.struct_field_def_idx.get(&(decl_id, def_id))
                && fidx < limit
            {
                let base = self
                    .struct_fields_meta
                    .get(&decl_id)
                    .and_then(|fs| fs.get(fidx))
                    .and_then(|f| f.declared_taint)
                    .unwrap_or(TaintSet::CLEAN);
                let sec = extract_secret_subset(base, &self.lattice);
                let mut tv = TaintVal::from_set(base, sec);
                tv.outer = OuterCaptures::single(anid, ParamMask::single(fidx));
                return Some(tv);
            }
            anc = self.node_parent.get(anid as usize).copied().flatten();
        }
        None
    }

    pub(super) fn targets_have_prime(&self, targets: &[BindTarget]) -> bool {
        targets.iter().any(|t| {
            matches!(
                t,
                BindTarget::Name(s)
                    if self.interner.resolve(*s).is_some_and(|n| n.ends_with('\''))
            )
        })
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "call-site sink check validates explicit args and omitted parameter defaults"
    )]
    pub(super) fn check_call_sinks(
        &mut self,
        callee: ExprId,
        targets: &[u32],
        args: &[CallArg],
        arg_vals: &[TaintVal],
        positional: bool,
        call_span: Span,
        summaries: &[TaintSummary],
        expr_vals: &DenseMap<u32, TaintVal>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let mut sink_names = Vec::new();
        self.collect_expr_sinks(callee, false, &mut sink_names);
        for sink_name in &sink_names {
            if let Some(sink) = self.config.find_sink(sink_name, false).cloned() {
                let decl_nid = self.find_sink_decl_nid(targets, sink_name);
                self.check_sink_call(
                    &sink,
                    decl_nid,
                    args,
                    arg_vals,
                    positional,
                    call_span,
                    summaries,
                    expr_vals,
                    violations.as_deref_mut(),
                );
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "method sink precheck resolves optional method sink rule and checks arguments"
    )]
    pub(super) fn check_method_sink_if_needed(
        &mut self,
        call_eid: ExprId,
        mname: &str,
        targets: &[u32],
        receiver: ExprId,
        recv_val: &TaintVal,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        summaries: &[TaintSummary],
        expr_vals: &DenseMap<u32, TaintVal>,
        violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let call_span = self.ast.expr_span(call_eid).unwrap_or_else(Span::synthetic);
        if !self.is_user_run_method(mname, call_eid)
            && let Some(sink) = self.config.find_sink(mname, true).cloned()
        {
            let decl_nid = self.find_method_sink_decl_nid(call_eid, targets, mname);
            self.check_method_sink_call(
                &sink, decl_nid, receiver, recv_val, args, arg_vals, call_span, summaries,
                expr_vals, violations,
            );
        }
    }
}

pub(super) fn resolve_pun_def(
    resolved: &zed_resolve::ResolvedUnit,
    call_eid: ExprId,
    pos: usize,
    arg: &CallArg,
) -> Option<DefId> {
    if arg.value.is_some() {
        return None;
    }
    match resolved.call_arg_pun_resolution(call_eid, pos) {
        Some(Resolution::Single(d)) => Some(*d),
        _ => None,
    }
}

/// Returns `true` iff `expr` can refer to a sink function (either a built-in /
/// unresolved name or a resolved function/method/prelude definition, never a
/// shadowed non-alias local variable).
pub(super) fn expr_may_name_direct_sink(
    resolved: &zed_resolve::ResolvedUnit,
    expr: ExprId,
) -> bool {
    match resolved.expr_resolution(expr) {
        None | Some(Resolution::Error) => true,
        Some(Resolution::Single(def_id)) => resolved.def(*def_id).is_some_and(|d| {
            matches!(
                d.kind,
                zed_resolve::DefKind::Func
                    | zed_resolve::DefKind::Method { .. }
                    | zed_resolve::DefKind::Prelude { .. }
            )
        }),
        _ => false,
    }
}
