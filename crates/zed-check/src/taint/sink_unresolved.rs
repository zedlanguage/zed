//! Unresolved/external higher-order sink/wrapper dispatch, canonical
//! receiver/argument slot mapping (including punned arguments and omitted
//! defaults), and direct sink-callee guards (`design/04-04 §6.1`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{CallArg, DisplayExpr, Expr, ExprId, Stmt};

use super::analyze::{TaintBuilder, TaintNodeKey};
use super::closure_env::ClosureEnvMap;
use super::closure_env_map::{ClosureEnvArena, EnvId, SlotSetId};
use super::sink_nested::ExprFlowVal;
pub(super) use super::sink_val::{expr_may_name_direct_sink, resolve_pun_def};
use super::sinks::TaintViolation;
use super::transfer::TaintVal;
use super::{TaintSummary, merge_strings, merge_u32s, push_unique_str, push_unique_u32};

#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) struct MappedArgSlot {
    pub(super) expr: Option<ExprId>,
    pub(super) pun_def: Option<DefId>,
    pub(super) src_path: Vec<SymId>,
    pub(super) val: TaintVal,
    pub(super) span: Span,
    pub(super) carried_env: Option<EnvId>,
}

impl MappedArgSlot {
    pub(super) fn plain(
        expr: Option<ExprId>,
        pun_def: Option<DefId>,
        val: TaintVal,
        span: Span,
    ) -> Self {
        Self {
            expr,
            pun_def,
            src_path: Vec::new(),
            val,
            span,
            carried_env: None,
        }
    }

    #[inline]
    pub(super) fn has_params(&self, arena: &ClosureEnvArena) -> bool {
        !self.val.param_mask.is_empty()
            || self.carried_env.is_some_and(|ce| arena.env(ce).has_params)
    }
}

/// Resolved argument for higher-order `ParamFnCall` / `OuterParamFnCall`
/// dispatch, preserving `pun_def`, `src_path`, and arena `carried_env`.
#[derive(Clone, PartialEq, Eq, Hash)]
pub(super) struct ResolvedCallArg {
    pub(super) label: Option<SymId>,
    pub(super) slot: MappedArgSlot,
}

impl TaintBuilder<'_> {
    /// Fail-closed default when an unresolved/external HOF receives a sink,
    /// clean-param wrapper, or lambda alongside tainted arguments.
    #[expect(
        clippy::too_many_arguments,
        reason = "unresolved HOF check inspects receiver and explicit/punned operands against sinks and"
    )]
    pub(super) fn check_unresolved_hof_sink_args(
        &mut self,
        call_eid: ExprId,
        receiver: Option<(ExprId, &TaintVal)>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        summaries: &[TaintSummary],
        expr_vals: &DenseMap<u32, TaintVal>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let operands = self.collect_unresolved_operands(call_eid, receiver, args, arg_vals);
        for (i, op) in operands.iter().enumerate() {
            let mut sink_names = Vec::new();
            self.collect_slot_sinks(op, &mut sink_names);
            for sink_name in &sink_names {
                self.check_unresolved_hof_sink(
                    sink_name,
                    i,
                    &operands,
                    expr_vals,
                    violations.as_deref_mut(),
                );
            }
            let mut fn_nodes = Vec::new();
            self.collect_slot_fn_targets(op, &mut fn_nodes);
            for target_nid in fn_nodes {
                if sink_names
                    .iter()
                    .any(|s| s == &self.nodes[target_nid as usize].name)
                {
                    continue;
                }
                self.check_unresolved_hof_fn_target(
                    target_nid as usize,
                    i,
                    &operands,
                    summaries,
                    violations.as_deref_mut(),
                );
            }
        }
    }

    fn collect_unresolved_operands(
        &self,
        call_eid: ExprId,
        receiver: Option<(ExprId, &TaintVal)>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
    ) -> Vec<MappedArgSlot> {
        let mut operands = Vec::with_capacity(args.len() + usize::from(receiver.is_some()));
        if let Some((recv_expr, recv_val)) = receiver {
            let sp = self
                .ast
                .expr_span(recv_expr)
                .unwrap_or_else(Span::synthetic);
            operands.push(MappedArgSlot::plain(
                Some(recv_expr),
                None,
                recv_val.clone(),
                sp,
            ));
        }
        for (i, arg) in args.iter().enumerate() {
            let av = arg_vals.get(i).cloned().unwrap_or(TaintVal::CLEAN);
            let pun_def = resolve_pun_def(self.resolved, call_eid, i, arg);
            operands.push(MappedArgSlot::plain(arg.value, pun_def, av, arg.span));
        }
        operands
    }

    fn check_unresolved_hof_sink(
        &mut self,
        sink_name: &str,
        sink_idx: usize,
        operands: &[MappedArgSlot],
        expr_vals: &DenseMap<u32, TaintVal>,
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let Some(rule) = self.config.find_sink(sink_name, false).cloned() else {
            return;
        };
        if !rule.demands_clean_arg(0, None) {
            return;
        }
        for (j, other) in operands.iter().enumerate() {
            if j == sink_idx {
                continue;
            }
            let (tv, sp) = self.sink_slot_val(&rule, other.expr, &other.val, other.span, expr_vals);
            self.record_and_report_sink(&rule, 0, &tv, sp, violations.as_deref_mut());
        }
    }

    fn check_unresolved_hof_fn_target(
        &mut self,
        tid: usize,
        fn_idx: usize,
        operands: &[MappedArgSlot],
        summaries: &[TaintSummary],
        mut violations: Option<&mut Vec<TaintViolation>>,
    ) {
        let _ = summaries;
        let lam_eid = match self.nodes[tid].key {
            TaintNodeKey::Lambda(e) => Some(e),
            _ => None,
        };
        let pcount = self.nodes[tid].params.len();
        for (j, other) in operands.iter().enumerate() {
            if j == fn_idx {
                continue;
            }
            for pidx in 0..pcount {
                if let Some(le) = lam_eid {
                    self.record_lambda_param_taint(le, pidx, other.val.effective());
                }
                self.check_target_param_slot(
                    tid,
                    lam_eid.is_some(),
                    pidx,
                    &other.val,
                    other.span,
                    violations.as_deref_mut(),
                );
            }
        }
    }

    pub(super) fn collect_slot_sinks(&self, slot: &MappedArgSlot, out: &mut Vec<String>) {
        if let Some(e) = slot.expr {
            self.collect_expr_sinks(e, false, out);
        } else if let Some(d) = slot.pun_def {
            self.collect_def_sinks(d, out);
        }
    }

    pub(super) fn collect_slot_fn_targets(&self, slot: &MappedArgSlot, out: &mut Vec<u32>) {
        if let Some(e) = slot.expr {
            self.resolve_call_nodes(e, Some(e), out);
            self.collect_expr_fn_targets(e, out);
        } else if let Some(d) = slot.pun_def {
            self.collect_def_fn_targets(d, out);
        }
    }

    /// Collects every sink name that `root` may evaluate to (direct name, alias,
    /// nested struct/record/`with`/pattern, lambda/method/curried return).
    pub(super) fn collect_expr_sinks(&self, root: ExprId, _is_method: bool, out: &mut Vec<String>) {
        let flow = self.eval_expr_flow(root);
        merge_strings(out, &flow.sinks);
    }

    /// Collects every callable node ID (`Def` or `Lambda`) that `root` may evaluate to.
    pub(super) fn collect_expr_fn_targets(&self, root: ExprId, out: &mut Vec<u32>) {
        let flow = self.eval_expr_flow(root);
        merge_u32s(out, &flow.fns);
    }

    pub(super) fn collect_def_sinks(&self, def_id: DefId, out: &mut Vec<String>) {
        if let Some(aliases) = self.flows.local_sink_aliases.get(&def_id) {
            merge_strings(out, aliases);
        }
        if let Some(info) = self.resolved.def(def_id)
            && matches!(
                info.kind,
                zed_resolve::DefKind::Func
                    | zed_resolve::DefKind::Method { .. }
                    | zed_resolve::DefKind::Prelude { .. }
            )
            && let Some(name) = self.interner.resolve(info.name)
            && self.config.find_sink(name, false).is_some()
        {
            push_unique_str(out, name);
        }
    }

    pub(super) fn collect_def_fn_targets(&self, def_id: DefId, out: &mut Vec<u32>) {
        if let Some(&nid) = self.node_idx.get(&TaintNodeKey::Def(def_id))
            && !self.nodes[nid as usize].is_value_bind
        {
            push_unique_u32(out, nid);
        }
        if let Some(aliases) = self.local_fn_aliases.get(&def_id) {
            merge_u32s(out, aliases);
        }
    }

    pub(super) fn push_flow_children(&self, expr: &Expr, stack: &mut Vec<ExprId>) {
        match expr {
            Expr::If {
                then_branch,
                else_branch,
                ..
            } => {
                stack.push(*then_branch);
                if let Some(el) = else_branch {
                    stack.push(*el);
                }
            }
            Expr::Match { arms, .. } => stack.extend(arms.iter().map(|a| a.body)),
            Expr::Else { expr: inner, arms } => {
                stack.push(*inner);
                stack.extend(arms.iter().map(|a| a.body));
            }
            Expr::Block { stmts, tail } => {
                if let Some(t) = tail {
                    stack.push(*t);
                }
                for &sid in stmts {
                    if let Some(Stmt::Return(es)) = self.ast.stmt(sid) {
                        stack.extend(es.iter().copied());
                    }
                }
            }
            Expr::Annotated { expr: inner, .. }
            | Expr::WithFacet { base: inner, .. }
            | Expr::Without { base: inner, .. }
            | Expr::Index {
                receiver: inner, ..
            } => stack.push(*inner),
            Expr::Array(items) | Expr::Tuple(items) | Expr::Display(DisplayExpr::Set(items)) => {
                stack.extend(items.iter().copied());
            }
            Expr::Display(DisplayExpr::Map(pairs) | DisplayExpr::BiMap(pairs)) => {
                for &(k, v) in pairs {
                    stack.push(k);
                    stack.push(v);
                }
            }
            Expr::For { body, .. } => stack.push(*body),
            Expr::Remap(r) => stack.push(r.out_val),
            _ => {}
        }
    }

    /// Maps receiver, explicit/punned arguments, and omitted parameter defaults
    /// onto canonical callee parameter indices (`0..slot_count`), returning an
    /// arena [`SlotSetId`] handle and `supplied` flags.
    #[expect(
        clippy::too_many_arguments,
        reason = "slot builder maps receiver, explicit/punned call args, and omitted defaults onto"
    )]
    pub(super) fn build_mapped_slots(
        &mut self,
        callee_nid: usize,
        call_eid: ExprId,
        receiver_expr: Option<ExprId>,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        param_offset: usize,
        positional: bool,
        recv_span: Span,
        summaries: &[TaintSummary],
        closure_envs: &ClosureEnvMap,
    ) -> (SlotSetId, Vec<bool>) {
        let meta = &self.nodes[callee_nid];
        let call_span = self.ast.expr_span(call_eid).unwrap_or(recv_span);
        let param_indices = self.call_arg_param_indices(meta, args, param_offset, positional);
        let max_idx = param_indices.iter().copied().max().map_or(0, |m| m + 1);
        let slot_count = meta.params.len().max(arg_vals.len()).max(max_idx);
        let mut supplied = vec![false; slot_count];
        let mut slots =
            vec![MappedArgSlot::plain(None, None, TaintVal::CLEAN, call_span); slot_count];
        for idx in 0..param_offset.min(arg_vals.len()) {
            supplied[idx] = true;
            let ex = if idx == 0 { receiver_expr } else { None };
            let ce = ex
                .and_then(|e| closure_envs.expr_env.get(&e.0).copied())
                .filter(|c| !c.is_empty());
            slots[idx] = MappedArgSlot {
                expr: ex,
                pun_def: None,
                src_path: Vec::new(),
                val: arg_vals[idx].clone(),
                span: recv_span,
                carried_env: ce,
            };
        }
        for (pos, arg) in args.iter().enumerate() {
            let pidx = param_indices[pos];
            if pidx < slot_count
                && let Some(av) = arg_vals.get(pos + param_offset)
            {
                supplied[pidx] = true;
                let pun_def = resolve_pun_def(self.resolved, call_eid, pos, arg);
                let ce = self.lookup_closure_env(closure_envs, arg.value, pun_def);
                slots[pidx] = MappedArgSlot {
                    expr: arg.value,
                    pun_def,
                    src_path: Vec::new(),
                    val: av.clone(),
                    span: arg.span,
                    carried_env: ce,
                };
            }
        }
        self.fill_omitted_default_slots(callee_nid, &supplied, call_span, summaries, &mut slots);
        (self.env_arena.alloc_slots(slots), supplied)
    }

    fn fill_omitted_default_slots(
        &mut self,
        callee_nid: usize,
        supplied: &[bool],
        call_span: Span,
        summaries: &[TaintSummary],
        slots: &mut [MappedArgSlot],
    ) {
        if self.nodes[callee_nid]
            .params
            .iter()
            .all(|p| p.default_nid.is_none())
        {
            return;
        }
        let mut prev_vals: Vec<TaintVal> = slots.iter().map(|s| s.val.clone()).collect();
        let params: Vec<(Option<ExprId>, Option<u32>)> = self.nodes[callee_nid]
            .params
            .iter()
            .map(|p| (p.default_expr, p.default_nid))
            .collect();
        for (pidx, (default_expr, default_nid)) in params.into_iter().enumerate() {
            if pidx < slots.len()
                && !supplied[pidx]
                && let Some(dnid) = default_nid
            {
                let dtv =
                    self.eval_omitted_param_default(dnid as usize, summaries, &prev_vals[..pidx]);
                prev_vals[pidx] = dtv.clone();
                let stored = self
                    .node_ret_closure_env
                    .get(dnid as usize)
                    .copied()
                    .unwrap_or(EnvId::EMPTY);
                let mut carried = if stored.is_empty() {
                    None
                } else {
                    let prev_id = self.env_arena.alloc_slots(slots[..pidx].to_vec());
                    let inst = self.env_arena.instantiate(stored, prev_id);
                    (!inst.is_empty()).then_some(inst)
                };
                let mut slot = MappedArgSlot::plain(default_expr, None, dtv, call_span);
                if let Some(flows) = self.flows.fn_ret_param_flows.get(&dnid)
                    && let Some(rf) = flows
                        .iter()
                        .find(|rf| rf.dst_path.is_empty() && rf.param_idx < pidx)
                {
                    let src = &slots[rf.param_idx];
                    let mut combined_path = src.src_path.clone();
                    combined_path.extend_from_slice(&rf.src_path);
                    if let Some(sce) = src.carried_env {
                        let proj = self.env_arena.project(sce, &combined_path);
                        self.env_arena.merge_opt(&mut carried, proj);
                    }
                    slot.expr = src.expr;
                    slot.pun_def = src.pun_def;
                    slot.src_path = combined_path;
                    slot.span = src.span;
                }
                slot.carried_env = carried;
                slots[pidx] = slot;
            }
        }
    }

    pub(super) fn flow_from_fn_returns(&self, cnids: &[u32]) -> ExprFlowVal {
        let mut out = ExprFlowVal::default();
        for &cnid in cnids {
            if let Some(s) = self.flows.fn_ret_sinks.get(&cnid) {
                merge_strings(&mut out.sinks, s);
            }
            if let Some(f) = self.flows.fn_ret_fns.get(&cnid) {
                merge_u32s(&mut out.fns, f);
            }
            if let Some(fs) = self.flows.fn_ret_field_sinks.get(&cnid) {
                out.field_sinks.merge_entries(fs);
            }
            if let Some(ff) = self.flows.fn_ret_field_fns.get(&cnid) {
                out.field_fns.merge_entries(ff);
            }
            if self.flows.fn_ret_collapsed.contains(&cnid) {
                out.collapsed = true;
            }
        }
        out
    }

    /// Collects all fn node IDs reachable directly or inside nested struct
    /// fields of `eid` (for Phase-2 call-graph edge wiring).
    pub(super) fn collect_expr_all_fn_nids(&self, eid: ExprId, out: &mut Vec<u32>) {
        let flow = self.eval_expr_flow(eid);
        merge_u32s(out, &flow.fns);
        for (_, fv) in flow.field_fns.iter() {
            merge_u32s(out, fv);
        }
    }

    /// Collects sinks and callable node IDs at exact `slot.src_path + field_path` inside `slot`.
    pub(super) fn collect_slot_path_flows(
        &self,
        slot: &MappedArgSlot,
        field_path: &[SymId],
        sinks_out: &mut Vec<String>,
        fns_out: &mut Vec<u32>,
    ) {
        let mut combined = slot.src_path.clone();
        combined.extend_from_slice(field_path);
        if let Some(e) = slot.expr {
            let flow = self.eval_expr_flow(e);
            if let Some(sv) = flow.field_sinks.get(&combined) {
                merge_strings(sinks_out, sv);
            }
            if let Some(fv) = flow.field_fns.get(&combined) {
                merge_u32s(fns_out, fv);
            }
        } else if let Some(d) = slot.pun_def {
            if let Some(fs) = self.flows.local_field_sinks.get(&d)
                && let Some(sv) = fs.get(&combined)
            {
                merge_strings(sinks_out, sv);
            }
            if let Some(ff) = self.flows.local_field_fns.get(&d)
                && let Some(fv) = ff.get(&combined)
            {
                merge_u32s(fns_out, fv);
            }
        }
    }
}
