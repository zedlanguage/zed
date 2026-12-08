//! Per-evaluation returned-closure capture environments (`ClosureEnvMap`),
//! collection-HOF parameter-callback recording (`R6-R7-U5`), and synthetic
//! HOF callback slot builders.

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{CallArg, ExprId};

use super::TaintSummary;
use super::analyze::TaintBuilder;
pub(super) use super::closure_env_map::{ClosureBinding, ClosureEnvMap, PathClosureEnv};
use super::hof_carry::{OuterCaptures, param_bit};
use super::lattice::TaintSet;
use super::param_flow::{ParamPathBind, collection_hof_synth_args, is_collection_cb_pos};
use super::sink_nested::MAX_FIELD_PATH_DEPTH;
use super::sink_unresolved::{MappedArgSlot, resolve_pun_def};
use super::transfer::TaintVal;

/// Argument inside a recorded call to a captured outer callable parameter.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct OuterParamFnCallArg {
    pub(super) label: Option<SymId>,
    pub(super) param_mask: u64,
    pub(super) outer: OuterCaptures,
    pub(super) taint: TaintSet,
}

/// Recorded inner call to `fn_param`/`field_path` of enclosing `owner_nid` (`R6-R7-U5`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct OuterParamFnCall {
    pub(super) owner_nid: u32,
    pub(super) fn_param: usize,
    pub(super) field_path: Vec<SymId>,
    pub(super) args: Vec<OuterParamFnCallArg>,
}

pub(super) fn strip_outer_owner(outer: &mut OuterCaptures, owner_nid: u32) {
    let mut write = 0usize;
    for read in 0..4 {
        if let Some((o, m)) = outer.slots[read]
            && o != owner_nid
        {
            outer.slots[write] = Some((o, m));
            write += 1;
        }
    }
    while write < 4 {
        outer.slots[write] = None;
        write += 1;
    }
}

pub(super) fn same_outer_call_shape(a: &OuterParamFnCall, b: &OuterParamFnCall) -> bool {
    a.owner_nid == b.owner_nid
        && a.fn_param == b.fn_param
        && a.field_path == b.field_path
        && a.args.len() == b.args.len()
        && a.args
            .iter()
            .zip(&b.args)
            .all(|(x, y)| x.label == y.label && x.param_mask == y.param_mask && x.outer == y.outer)
}

pub(super) enum HofCallback {
    Node {
        nid: usize,
        lam_eid: Option<ExprId>,
        arg_span: Span,
    },
    Sink {
        name: String,
        span: Span,
    },
}

pub(super) fn instantiate_outer_arg(
    arg: &OuterParamFnCallArg,
    callee_slots: &[MappedArgSlot],
    env: Option<&[ClosureBinding]>,
    cur_nid: Option<u32>,
    default_span: Span,
) -> (Option<SymId>, TaintVal, Option<ExprId>, Span) {
    let mut tv = TaintVal::from_set(arg.taint, TaintSet::CLEAN);
    let mut expr = None;
    let mut span = default_span;
    for (p, slot) in callee_slots.iter().enumerate() {
        if (arg.param_mask >> p.min(63)) & 1 != 0 {
            tv = tv.join(slot.val);
            if expr.is_none() {
                expr = slot.expr;
                span = slot.span;
            }
        }
    }
    let (matched, rem) = arg.outer.split_for_caller(cur_nid);
    tv.param_mask |= matched;
    if let Some(entries) = env {
        for (owner, mask) in rem.slots.into_iter().flatten() {
            let mut matched_any = false;
            for b in entries.iter().filter(|b| b.owner == owner) {
                matched_any = true;
                for (p, slot) in b.slots.iter().enumerate() {
                    if (mask >> p.min(63)) & 1 != 0 {
                        tv = tv.join(slot.val);
                        if expr.is_none() {
                            expr = slot.expr;
                            span = slot.span;
                        }
                    }
                }
            }
            if !matched_any {
                tv.outer = tv.outer.add_owner(owner, mask);
            }
        }
        tv.outer.saturated |= rem.saturated;
    } else {
        tv.outer = tv.outer.join(rem);
    }
    (arg.label, tv, expr, span)
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct ParamFnCallArg {
    pub(super) label: Option<SymId>,
    pub(super) param_mask: u64,
    pub(super) taint: TaintSet,
}

/// Recorded call through parameter `fn_param` (or nested `field_path`, `O-B6`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct ParamFnCall {
    pub(super) fn_param: usize,
    pub(super) field_path: Vec<SymId>,
    pub(super) args: Vec<ParamFnCallArg>,
}

pub(super) fn synth_hof_slots(
    mname: &str,
    recv_val: TaintVal,
    extra_val: TaintVal,
    span: Span,
) -> Vec<MappedArgSlot> {
    let elem = TaintVal {
        val: recv_val.val,
        domain: TaintSet::CLEAN,
        secret: recv_val.secret,
        param_mask: recv_val.param_mask,
        outer: recv_val.outer,
    };
    let mk = |val: TaintVal| MappedArgSlot {
        expr: None,
        pun_def: None,
        src_path: Vec::new(),
        val,
        span,
        carried_env: None,
    };
    match mname {
        "fold" | "foldl" | "scan" => vec![mk(extra_val), mk(elem), mk(elem)],
        "foldr" => vec![mk(elem), mk(extra_val), mk(elem.join(extra_val))],
        _ => vec![mk(elem), mk(elem)],
    }
}

type LocalParamAccessList = Vec<(u64, Vec<SymId>)>;
type OuterParamAccessList = Vec<(u32, usize, Vec<SymId>)>;

impl TaintBuilder<'_> {
    /// Records synthetic `ParamFnCall` / `OuterParamFnCall` entries for collection
    /// HOF callbacks supplied via formal parameters, struct-parameter fields,
    /// outer-captured parameters, or mixed `if`/`match` branches (`R6-R7-U5`).
    #[expect(
        clippy::too_many_arguments,
        reason = "collection HOF recorder scans parameter callbacks and emits synthetic ParamFnCall edges"
    )]
    pub(super) fn record_collection_hof_param_cbs(
        &mut self,
        call_eid: ExprId,
        mname: &str,
        recv_val: TaintVal,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        concrete_cb_indices: &[usize],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> (Vec<usize>, u64) {
        let last_idx = args.len().saturating_sub(1);
        let mut param_cb_indices = Vec::new();
        let mut param_cb_infos: Vec<(u64, Vec<SymId>)> = Vec::new();
        let mut outer_cb_infos: Vec<(u32, usize, Vec<SymId>)> = Vec::new();
        let mut cb_pmask = 0u64;
        for (idx, arg) in args.iter().enumerate() {
            if !is_collection_cb_pos(self.interner, mname, arg, idx, last_idx) {
                continue;
            }
            let av = arg_vals.get(idx).copied().unwrap_or(TaintVal::CLEAN);
            let is_concrete = concrete_cb_indices.contains(&idx);
            let (local_accs, outer_accs) = self.resolve_arg_param_accesses(
                call_eid,
                idx,
                arg,
                av,
                is_concrete,
                param_paths,
                expr_vals,
            );
            if !local_accs.is_empty() || !outer_accs.is_empty() {
                param_cb_indices.push(idx);
                for (pmask, path) in local_accs {
                    cb_pmask |= pmask;
                    param_cb_infos.push((pmask, path));
                }
                outer_cb_infos.extend(outer_accs);
            }
        }
        if self.record_flows && (!param_cb_infos.is_empty() || !outer_cb_infos.is_empty()) {
            let extra_val = arg_vals
                .iter()
                .enumerate()
                .filter(|&(i, _)| {
                    !concrete_cb_indices.contains(&i) && !param_cb_indices.contains(&i)
                })
                .fold(TaintVal::CLEAN, |acc, (_, &v)| acc.join(v));
            self.emit_collection_hof_param_calls(
                mname,
                recv_val,
                extra_val,
                param_cb_infos,
                outer_cb_infos,
            );
        }
        (param_cb_indices, cb_pmask)
    }

    fn emit_collection_hof_param_calls(
        &mut self,
        mname: &str,
        recv_val: TaintVal,
        extra_val: TaintVal,
        param_cb_infos: Vec<(u64, Vec<SymId>)>,
        outer_cb_infos: Vec<(u32, usize, Vec<SymId>)>,
    ) {
        let synth = collection_hof_synth_args(mname, recv_val, extra_val);
        for (pmask, path) in param_cb_infos {
            self.record_synthetic_param_fn_call(pmask, path, &synth);
        }
        if let Some(cur_nid) = self.cur_eval_nid
            && !outer_cb_infos.is_empty()
        {
            let outer_synth: Vec<OuterParamFnCallArg> = synth
                .iter()
                .enumerate()
                .map(|(i, a)| OuterParamFnCallArg {
                    label: a.label,
                    param_mask: a.param_mask,
                    outer: match (mname, i) {
                        ("fold" | "foldl" | "scan", 0) | ("foldr", 1) => extra_val.outer,
                        ("foldr", 2) => recv_val.outer.join(extra_val.outer),
                        _ => recv_val.outer,
                    },
                    taint: a.taint,
                })
                .collect();
            for (owner_nid, fn_param, field_path) in outer_cb_infos {
                self.push_outer_param_fn_call(
                    cur_nid as usize,
                    OuterParamFnCall {
                        owner_nid,
                        fn_param,
                        field_path,
                        args: outer_synth.clone(),
                    },
                );
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "resolves direct, mixed-branch, and outer-captured parameter callback references for HOF args"
    )]
    fn resolve_arg_param_accesses(
        &self,
        call_eid: ExprId,
        idx: usize,
        arg: &CallArg,
        av: TaintVal,
        is_concrete: bool,
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> (LocalParamAccessList, OuterParamAccessList) {
        let mut local_out = Vec::new();
        let mut outer_out = Vec::new();
        if is_concrete && av.param_mask == 0 && av.outer.is_empty() {
            return (local_out, outer_out);
        }
        if let Some(e) = arg.value {
            if let Some(cur_nid) = self.cur_eval_nid {
                let effective_owner = self.param_owner_for_node(cur_nid);
                let flow = self.eval_expr_flow_in(e, Some(effective_owner));
                for r in flow.param_refs {
                    if r.owner_nid == effective_owner {
                        local_out.push((param_bit(r.param_idx), r.src_path));
                    } else {
                        outer_out.push((r.owner_nid, r.param_idx, r.src_path));
                    }
                }
            }
            if local_out.is_empty()
                && outer_out.is_empty()
                && !is_concrete
                && let Some((pmask, path)) =
                    self.extract_param_field_access(e, param_paths, expr_vals)
                && pmask != 0
            {
                local_out.push((pmask, path));
            }
        } else if let Some(d) = resolve_pun_def(self.resolved, call_eid, idx, arg) {
            if let Some(b) = param_paths.get(&d) {
                if b.pmask != 0 {
                    local_out.push((b.pmask, b.prefix.clone()));
                }
            } else if av.param_mask != 0 {
                local_out.push((av.param_mask, Vec::new()));
            }
            for (owner, mask) in av.outer.slots.into_iter().flatten() {
                for p in 0..64 {
                    if (mask >> p) & 1 != 0 {
                        outer_out.push((owner, p, Vec::new()));
                    }
                }
            }
        }
        (local_out, outer_out)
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

    pub(super) fn maybe_forward_slot_call(
        &mut self,
        fn_slot: &MappedArgSlot,
        callee_path: &[SymId],
        resolved_args: &[(Option<SymId>, TaintVal, Option<ExprId>, Span)],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) {
        let access = if let Some(e) = fn_slot.expr {
            self.extract_param_field_access(e, param_paths, expr_vals)
        } else if let Some(d) = fn_slot.pun_def {
            param_paths
                .get(&d)
                .map(|b| (b.pmask, b.prefix.clone()))
                .or_else(|| {
                    (fn_slot.val.param_mask != 0).then_some((fn_slot.val.param_mask, Vec::new()))
                })
        } else {
            (fn_slot.val.param_mask != 0).then_some((fn_slot.val.param_mask, Vec::new()))
        };
        if let Some((pmask, mut prefix)) = access
            && pmask != 0
            && prefix.len() + fn_slot.src_path.len() + callee_path.len() <= MAX_FIELD_PATH_DEPTH
        {
            prefix.extend_from_slice(&fn_slot.src_path);
            prefix.extend_from_slice(callee_path);
            self.forward_param_fn_call(pmask, prefix, resolved_args);
        }
    }

    fn forward_param_fn_call(
        &mut self,
        fn_pmask: u64,
        field_path: Vec<SymId>,
        resolved_args: &[(Option<SymId>, TaintVal, Option<ExprId>, Span)],
    ) {
        let Some(cur_nid) = self.cur_eval_nid else {
            return;
        };
        let fwd_args: Vec<ParamFnCallArg> = resolved_args
            .iter()
            .map(|&(_, tv, _, _)| ParamFnCallArg {
                label: None,
                param_mask: tv.param_mask,
                taint: tv.effective(),
            })
            .collect();
        for caller_fn_param in 0..64 {
            if (fn_pmask >> caller_fn_param) & 1 != 0 {
                self.push_param_fn_call(
                    cur_nid as usize,
                    ParamFnCall {
                        fn_param: caller_fn_param,
                        field_path: field_path.clone(),
                        args: fwd_args.clone(),
                    },
                );
            }
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "domain-taint combinator joins callback output into domain or value slot for rekey/reindex"
    )]
    pub(super) fn finish_domain_hof_val(
        &self,
        mname: &str,
        arg_pos: usize,
        arg_label: Option<SymId>,
        recv_val: TaintVal,
        cb: &TaintSummary,
        cb_out_taint: TaintSet,
        carried_secret: TaintSet,
        cb_pmask: u64,
        outer: OuterCaptures,
    ) -> TaintVal {
        let is_rekey_val_cb = matches!(mname, "rekey" | "reindex")
            && match arg_label.and_then(|s| self.interner.resolve(s)) {
                Some("val" | "value" | "valFn") => true,
                Some("key" | "keyFn") => false,
                _ => arg_pos > 0,
            };
        let (val, domain) = if is_rekey_val_cb {
            (
                recv_val.val.join(cb_out_taint),
                recv_val.domain.join(cb.domain_taint),
            )
        } else {
            (
                recv_val.val,
                recv_val.domain.join(cb_out_taint).join(cb.domain_taint),
            )
        };
        TaintVal {
            val,
            domain,
            secret: carried_secret.join(cb.secret_taint),
            param_mask: recv_val.param_mask | cb_pmask,
            outer,
        }
    }
}
