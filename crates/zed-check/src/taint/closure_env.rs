//! Higher-order parameter-call records (`ParamFnCall`, `OuterParamFnCall`),
//! collection-HOF parameter-callback recording, transitive capturing-closure
//! detection, and synthetic HOF slot builders (`R6-R9-U4`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{CallArg, ExprId};

use super::analyze::TaintBuilder;
pub(super) use super::closure_env_map::{
    ClosureEnvArena, ClosureEnvMap, EnvId, PathClosureEnv, SlotSetId,
};
use super::closure_env_ret::collect_owner_slots;
pub(super) use super::hof_carry::synth_hof_slots;
use super::lattice::TaintSet;
use super::outer_calls::CallChainMap;
use super::param_flow::{ParamPathBind, collection_hof_synth_args, is_collection_cb_pos};
use super::param_mask::{OuterCaptures, ParamMask};
use super::sink_unresolved::{MappedArgSlot, ResolvedCallArg};
use super::sink_val::resolve_pun_def;
use super::transfer::TaintVal;

/// Argument inside a recorded call to a captured outer callable parameter.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct OuterParamFnCallArg {
    pub(super) label: Option<SymId>,
    pub(super) param_mask: ParamMask,
    pub(super) outer: OuterCaptures,
    pub(super) taint: TaintSet,
}

/// Recorded inner call to `fn_param`/`field_path` of enclosing `owner_nid`,
/// with optional chained call steps for returned callables (`local d = t(); d(x)`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct OuterParamFnCall {
    pub(super) owner_nid: u32,
    pub(super) fn_param: usize,
    pub(super) field_path: Vec<SymId>,
    pub(super) args: Vec<OuterParamFnCallArg>,
    pub(super) chained_args: Vec<Vec<OuterParamFnCallArg>>,
}

pub(super) fn same_outer_call_shape(a: &OuterParamFnCall, b: &OuterParamFnCall) -> bool {
    a.owner_nid == b.owner_nid
        && a.fn_param == b.fn_param
        && a.field_path == b.field_path
        && a.args.len() == b.args.len()
        && a.chained_args.len() == b.chained_args.len()
        && a.args
            .iter()
            .zip(&b.args)
            .all(|(x, y)| x.label == y.label && x.param_mask == y.param_mask && x.outer == y.outer)
        && a.chained_args.iter().zip(&b.chained_args).all(|(sa, sb)| {
            sa.len() == sb.len()
                && sa.iter().zip(sb).all(|(x, y)| {
                    x.label == y.label && x.param_mask == y.param_mask && x.outer == y.outer
                })
        })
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
    arena: &mut ClosureEnvArena,
    arg: &OuterParamFnCallArg,
    callee_slots: SlotSetId,
    env: Option<EnvId>,
    cur_nid: Option<u32>,
    default_span: Span,
) -> ResolvedCallArg {
    let mut tv = TaintVal::from_set(arg.taint, TaintSet::CLEAN);
    let mut matched_one: Option<MappedArgSlot> = None;
    let mut match_count = 0usize;
    {
        let cslots = arena.slots(callee_slots);
        arg.param_mask.for_each_bit(|p| {
            if let Some(slot) = cslots.get(p) {
                tv.join_in_place(&slot.val);
                if matched_one.is_none() {
                    matched_one = Some(slot.clone());
                }
                match_count += 1;
            }
        });
    }
    let (matched, rem) = arg.outer.split_for_caller(cur_nid);
    tv.param_mask.union_assign(&matched);
    if let Some(env_id) = env
        && !env_id.is_empty()
    {
        let mut bound = Vec::new();
        for (owner, mask) in rem.entries() {
            bound.clear();
            collect_owner_slots(arena, env_id, *owner, &mut bound);
            if bound.is_empty() {
                tv.outer = tv.outer.add_owner(*owner, mask);
                continue;
            }
            for &b_slots_id in &bound {
                let b_slots = arena.slots(b_slots_id);
                mask.for_each_bit(|p| {
                    if let Some(slot) = b_slots.get(p) {
                        tv.join_in_place(&slot.val);
                        if matched_one.is_none() {
                            matched_one = Some(slot.clone());
                        }
                        match_count += 1;
                    }
                });
            }
        }
    } else if !rem.is_empty() {
        tv.outer = tv.outer.join(&rem);
    }
    let slot = if let Some(src) = matched_one {
        MappedArgSlot {
            expr: src.expr,
            pun_def: src.pun_def,
            src_path: if match_count == 1 {
                src.src_path
            } else {
                Vec::new()
            },
            val: tv,
            span: src.span,
            carried_env: if match_count == 1 {
                src.carried_env
            } else {
                None
            },
        }
    } else {
        MappedArgSlot::plain(None, None, tv, default_span)
    };
    ResolvedCallArg {
        label: arg.label,
        slot,
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct ParamFnCallArg {
    pub(super) label: Option<SymId>,
    pub(super) param_mask: ParamMask,
    pub(super) taint: TaintSet,
}

/// Recorded call through parameter `fn_param` (or nested `field_path`),
/// with optional chained call steps (`local d = t(); d(x)`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(super) struct ParamFnCall {
    pub(super) fn_param: usize,
    pub(super) field_path: Vec<SymId>,
    pub(super) args: Vec<ParamFnCallArg>,
    pub(super) chained_args: Vec<Vec<ParamFnCallArg>>,
}

type LocalParamAccessList = Vec<(ParamMask, Vec<SymId>)>;
type OuterParamAccessList = Vec<(u32, usize, Vec<SymId>)>;

impl TaintBuilder<'_> {
    /// Records synthetic `ParamFnCall` / `OuterParamFnCall` entries for collection
    /// HOF callbacks supplied via formal parameters, struct-parameter fields,
    /// outer-captured parameters, or mixed `if`/`match` branches.
    #[expect(
        clippy::too_many_arguments,
        reason = "collection HOF recorder scans parameter callbacks and emits synthetic ParamFnCall edges"
    )]
    pub(super) fn record_collection_hof_param_cbs(
        &mut self,
        call_eid: ExprId,
        mname: &str,
        recv_val: &TaintVal,
        args: &[CallArg],
        arg_vals: &[TaintVal],
        concrete_cb_indices: &[usize],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> (Vec<usize>, ParamMask) {
        let last_idx = args.len().saturating_sub(1);
        let mut param_cb_indices = Vec::new();
        let mut param_cb_infos: LocalParamAccessList = Vec::new();
        let mut outer_cb_infos: OuterParamAccessList = Vec::new();
        let mut cb_pmask = ParamMask::EMPTY;
        for (idx, arg) in args.iter().enumerate() {
            if !is_collection_cb_pos(self.interner, mname, arg, idx, last_idx) {
                continue;
            }
            let av = arg_vals.get(idx).unwrap_or(&TaintVal::CLEAN);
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
                    cb_pmask.union_assign(&pmask);
                    param_cb_infos.push((pmask, path));
                }
                outer_cb_infos.extend(outer_accs);
            }
        }
        if self.record_flows && (!param_cb_infos.is_empty() || !outer_cb_infos.is_empty()) {
            let mut extra_val = TaintVal::CLEAN;
            for (i, v) in arg_vals.iter().enumerate() {
                if !concrete_cb_indices.contains(&i) && !param_cb_indices.contains(&i) {
                    extra_val.join_in_place(v);
                }
            }
            self.emit_collection_hof_param_calls(
                mname,
                recv_val,
                &extra_val,
                param_cb_infos,
                outer_cb_infos,
            );
        }
        (param_cb_indices, cb_pmask)
    }

    fn emit_collection_hof_param_calls(
        &mut self,
        mname: &str,
        recv_val: &TaintVal,
        extra_val: &TaintVal,
        param_cb_infos: LocalParamAccessList,
        outer_cb_infos: OuterParamAccessList,
    ) {
        let synth = collection_hof_synth_args(mname, recv_val, extra_val);
        for (pmask, path) in param_cb_infos {
            self.record_synthetic_param_fn_call(&pmask, path, &synth);
        }
        if let Some(cur_nid) = self.cur_eval_nid
            && !outer_cb_infos.is_empty()
        {
            let outer_synth: Vec<OuterParamFnCallArg> = synth
                .iter()
                .enumerate()
                .map(|(i, a)| OuterParamFnCallArg {
                    label: a.label,
                    param_mask: a.param_mask.clone(),
                    outer: match (mname, i) {
                        ("fold" | "foldl" | "scan", 0) | ("foldr", 1) => extra_val.outer.clone(),
                        ("foldr", 2) => recv_val.outer.join(&extra_val.outer),
                        _ => recv_val.outer.clone(),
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
                        chained_args: Vec::new(),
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
        av: &TaintVal,
        is_concrete: bool,
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) -> (LocalParamAccessList, OuterParamAccessList) {
        let mut local_out = Vec::new();
        let mut outer_out = Vec::new();
        if is_concrete && av.param_mask.is_empty() && av.outer.is_empty() {
            return (local_out, outer_out);
        }
        if let Some(e) = arg.value {
            if let Some(cur_nid) = self.cur_eval_nid {
                let effective_owner = self.param_owner_for_node(cur_nid);
                let flow = self.eval_expr_flow_in(e, Some(effective_owner));
                for r in flow.param_refs {
                    if r.owner_nid == effective_owner {
                        local_out.push((ParamMask::single(r.param_idx), r.src_path));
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
                && !pmask.is_empty()
            {
                local_out.push((pmask, path));
            }
        } else if let Some(d) = resolve_pun_def(self.resolved, call_eid, idx, arg) {
            if let Some(b) = param_paths.get(&d) {
                if !b.pmask.is_empty() {
                    local_out.push((b.pmask.clone(), b.prefix.clone()));
                }
            } else if !av.param_mask.is_empty() {
                local_out.push((av.param_mask.clone(), Vec::new()));
            }
            for (owner, mask) in av.outer.entries() {
                mask.for_each_bit(|p| outer_out.push((*owner, p, Vec::new())));
            }
        }
        (local_out, outer_out)
    }

    /// Returns returned closures of `callee_nid` that (directly or transitively
    /// through nested returned closures such as curried lambdas) capture
    /// `callee_nid`'s parameters (`R6-R9-U4`).
    pub(super) fn returns_capturing_closure(&self, callee_nid: u32) -> Vec<u32> {
        let mut out = Vec::new();
        let mut check_root = |root: u32| {
            if self.closure_captures_owner(root, callee_nid) && !out.contains(&root) {
                out.push(root);
            }
        };
        if let Some(fns) = self.flows.fn_ret_fns.get(&callee_nid) {
            for &f in fns {
                check_root(f);
            }
        }
        if let Some(ff) = self.flows.fn_ret_field_fns.get(&callee_nid) {
            for (_, fns) in ff.iter() {
                for &f in fns {
                    check_root(f);
                }
            }
        }
        out
    }

    /// Iteratively checks whether `root` or any closure returned by `root`
    /// captures `owner_nid` (supporting arbitrary currying depth, `R6-R9-U4`).
    pub(super) fn closure_captures_owner(&self, root: u32, owner_nid: u32) -> bool {
        let mut stack = vec![root];
        let mut seen: FastHashSet<u32> = FastHashSet::default();
        while let Some(nid) = stack.pop() {
            if !seen.insert(nid) {
                continue;
            }
            let idx = nid as usize;
            if self
                .node_outer_param_fn_calls
                .get(idx)
                .is_some_and(|v| v.iter().any(|c| c.owner_nid == owner_nid))
                || self
                    .node_captured_pmask
                    .get(idx)
                    .is_some_and(|c| c.mask_for_owner(owner_nid).is_some())
            {
                return true;
            }
            if let Some(fns) = self.flows.fn_ret_fns.get(&nid) {
                stack.extend(fns.iter().copied());
            }
            if let Some(ff) = self.flows.fn_ret_field_fns.get(&nid) {
                for (_, fns) in ff.iter() {
                    stack.extend(fns.iter().copied());
                }
            }
        }
        false
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "forwards slot parameter, outer-parameter, or chained-call invocations to cur_eval_nid"
    )]
    pub(super) fn maybe_forward_slot_call(
        &mut self,
        fn_slot: &MappedArgSlot,
        callee_path: &[SymId],
        resolved_args: &[ResolvedCallArg],
        remaining_chain: &[Vec<ResolvedCallArg>],
        param_paths: &FastHashMap<DefId, ParamPathBind>,
        call_chains: &CallChainMap,
        expr_vals: &DenseMap<u32, TaintVal>,
    ) {
        if callee_path.is_empty()
            && fn_slot.src_path.is_empty()
            && let Some(chain) = call_chains.get_expr_or_def(fn_slot.expr, fn_slot.pun_def)
        {
            self.forward_call_chain_slot(chain, resolved_args, remaining_chain);
            return;
        }
        let access = if let Some(e) = fn_slot.expr {
            self.extract_param_field_access(e, param_paths, expr_vals)
        } else if let Some(d) = fn_slot.pun_def {
            param_paths
                .get(&d)
                .map(|b| (b.pmask.clone(), b.prefix.clone()))
                .or_else(|| {
                    (!fn_slot.val.param_mask.is_empty())
                        .then(|| (fn_slot.val.param_mask.clone(), Vec::new()))
                })
        } else {
            (!fn_slot.val.param_mask.is_empty())
                .then(|| (fn_slot.val.param_mask.clone(), Vec::new()))
        };
        if let Some((pmask, mut prefix)) = access
            && !pmask.is_empty()
        {
            prefix.extend_from_slice(&fn_slot.src_path);
            prefix.extend_from_slice(callee_path);
            self.forward_param_fn_call(&pmask, prefix, resolved_args, remaining_chain);
        }
        if !fn_slot.val.outer.is_empty() {
            let mut prefix = fn_slot.src_path.clone();
            prefix.extend_from_slice(callee_path);
            self.forward_outer_slot_call(
                &fn_slot.val.outer,
                &prefix,
                resolved_args,
                remaining_chain,
            );
        }
    }

    fn forward_param_fn_call(
        &mut self,
        fn_pmask: &ParamMask,
        field_path: Vec<SymId>,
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
        let fwd_args: Vec<ParamFnCallArg> = resolved_args.iter().map(to_arg).collect();
        let fwd_chain: Vec<Vec<ParamFnCallArg>> = remaining_chain
            .iter()
            .map(|step| step.iter().map(to_arg).collect())
            .collect();
        let mut params = Vec::new();
        fn_pmask.for_each_bit(|p| params.push(p));
        for caller_fn_param in params {
            self.push_param_fn_call(
                cur_nid as usize,
                ParamFnCall {
                    fn_param: caller_fn_param,
                    field_path: field_path.clone(),
                    args: fwd_args.clone(),
                    chained_args: fwd_chain.clone(),
                },
            );
        }
    }
}
