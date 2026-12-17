//! Module-wide tail-call borrowed-parameter ownership planning, return-ABI
//! eligibility checks, and tail-argument `FrameCallable` exclusion (`R2-04`
//! `tail-codegen`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ApplyTarget, FuncId, ModuleRcPlan, NodeId, NodeKind, OwnershipMode, RegionId, ValueId,
    ValueOrigin, ZirModule, ZirType,
};

use crate::abi_map::ValRepr;
use crate::proof_fold::domain_fits_signed_i64;
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_lower_frame::push_child_regions;
use crate::ssa_lower_fuel::FuelSccPlan;
use crate::tail_call::{
    FuncTailPlan, analyze_func_tail_calls_with_plan, analyze_lambda_tail_calls, value_needs_rc,
};

/// Module-wide table recording which top-level functions carry an extra
/// `tail_borrow_mask: I64` parameter for cross-function tail ownership transfer
/// of RC-tracked `Borrowed` parameters (`O(|nodes|)` pre-pass).
#[derive(Clone, Debug, Default)]
pub(crate) struct TailBorrowPlan {
    needs_mask: Vec<bool>,
    borrowed_params: Vec<Vec<(usize, ValueId)>>,
    leaf_funcs: Vec<bool>,
}

impl TailBorrowPlan {
    /// Scans `zir` and `rc` once in `O(|nodes|)` time to determine which
    /// top-level functions may be reached via a cross-function `return_call`
    /// while accepting at least one RC-tracked `Borrowed` parameter.
    #[must_use]
    pub(crate) fn build(zir: &ZirModule, rc: &ModuleRcPlan) -> Self {
        let n = zir.funcs.len();
        let mut borrowed_params = Vec::with_capacity(n);
        let mut is_tier = vec![false; n];
        for tv in &zir.tier_variants {
            if let Some(slot) = is_tier.get_mut(tv.base_func.index()) {
                *slot = true;
            }
            if let Some(slot) = is_tier.get_mut(tv.variant_func.index()) {
                *slot = true;
            }
        }
        let mut eligible = vec![false; n];
        for (fid, fdef) in zir.funcs.iter_enumerated() {
            let bparams = collect_borrowed_rc_params(zir, rc, fdef.body);
            let ok = !bparams.is_empty()
                && !is_tier[fid.index()]
                && zir.intrinsic_of(fid).is_none()
                && bparams.iter().all(|&(idx, _)| idx < 64);
            eligible[fid.index()] = ok;
            borrowed_params.push(bparams);
        }
        let mut needs_mask = vec![false; n];
        for (fid, fdef) in zir.funcs.iter_enumerated() {
            mark_tail_callees_in_root(zir, rc, Some(fid), fdef.body, &eligible, &mut needs_mask);
        }
        for (_, node) in zir.nodes.iter_enumerated() {
            if let NodeKind::Lambda { body, .. } = node.kind {
                mark_tail_callees_in_root(zir, rc, None, body, &eligible, &mut needs_mask);
            }
        }
        let mut plan = Self {
            needs_mask,
            borrowed_params,
            leaf_funcs: Vec::new(),
        };
        plan.leaf_funcs = crate::tail_call::tree_shake_cg::compute_func_stack_guards_and_leaves(
            zir, rc, &plan, None,
        )
        .1;
        plan
    }

    /// Returns `true` when `fid`'s `CallConv::Tail` signature appends `tail_borrow_mask: I64`.
    #[inline]
    #[must_use]
    pub(crate) fn has_mask(&self, fid: FuncId) -> bool {
        self.needs_mask.get(fid.index()).copied().unwrap_or(false)
    }

    /// Returns `(param_index, param_vid)` pairs for RC-tracked `Borrowed` formal parameters of `fid`.
    #[inline]
    #[must_use]
    pub(crate) fn leaf_funcs(&self) -> &[bool] {
        &self.leaf_funcs
    }

    pub(crate) fn borrowed_of(&self, fid: FuncId) -> &[(usize, ValueId)] {
        self.borrowed_params
            .get(fid.index())
            .map_or(&[], Vec::as_slice)
    }
}

pub(crate) fn collect_borrowed_rc_params(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    body_rid: RegionId,
) -> Vec<(usize, ValueId)> {
    let (Some(reg), Some(rplan)) = (zir.regions.get(body_rid), rc.region(body_rid)) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for (idx, (&pvid, &mode)) in reg.params.iter().zip(rplan.param_modes.iter()).enumerate() {
        if mode == OwnershipMode::Borrowed && value_needs_rc(zir, pvid) {
            out.push((idx, pvid));
        }
    }
    out
}

fn mark_tail_callees_in_root(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    caller_fid: Option<FuncId>,
    root_rid: RegionId,
    eligible: &[bool],
    needs_mask: &mut [bool],
) {
    let mut work = vec![root_rid];
    let mut visited = FastHashSet::default();
    while let Some(rid) = work.pop() {
        if !visited.insert(rid) {
            continue;
        }
        let Some(rplan) = rc.region(rid) else {
            continue;
        };
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        let Some(nid) = rplan
            .node_order
            .iter()
            .rev()
            .copied()
            .find(|&n| zir.node_outputs(n) == Some(reg.results.as_slice()))
        else {
            continue;
        };
        let Some(node) = zir.nodes.get(nid) else {
            continue;
        };
        match node.kind {
            NodeKind::Apply {
                target: ApplyTarget::Direct(target_fid),
            } if Some(target_fid) != caller_fid => {
                if eligible.get(target_fid.index()).copied().unwrap_or(false) {
                    needs_mask[target_fid.index()] = true;
                }
            }
            NodeKind::Gamma { branches } => {
                work.extend_from_slice(zir.gamma_branches(branches).unwrap_or(&[]));
            }
            NodeKind::ElseHandle {
                arms, default_arm, ..
            } => {
                for arm in zir.else_arms(arms).unwrap_or(&[]) {
                    work.push(arm.handler);
                }
                work.extend(default_arm);
            }
            _ => {}
        }
    }
}

/// Pure `EdgeFact`-only `ValRepr` matching `proof_opts::select_val_repr`, used
/// during `proof_taint_refine` before `ModuleOptPlan` is finalized.
pub(crate) fn select_unopt_repr(zir: &ZirModule, vid: ValueId) -> ValRepr {
    let Some(f) = zir.edge_fact(vid) else {
        return ValRepr::BoxedWord;
    };
    if f.needs_rc() {
        return ValRepr::BoxedWord;
    }
    match &f.ty {
        ZirType::Unit | ZirType::State(_) => ValRepr::UnboxedUnit,
        ZirType::Bool => ValRepr::UnboxedBool,
        ZirType::F32 => ValRepr::UnboxedF32,
        ZirType::F64 => ValRepr::UnboxedF64,
        ZirType::Atom(Some(_)) => ValRepr::UnboxedAtom,
        ZirType::Int if f.domain.as_ref().is_some_and(domain_fits_signed_i64) => {
            ValRepr::UnboxedI64
        }
        _ => ValRepr::BoxedWord,
    }
}

/// Checks whether a tail-position `ApplyTarget::Direct(target_fid)` inside a
/// top-level function (`Some(caller_fid)`) or lambda (`None`) can be lowered
/// safely to Cranelift `return_call`.
#[expect(
    clippy::too_many_arguments,
    reason = "tail eligibility checks ZIR, RC, opt plan, borrow mask plan, fuel SCC, caller/callee IDs, and node arities"
)]
pub(crate) fn can_direct_tail_call(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    opt: Option<&ModuleOptPlan>,
    borrow: &TailBorrowPlan,
    fuel_scc: Option<&FuelSccPlan>,
    caller_fid: Option<FuncId>,
    caller_results: &[ValueId],
    nid: NodeId,
    target_fid: FuncId,
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> bool {
    if zir.intrinsic_of(target_fid).is_some()
        || rc.restituted_call(nid).is_some()
        || rc
            .callee_restitute()
            .propagated_calls
            .range((nid, 0)..=(nid, u32::MAX))
            .next()
            .is_some()
    {
        return false;
    }
    let Some(callee_def) = zir.funcs.get(target_fid) else {
        return false;
    };
    let Some(callee_reg) = zir.regions.get(callee_def.body) else {
        return false;
    };
    if inputs.len() != callee_reg.params.len() || outputs.len() != callee_reg.results.len() {
        return false;
    }
    if !borrow.borrowed_of(target_fid).is_empty() && !borrow.has_mask(target_fid) {
        return false;
    }
    if let (Some(cfid), Some(scc)) = (caller_fid, fuel_scc)
        && scc.effective.limit_of(cfid).is_some()
        && !scc.in_same_scc(cfid, target_fid)
    {
        return false;
    }
    if caller_fid.is_none() {
        // Lambda trampolines always return a single `BoxedWord` `(I64, I64)`.
        if callee_reg.results.len() != 1 {
            return false;
        }
        return opt.is_some_and(|o| o.repr(callee_reg.results[0]) == ValRepr::BoxedWord);
    }
    if caller_results.len() != callee_reg.results.len() {
        return false;
    }
    match opt {
        Some(o) => caller_results
            .iter()
            .zip(callee_reg.results.iter())
            .all(|(&cr, &tr)| o.repr(cr) == o.repr(tr)),
        None => {
            caller_results.len() == 1
                && select_unopt_repr(zir, caller_results[0])
                    == select_unopt_repr(zir, callee_reg.results[0])
        }
    }
}

/// Checks whether a tail-position `ApplyTarget::Indirect` inside a top-level
/// function (`Some(caller_fid)`) or lambda (`None`) can be lowered safely to
/// Cranelift `return_call_indirect`.
pub(crate) fn can_indirect_tail_call(
    opt: Option<&ModuleOptPlan>,
    fuel_scc: Option<&FuelSccPlan>,
    caller_fid: Option<FuncId>,
    caller_results: &[ValueId],
    inputs: &[ValueId],
    outputs: &[ValueId],
) -> bool {
    if inputs.is_empty() || outputs.len() != 1 {
        return false;
    }
    if inputs.len() - 1 > usize::from(u16::MAX) {
        return false;
    }
    if let (Some(cfid), Some(scc)) = (caller_fid, fuel_scc)
        && scc.effective.limit_of(cfid).is_some()
    {
        return false;
    }
    if caller_fid.is_none() {
        return true;
    }
    if caller_results.len() != 1 {
        return false;
    }
    opt.is_none_or(|o| o.repr(caller_results[0]) == ValRepr::BoxedWord)
}

/// Disables stack `FrameCallable` lowering for any `Lambda` whose value can
/// flow into a self-tail, direct `return_call`, or indirect `return_call_indirect`
/// argument so popping the caller frame never invalidates a stack closure slot.
pub(crate) fn disable_tail_arg_lambdas(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    opt: &ModuleOptPlan,
    fuel_scc: &FuelSccPlan,
    borrow: &TailBorrowPlan,
    is_frame: &mut [bool],
) {
    if !is_frame.iter().any(|&b| b) {
        return;
    }
    let (mut reg_work, mut child_buf, mut val_work) = (Vec::new(), Vec::new(), Vec::new());
    let mut parent_node: FastHashMap<RegionId, NodeId> = FastHashMap::default();
    let (mut visited_gen, mut gen_stamp) = (vec![0u32; zir.values.len()], 0u32);
    for (fid, fdef) in zir.funcs.iter_enumerated() {
        let plan =
            analyze_func_tail_calls_with_plan(zir, rc, opt, borrow, Some(fuel_scc), fid, fdef.body);
        collect_root_tail_args(
            zir,
            Some(fid),
            fdef.body,
            &plan,
            &mut reg_work,
            &mut child_buf,
            &mut parent_node,
            &mut val_work,
        );
        if !val_work.is_empty() {
            gen_stamp = gen_stamp.wrapping_add(1);
            mark_reaching_lambdas(
                zir,
                &parent_node,
                &mut val_work,
                &mut child_buf,
                &mut visited_gen,
                gen_stamp,
                is_frame,
            );
        }
    }
    for (_, node) in zir.nodes.iter_enumerated() {
        if let NodeKind::Lambda { body, .. } = node.kind {
            let plan = analyze_lambda_tail_calls(zir, rc, opt, borrow, body);
            if plan.is_empty() {
                continue;
            }
            collect_root_tail_args(
                zir,
                None,
                body,
                &plan,
                &mut reg_work,
                &mut child_buf,
                &mut parent_node,
                &mut val_work,
            );
            if !val_work.is_empty() {
                gen_stamp = gen_stamp.wrapping_add(1);
                mark_reaching_lambdas(
                    zir,
                    &parent_node,
                    &mut val_work,
                    &mut child_buf,
                    &mut visited_gen,
                    gen_stamp,
                    is_frame,
                );
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "root walk reuses scratch buffers across functions to preserve O(V + E) allocation complexity"
)]
fn collect_root_tail_args(
    zir: &ZirModule,
    caller_fid: Option<FuncId>,
    root_rid: RegionId,
    plan: &FuncTailPlan,
    reg_work: &mut Vec<RegionId>,
    child_buf: &mut Vec<RegionId>,
    parent_node: &mut FastHashMap<RegionId, NodeId>,
    val_work: &mut Vec<ValueId>,
) {
    parent_node.clear();
    val_work.clear();
    let mut visited = FastHashSet::default();
    reg_work.push(root_rid);
    while let Some(rid) = reg_work.pop() {
        if !visited.insert(rid) {
            continue;
        }
        if let Some(reg) = zir.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(node) = zir.nodes.get(nid) {
                    let is_self_apply = caller_fid.is_some_and(|fid| {
                        node.kind
                            == NodeKind::Apply {
                                target: ApplyTarget::Direct(fid),
                            }
                    });
                    if is_self_apply || plan.is_any_tail_apply(nid) {
                        val_work.extend_from_slice(zir.node_inputs(nid).unwrap_or(&[]));
                    }
                    child_buf.clear();
                    push_child_regions(zir, node.kind, child_buf);
                    for &child in child_buf.iter() {
                        parent_node.insert(child, nid);
                        reg_work.push(child);
                    }
                }
            }
        }
    }
}

fn mark_reaching_lambdas(
    zir: &ZirModule,
    parent_node: &FastHashMap<RegionId, NodeId>,
    val_work: &mut Vec<ValueId>,
    child_buf: &mut Vec<RegionId>,
    visited_gen: &mut [u32],
    gen_stamp: u32,
    is_frame: &mut [bool],
) {
    while let Some(vid) = val_work.pop() {
        let Some(seen) = visited_gen
            .get_mut(vid.index())
            .filter(|s| **s != gen_stamp)
        else {
            continue;
        };
        *seen = gen_stamp;
        let Some(vd) = zir.values.get(vid) else {
            continue;
        };
        match vd.origin {
            ValueOrigin::NodeOutput { node, .. } => {
                let Some(nd) = zir.nodes.get(node) else {
                    continue;
                };
                if matches!(nd.kind, NodeKind::Lambda { .. }) {
                    if let Some(slot) = is_frame.get_mut(node.index()) {
                        *slot = false;
                    }
                    continue;
                }
                val_work.extend_from_slice(zir.node_inputs(node).unwrap_or(&[]));
                if let NodeKind::LoadParam { index } = nd.kind
                    && let Some(&pv) = zir
                        .regions
                        .get(nd.region)
                        .and_then(|r| r.params.get(index as usize))
                {
                    val_work.push(pv);
                }
                child_buf.clear();
                push_child_regions(zir, nd.kind, child_buf);
                for &child in child_buf.iter() {
                    if let Some(creg) = zir.regions.get(child) {
                        val_work.extend_from_slice(&creg.results);
                    }
                }
            }
            ValueOrigin::RegionParam { region, .. } => {
                if let Some(&pnode) = parent_node.get(&region) {
                    val_work.extend_from_slice(zir.node_inputs(pnode).unwrap_or(&[]));
                    if matches!(
                        zir.nodes.get(pnode).map(|n| n.kind),
                        Some(NodeKind::Theta { .. })
                    ) && let Some(treg) = zir.regions.get(region)
                    {
                        val_work.extend_from_slice(&treg.results);
                    }
                }
            }
        }
    }
}

#[cfg(test)]
#[path = "tail_borrow_tests.rs"]
mod cov_tests;
