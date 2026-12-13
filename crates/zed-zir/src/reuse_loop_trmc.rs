//! Value-Hole Tail Recursion Modulo Constructor (TRMC) detection and module
//! driver (`design/05-01 §2.4.3(1)`).

use zed_ds::Id;

use crate::builder::ParamSpec;
use crate::facts::AliasClass;
use crate::ir::{ApplyTarget, FuncId, NodeId, NodeKind, PrimOp, RegionId, ZirModule};
use crate::rc_liveness::{ModuleLiveness, analyze_liveness, collect_child_regions};
use crate::rc_reuse::{ReuseLayout, alloc_layout};
use crate::validate::validate_module;

use super::clone::{
    CloneScratch, clone_region_iterative, region_topo_nodes, remap_module_metadata,
};
use super::emit::TrmcEmitter;
use super::trmc_emit::{TrmcFuncTarget, emit_trmc_lowered_func};
use super::trmc_purity::{
    compute_func_impure_mask, node_subtree_is_total_pure, type_contains_state,
};
use super::{ReuseLoopError, TrmcCandidate, TrmcHoleOp, TrmcLoweredFunc};

/// Detects all self-recursive constructor-tail functions in `module` eligible
/// for Value-Hole TRMC lowering in strictly `O(V + E)` iterative time.
#[must_use]
pub fn detect_trmc_candidates(module: &ZirModule) -> Vec<TrmcCandidate> {
    let Ok(liveness) = validate_module(module).and_then(|()| analyze_liveness(module)) else {
        return Vec::new();
    };
    detect_trmc_candidates_with_liveness(module, &liveness)
}

fn detect_trmc_candidates_with_liveness(
    module: &ZirModule,
    liveness: &ModuleLiveness,
) -> Vec<TrmcCandidate> {
    if module.nodes.iter_enumerated().any(|(_, n)| {
        matches!(
            n.kind,
            NodeKind::ParBool { .. } | NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. }
        )
    }) {
        return Vec::new();
    }
    let mut remap_nodes = vec![false; module.nodes.len()];
    for info in &module.remaps {
        if let Some(slot) = remap_nodes.get_mut(info.node.index()) {
            *slot = true;
        }
    }
    let mut keypath_regions = vec![false; module.regions.len()];
    for kp in &module.keypaths {
        if let Some(vdef) = module.values.get(kp.value)
            && let Some(slot) = keypath_regions.get_mut(vdef.region.index())
        {
            *slot = true;
        }
    }
    let func_impure = compute_func_impure_mask(module);
    let mut is_cryptosafe = vec![false; module.funcs.len()];
    for &cfid in &module.cryptosafe_funcs {
        if let Some(slot) = is_cryptosafe.get_mut(cfid.index()) {
            *slot = true;
        }
    }
    let mut out = Vec::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        if func_impure.get(fid.index()).copied().unwrap_or(true)
            || is_cryptosafe.get(fid.index()).copied().unwrap_or(false)
        {
            continue;
        }
        if let Some(cand) = analyze_trmc_func(
            module,
            liveness,
            &remap_nodes,
            &keypath_regions,
            fid,
            func.body,
        ) {
            out.push(cand);
        }
    }
    out
}

fn analyze_trmc_func(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    remap_nodes: &[bool],
    keypath_regions: &[bool],
    fid: FuncId,
    body: RegionId,
) -> Option<TrmcCandidate> {
    let reg = module.regions.get(body)?;
    if reg.results.len() != 1 || reg.params.is_empty() {
        return None;
    }
    if reg.params.iter().any(|&pv| {
        module
            .edge_fact(pv)
            .is_some_and(|ef| type_contains_state(&ef.ty))
    }) {
        return None;
    }
    if region_has_trmc_forbidden_node(module, body, remap_nodes, keypath_regions) {
        return None;
    }
    let order = region_topo_nodes(liveness, body);
    let &gamma_node = order.last()?;
    let NodeKind::Gamma { branches } = module.nodes.get(gamma_node).map(|n| n.kind)? else {
        return None;
    };
    if module.node_outputs(gamma_node) != Some(&[reg.results[0]]) {
        return None;
    }
    let brs = module.gamma_branches(branches).unwrap_or(&[]);
    if brs.len() != 2 {
        return None;
    }
    for &nid in &order[..order.len() - 1] {
        if region_or_node_has_self_call(module, fid, nid) {
            return None;
        }
    }
    let mut rec_match: Option<(u32, NodeId, NodeId, ReuseLayout, u32)> = None;
    for (bi, &br) in brs.iter().enumerate() {
        if region_has_self_call(module, fid, br) {
            if rec_match.is_some() {
                return None;
            }
            let (call_nid, ctor_nid, layout, hole_idx) =
                match_trmc_recursive_branch(module, liveness, fid, br)?;
            rec_match = Some((bi as u32, call_nid, ctor_nid, layout, hole_idx));
        }
    }
    let (
        recursive_branch_index,
        recursive_call_node,
        constructor_node,
        constructor_layout,
        hole_field_index,
    ) = rec_match?;
    Some(TrmcCandidate {
        func: fid,
        gamma_node,
        recursive_branch_index,
        recursive_call_node,
        constructor_node,
        constructor_layout,
        hole_field_index,
    })
}

fn match_trmc_recursive_branch(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    fid: FuncId,
    br: RegionId,
) -> Option<(NodeId, NodeId, ReuseLayout, u32)> {
    let reg = module.regions.get(br)?;
    let br_res = reg.results.first().copied()?;
    let order = region_topo_nodes(liveness, br);
    let mut found_call: Option<(NodeId, usize)> = None;
    for (pos, &nid) in order.iter().enumerate() {
        let kind = module.nodes.get(nid).map(|n| n.kind);
        if matches!(kind, Some(NodeKind::Apply { target: ApplyTarget::Direct(c) }) if c == fid) {
            if found_call.is_some() {
                return None;
            }
            found_call = Some((nid, pos));
        } else if node_children_have_self_call(module, fid, nid) {
            return None;
        }
    }
    let (call_nid, call_pos) = found_call?;
    let &[call_val] = module.node_outputs(call_nid).unwrap_or(&[]) else {
        return None;
    };
    let ctor_nid = *order.last()?;
    if ctor_nid == call_nid
        || reg.results.len() != 1
        || module.node_outputs(ctor_nid) != Some(&[br_res])
        || region_uses_value_except(module, br, call_val, Some(ctor_nid))
        || region_uses_value_except(module, br, br_res, None)
    {
        return None;
    }
    // Any node after `call_nid` (other than `ctor_nid`) is hoisted into Phase 1;
    // forbid hoisting non-TotalPure operations that could reverse failure order.
    for &post_nid in &order[call_pos + 1..] {
        if post_nid != ctor_nid && !node_subtree_is_total_pure(module, fid, post_nid) {
            return None;
        }
    }
    let layout = trmc_constructor_layout(module, ctor_nid)?;
    let ctor_ins = module.node_inputs(ctor_nid).unwrap_or(&[]);
    let mut hole_idx: Option<usize> = None;
    for (slot, &iv) in ctor_ins.iter().enumerate() {
        if iv == call_val {
            if hole_idx.is_some() {
                return None;
            }
            hole_idx = Some(slot);
        }
    }
    Some((call_nid, ctor_nid, layout, hole_idx? as u32))
}

fn push_node_children(
    module: &ZirModule,
    nid: NodeId,
    child_buf: &mut Vec<RegionId>,
    stack: &mut Vec<RegionId>,
) {
    if let Some(node) = module.nodes.get(nid) {
        child_buf.clear();
        let _ = collect_child_regions(module, node.kind, child_buf);
        stack.extend_from_slice(child_buf);
    }
}

fn region_uses_value_except(
    module: &ZirModule,
    root: RegionId,
    target: crate::ir::ValueId,
    allowed_node: Option<NodeId>,
) -> bool {
    let mut stack = vec![root];
    let mut child_buf = Vec::new();
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        if rid != root && reg.results.contains(&target) {
            return true;
        }
        for &nid in &reg.nodes {
            if allowed_node != Some(nid)
                && module
                    .node_inputs(nid)
                    .is_some_and(|ins| ins.contains(&target))
            {
                return true;
            }
            push_node_children(module, nid, &mut child_buf, &mut stack);
        }
    }
    false
}

fn trmc_constructor_layout(module: &ZirModule, nid: NodeId) -> Option<ReuseLayout> {
    match module.nodes.get(nid).map(|n| n.kind) {
        Some(NodeKind::Prim(PrimOp::TupleMake | PrimOp::ArrayMake | PrimOp::AtomWrap(_))) => {
            alloc_layout(module, nid)
        }
        _ => None,
    }
}

fn region_has_trmc_forbidden_node(
    module: &ZirModule,
    root: RegionId,
    remap_nodes: &[bool],
    keypath_regions: &[bool],
) -> bool {
    let mut stack = vec![root];
    let mut child_buf = Vec::new();
    while let Some(rid) = stack.pop() {
        if keypath_regions.get(rid.index()).copied().unwrap_or(false) {
            return true;
        }
        for &nid in module
            .regions
            .get(rid)
            .map_or(&[][..], |r| r.nodes.as_slice())
        {
            if remap_nodes.get(nid.index()).copied().unwrap_or(false)
                || matches!(
                    module.nodes.get(nid).map(|n| n.kind),
                    Some(NodeKind::Return | NodeKind::PortCall { .. })
                )
            {
                return true;
            }
            push_node_children(module, nid, &mut child_buf, &mut stack);
        }
    }
    false
}

pub(crate) fn region_has_self_call(module: &ZirModule, fid: FuncId, root: RegionId) -> bool {
    let mut stack = vec![root];
    let mut child_buf = Vec::new();
    while let Some(rid) = stack.pop() {
        for &nid in module
            .regions
            .get(rid)
            .map_or(&[][..], |r| r.nodes.as_slice())
        {
            if matches!(
                module.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::Apply { target: ApplyTarget::Direct(c) }) if c == fid
            ) {
                return true;
            }
            push_node_children(module, nid, &mut child_buf, &mut stack);
        }
    }
    false
}

fn region_or_node_has_self_call(module: &ZirModule, fid: FuncId, nid: NodeId) -> bool {
    matches!(
        module.nodes.get(nid).map(|n| n.kind),
        Some(NodeKind::Apply { target: ApplyTarget::Direct(c) }) if c == fid
    ) || node_children_have_self_call(module, fid, nid)
}

fn node_children_have_self_call(module: &ZirModule, fid: FuncId, nid: NodeId) -> bool {
    let mut child_buf = Vec::new();
    if let Some(node) = module.nodes.get(nid) {
        let _ = collect_child_regions(module, node.kind, &mut child_buf);
    }
    child_buf
        .into_iter()
        .any(|c| region_has_self_call(module, fid, c))
}

/// Lowers every detected Value-Hole TRMC function in `module` into an
/// `O(1)`-stack RVSDG `Theta` loop, returning the rebuilt validated [`ZirModule`]
/// (preserving all `remaps` and `keypaths`) and verified [`TrmcLoweredFunc`] records.
pub fn lower_trmc_module(
    module: &ZirModule,
) -> Result<(ZirModule, Vec<TrmcLoweredFunc>), ReuseLoopError> {
    validate_module(module)?;
    let liveness = analyze_liveness(module)?;
    let candidates = detect_trmc_candidates_with_liveness(module, &liveness);
    if candidates.is_empty() {
        return Ok((module.clone(), Vec::new()));
    }
    let mut cand_by_func: Vec<Option<TrmcCandidate>> = vec![None; module.funcs.len()];
    for c in candidates {
        cand_by_func[c.func.index()] = Some(c);
    }

    let mut e = TrmcEmitter::new();
    let mut scratch = CloneScratch::for_module(module);
    let mut func_remap: Vec<Option<FuncId>> = vec![None; module.funcs.len()];
    let mut lowered = Vec::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        let Some(orig_reg) = module.regions.get(func.body) else {
            continue;
        };
        let param_specs: Vec<ParamSpec> = orig_reg
            .params
            .iter()
            .map(|&pv| ParamSpec::new(module.edge_fact(pv).cloned().unwrap_or_default()))
            .collect();
        let (new_fid, new_body, new_params) =
            e.begin_function(func.name, &param_specs, func.exported, func.span);
        func_remap[fid.index()] = Some(new_fid);
        scratch.rmap.insert(func.body, new_body);
        if module.entry == Some(fid) {
            e.set_entry(new_fid);
        }
        if let Some(cand) = cand_by_func[fid.index()] {
            let theta_node = emit_trmc_lowered_func(
                module,
                &liveness,
                &mut e,
                cand,
                TrmcFuncTarget {
                    orig_body: func.body,
                    orig_reg,
                    new_body,
                    new_params: &new_params,
                },
                &mut scratch,
            );
            lowered.push(TrmcLoweredFunc {
                func: new_fid,
                theta_node,
                constructor_layout: cand.constructor_layout,
                hole_field_index: cand.hole_field_index,
                zero_init_op: TrmcHoleOp::BoxAllocZeroed,
                write_hole_op: TrmcHoleOp::WriteHoleSlot,
                abort_drop_safe: true,
            });
        } else {
            for (&old_p, &new_p) in orig_reg.params.iter().zip(new_params.iter()) {
                scratch.vmap.insert(old_p, new_p);
            }
            clone_region_iterative(module, &liveness, &mut e, func.body, new_body, &mut scratch);
        }
    }
    remap_module_metadata(module, &mut e, &scratch);
    let mut out = e.finish()?;
    finish_trmc_metadata(module, &func_remap, &scratch, &mut out);
    validate_module(&out)?;
    Ok((out, lowered))
}

fn finish_trmc_metadata(
    module: &ZirModule,
    func_remap: &[Option<FuncId>],
    scratch: &CloneScratch,
    out: &mut ZirModule,
) {
    crate::intrinsics_tiers::remap_intrinsics_metadata(module, func_remap, out);
    crate::ffi_meta::remap_ffi_metadata(module, func_remap, out);
    crate::linalg_ad_meta::remap_linalg_ad_metadata(module, func_remap, out);
    for ef in &mut out.edge_facts {
        if let AliasClass::Region(old_rid) = ef.alias {
            ef.alias = scratch
                .rmap
                .get(old_rid)
                .copied()
                .map_or(AliasClass::Shared, AliasClass::Region);
        }
    }
}
