//! Shared `O(V + E)` module index, effect classification, and top-level
//! fusion candidate dispatcher for `zed-opt::rec_fuse`.

use zed_ds::Id;
use zed_intern::SymId;
use zed_zir::rc_liveness::{ModuleLiveness, analyze_liveness};
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin,
    ZirModule,
};

use super::RecFuseConfig;
pub(crate) use super::analyze_effects::{
    compute_func_impure_mask, intervening_order_ok, is_strictly_forced_in_region,
    node_subtree_effect, region_effect,
};
use super::analyze_rec::{
    detect_fold_consumer, detect_trmc_list, detect_trmc_stage2, find_deforest_in_region,
    find_trmc_stage_in_region,
};
use super::analyze_reindex::{ReindexMapCand, find_reindex_map_in_region};
use super::analyze_stream::{ThetaStreamCand, find_theta_stream_in_region};

/// Worst-case observable effect of an RVSDG region subtree.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum OptEffect {
    TotalPure,
    MayFailPure,
    Impure,
}

/// Detected TRMC list-building function (`TupleMake(head, rec)`).
#[derive(Clone, Copy, Debug)]
pub(crate) struct OptTrmcFunc {
    pub(crate) body: RegionId,
    pub(crate) gamma_node: NodeId,
    pub(crate) rec_bi: usize,
    pub(crate) base_bi: usize,
    pub(crate) rec_br: RegionId,
    pub(crate) base_br: RegionId,
    pub(crate) call_node: NodeId,
    pub(crate) ctor_node: NodeId,
    pub(crate) nil_tag: SymId,
    pub(crate) effect: OptEffect,
}

/// Detected tail-recursive list-folding consumer function.
#[derive(Clone, Copy, Debug)]
pub(crate) struct OptFoldFunc {
    pub(crate) body: RegionId,
    pub(crate) base_br: RegionId,
    pub(crate) rec_br: RegionId,
    pub(crate) list_slot: usize,
    pub(crate) acc_slot: usize,
    pub(crate) nil_tag: SymId,
    pub(crate) base_acc_param: ValueId,
    pub(crate) rec_acc_param: ValueId,
    pub(crate) hd_node: NodeId,
    pub(crate) hd_val: ValueId,
    pub(crate) tl_node: NodeId,
    pub(crate) tail_call: NodeId,
    pub(crate) effect: OptEffect,
}

/// Detected TRMC stage-2 list-mapping function (`map(xs, extra...)`).
#[derive(Clone, Debug)]
pub(crate) struct OptTrmcStage2 {
    pub(crate) trmc: OptTrmcFunc,
    pub(crate) base_extra_params: Vec<ValueId>,
    pub(crate) rec_extra_params: Vec<ValueId>,
    pub(crate) hd_node: NodeId,
    pub(crate) hd_val: ValueId,
    pub(crate) tl_node: NodeId,
}

/// Matched `RecDeforest` rewrite site.
#[derive(Clone, Copy, Debug)]
pub(crate) struct DeforestCand {
    pub(crate) caller_func: FuncId,
    pub(crate) caller_region: RegionId,
    pub(crate) producer_func: FuncId,
    pub(crate) consumer_func: FuncId,
    pub(crate) prod_call: NodeId,
    pub(crate) cons_call: NodeId,
    pub(crate) mid_val: ValueId,
    pub(crate) prod: OptTrmcFunc,
    pub(crate) cons: OptFoldFunc,
}

/// Matched `TrmcStageFuse` rewrite site.
#[derive(Clone, Debug)]
pub(crate) struct TrmcStageCand {
    pub(crate) caller_func: FuncId,
    pub(crate) caller_region: RegionId,
    pub(crate) stage1_func: FuncId,
    pub(crate) stage2_func: FuncId,
    pub(crate) stage1_call: NodeId,
    pub(crate) stage2_call: NodeId,
    pub(crate) mid_val: ValueId,
    pub(crate) stage1: OptTrmcFunc,
    pub(crate) stage2: OptTrmcStage2,
}

/// Next fusion candidate discovered in deterministic module order.
#[derive(Clone, Debug)]
pub(crate) enum FusionCandidate {
    Deforest(DeforestCand),
    TrmcStage(TrmcStageCand),
    ThetaStream(ThetaStreamCand),
    ReindexMap(ReindexMapCand),
}

/// Shared `O(V + E)` per-round module index.
pub(crate) struct AnalyzeIdx {
    pub(crate) liveness: ModuleLiveness,
    pub(crate) use_counts: Vec<u32>,
    pub(crate) remap_nodes: Vec<bool>,
    pub(crate) keypath_regions: Vec<bool>,
    pub(crate) func_impure: Vec<bool>,
}

/// Finds the first sound fusion candidate in `module` in strictly `O(V + E)` time.
pub(crate) fn find_next_candidate(
    module: &ZirModule,
    config: &RecFuseConfig,
) -> Option<FusionCandidate> {
    let idx = build_analyze_idx(module)?;
    let trmcs: Vec<Option<OptTrmcFunc>> = module
        .funcs
        .iter_enumerated()
        .map(|(fid, _)| detect_trmc_list(module, &idx, fid))
        .collect();
    let folds: Vec<Option<OptFoldFunc>> = module
        .funcs
        .iter_enumerated()
        .map(|(fid, _)| detect_fold_consumer(module, &idx, fid))
        .collect();
    let stage2s: Vec<Option<OptTrmcStage2>> = trmcs
        .iter()
        .map(|opt| opt.and_then(|t| detect_trmc_stage2(module, &idx, t)))
        .collect();

    for (fid, func) in module.funcs.iter_enumerated() {
        let rid = func.body;
        if config.enable_deforest
            && let Some(c) = find_deforest_in_region(module, &idx, &trmcs, &folds, fid, rid)
        {
            return Some(FusionCandidate::Deforest(c));
        }
        if config.enable_trmc_stage_fuse
            && let Some(c) = find_trmc_stage_in_region(module, &idx, &trmcs, &stage2s, fid, rid)
        {
            return Some(FusionCandidate::TrmcStage(c));
        }
        if config.enable_container_fuse {
            if let Some(c) = find_theta_stream_in_region(module, &idx, fid, rid) {
                return Some(FusionCandidate::ThetaStream(c));
            }
            if let Some(c) = find_reindex_map_in_region(module, &idx, fid, rid) {
                return Some(FusionCandidate::ReindexMap(c));
            }
        }
    }
    None
}

fn build_analyze_idx(module: &ZirModule) -> Option<AnalyzeIdx> {
    let liveness = analyze_liveness(module).ok()?;
    let mut use_counts = vec![0u32; module.values.len()];
    for (_, reg) in module.regions.iter_enumerated() {
        for &rv in &reg.results {
            use_counts[rv.index()] = use_counts[rv.index()].saturating_add(1);
        }
    }
    for (nid, _) in module.nodes.iter_enumerated() {
        for &iv in module.node_inputs(nid).unwrap_or(&[]) {
            use_counts[iv.index()] = use_counts[iv.index()].saturating_add(1);
        }
    }
    for kp in &module.keypaths {
        use_counts[kp.value.index()] = use_counts[kp.value.index()].saturating_add(1);
        if let Some(s) = kp.source {
            use_counts[s.index()] = use_counts[s.index()].saturating_add(1);
        }
        for step in kp.keypath.as_slice() {
            if let Some(dv) = step.dynamic_value() {
                use_counts[dv.index()] = use_counts[dv.index()].saturating_add(1);
            }
        }
    }
    let mut remap_nodes = vec![false; module.nodes.len()];
    for info in &module.remaps {
        remap_nodes[info.node.index()] = true;
    }
    let mut keypath_regions = vec![false; module.regions.len()];
    for kp in &module.keypaths {
        keypath_regions[module.values.as_slice()[kp.value.index()].region.index()] = true;
    }
    let func_impure = compute_func_impure_mask(module);
    Some(AnalyzeIdx {
        liveness,
        use_counts,
        remap_nodes,
        keypath_regions,
        func_impure,
    })
}

pub(crate) fn topo_nodes(liveness: &ModuleLiveness, rid: RegionId) -> &[NodeId] {
    liveness
        .region(rid)
        .map_or(&[][..], |rl| rl.node_order.as_slice())
}

pub(crate) fn collect_children(module: &ZirModule, kind: NodeKind, out: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => out.push(body),
        NodeKind::Gamma { branches } => {
            out.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            out.push(body);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                out.push(arm.handler);
            }
            if let Some(def) = default_arm {
                out.push(def);
            }
        }
        _ => {}
    }
}

pub(crate) fn region_has_meta(module: &ZirModule, idx: &AnalyzeIdx, root: RegionId) -> bool {
    let mut stack = vec![root];
    let mut child_buf = Vec::new();
    while let Some(rid) = stack.pop() {
        if idx
            .keypath_regions
            .get(rid.index())
            .copied()
            .unwrap_or(false)
        {
            return true;
        }
        for &nid in &module.regions.as_slice()[rid.index()].nodes {
            if idx.remap_nodes.get(nid.index()).copied().unwrap_or(false) {
                return true;
            }
            child_buf.clear();
            collect_children(
                module,
                module.nodes.as_slice()[nid.index()].kind,
                &mut child_buf,
            );
            stack.extend_from_slice(&child_buf);
        }
    }
    false
}

pub(crate) fn region_uses_except(
    module: &ZirModule,
    root: RegionId,
    target: ValueId,
    allowed: Option<NodeId>,
) -> bool {
    let mut stack = vec![root];
    let mut child_buf = Vec::new();
    while let Some(rid) = stack.pop() {
        let reg = &module.regions.as_slice()[rid.index()];
        if rid != root && reg.results.contains(&target) {
            return true;
        }
        for &nid in &reg.nodes {
            if allowed != Some(nid) && module.node_inputs(nid).unwrap_or(&[]).contains(&target) {
                return true;
            }
            child_buf.clear();
            collect_children(
                module,
                module.nodes.as_slice()[nid.index()].kind,
                &mut child_buf,
            );
            stack.extend_from_slice(&child_buf);
        }
    }
    false
}

pub(crate) fn region_has_self(module: &ZirModule, fid: FuncId, root: RegionId) -> bool {
    let mut stack = vec![root];
    let mut child_buf = Vec::new();
    while let Some(rid) = stack.pop() {
        for &nid in &module.regions.as_slice()[rid.index()].nodes {
            if matches!(
                module.nodes.as_slice()[nid.index()].kind,
                NodeKind::Apply { target: ApplyTarget::Direct(c) } if c == fid
            ) {
                return true;
            }
            child_buf.clear();
            collect_children(
                module,
                module.nodes.as_slice()[nid.index()].kind,
                &mut child_buf,
            );
            stack.extend_from_slice(&child_buf);
        }
    }
    false
}

pub(crate) fn const_atom_node(module: &ZirModule, v: ValueId) -> Option<(NodeId, SymId)> {
    match module.values.as_slice()[(v).index()].origin {
        ValueOrigin::NodeOutput { node, index: 0 } => {
            match module.nodes.as_slice()[(node).index()].kind {
                NodeKind::Const(cid) => match module.consts.as_slice()[(cid).index()] {
                    ConstVal::Atom(s) => Some((node, s)),
                    _ => None,
                },
                _ => None,
            }
        }
        _ => None,
    }
}

#[expect(
    clippy::type_complexity,
    reason = "returns matched nil tag, polarity, predicate node, and optional nil const node/value"
)]
pub(crate) fn detect_nil_dispatch(
    module: &ZirModule,
    gamma_node: NodeId,
    target: ValueId,
) -> Option<(SymId, bool, NodeId, Option<(NodeId, ValueId)>)> {
    let pred = module.node_inputs(gamma_node).unwrap_or(&[])[0];
    let ValueOrigin::NodeOutput { node, index: 0 } =
        module.values.as_slice()[(pred).index()].origin
    else {
        return None;
    };
    let ins = module.node_inputs(node).unwrap_or(&[]);
    let is_eq = match module.nodes.as_slice()[(node).index()].kind {
        NodeKind::Prim(PrimOp::AtomIs(sym)) => {
            return (ins == [target]).then_some((sym, true, node, None));
        }
        NodeKind::Prim(PrimOp::Eq) => true,
        NodeKind::Prim(PrimOp::Ne) => false,
        _ => return None,
    };
    if ins.len() != 2 {
        return None;
    }
    let nil_val = if ins[0] == target {
        ins[1]
    } else if ins[1] == target {
        ins[0]
    } else {
        return None;
    };
    let (nil_node, sym) = const_atom_node(module, nil_val)?;
    Some((sym, is_eq, node, Some((nil_node, nil_val))))
}

pub(crate) fn nil_dispatch_body_ok(
    module: &ZirModule,
    use_counts: &[u32],
    body: RegionId,
    pred_node: NodeId,
    opt_nil: Option<(NodeId, ValueId)>,
) -> bool {
    let reg = &module.regions.as_slice()[body.index()];
    let pred_val = module.node_outputs(pred_node).unwrap_or(&[])[0];
    if module.nodes.as_slice()[pred_node.index()].region != body
        || use_counts[pred_val.index()] != 1
    {
        return false;
    }
    match opt_nil {
        Some((nc, nv)) => {
            module.nodes.as_slice()[nc.index()].region == body
                && use_counts[nv.index()] == 1
                && reg.nodes.len() == 3
        }
        None => reg.nodes.len() == 2,
    }
}

pub(crate) fn extract_cons_unpack(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    br: RegionId,
    xs_fwd: ValueId,
    allowed_tl: NodeId,
) -> Option<(NodeId, ValueId, NodeId, ValueId)> {
    let (mut hd, mut tl) = (None, None);
    for &nid in topo_nodes(liveness, br) {
        if module.node_inputs(nid).unwrap_or(&[]).contains(&xs_fwd) {
            let out0 = module.node_outputs(nid).unwrap_or(&[])[0];
            match module.nodes.as_slice()[(nid).index()].kind {
                NodeKind::Prim(PrimOp::TupleGet(0)) if hd.is_none() => hd = Some((nid, out0)),
                NodeKind::Prim(PrimOp::TupleGet(1)) if tl.is_none() => tl = Some((nid, out0)),
                _ => return None,
            }
        }
    }
    let ((hn, hv), (tn, tv)) = (hd?, tl?);
    (!region_uses_except(module, br, tv, Some(allowed_tl))).then_some((hn, hv, tn, tv))
}
