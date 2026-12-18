//! Strictly iterative `O(V + E)` independent replay engine for [`super::hoist_check`].

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    AliasClass, IdSpan, NodeId, NodeKind, Purity, RegionId, RegionKind, ValueId, ZirModule, ZirType,
};

use super::hoist_check::{
    HoistCert, HoistCheckError, HoistStepCert, HoistStepKind, is_node_fallible, type_admits_atom,
};

struct VerifyRegionTree {
    parent_region: Vec<Option<RegionId>>,
    owner_node: Vec<Option<NodeId>>,
    loop_depth: Vec<u16>,
    in_cond: Vec<bool>,
    in_crypto: Vec<bool>,
}

struct WalkFrame {
    rid: RegionId,
    parent: Option<RegionId>,
    owner: Option<NodeId>,
    depth: u16,
    crypto: bool,
}

/// Replays every step in `cert.steps` onto a clone of `before`, independently
/// verifying all safety and invariance preconditions before splicing.
pub(super) fn replay_and_verify_steps(
    before: &ZirModule,
    cert: &HoistCert,
) -> Result<ZirModule, HoistCheckError> {
    let mut out = before.clone();
    let tree = build_verify_region_tree(&out);
    let inv_param_map = build_theta_invariant_param_map(&out);
    let non_zero_loops: FastHashSet<NodeId> =
        cert.known_non_zero_trip_loops.iter().copied().collect();
    let discharged: FastHashSet<NodeId> = cert.discharged_fallible_nodes.iter().copied().collect();

    let mut seen_nodes: FastHashSet<NodeId> = FastHashSet::default();
    let mut removed_from_orig = vec![false; out.nodes.len()];
    let mut hoist_before: FastHashMap<NodeId, Vec<NodeId>> = FastHashMap::default();

    for &step in &cert.steps {
        if !seen_nodes.insert(step.node) {
            return Err(HoistCheckError::DuplicateStepNode(step.node));
        }
        verify_and_apply_step(
            &mut out,
            step,
            &tree,
            &inv_param_map,
            &non_zero_loops,
            &discharged,
            &mut removed_from_orig,
            &mut hoist_before,
        )?;
    }

    if !hoist_before.is_empty() {
        rebuild_region_node_lists(&mut out, &removed_from_orig, &hoist_before);
    }
    Ok(out)
}

#[expect(
    clippy::too_many_arguments,
    reason = "independently checks safety, trap-safety, dominance, and invariance before splicing one step"
)]
fn verify_and_apply_step(
    out: &mut ZirModule,
    step: HoistStepCert,
    tree: &VerifyRegionTree,
    inv_param_map: &FastHashMap<ValueId, ValueId>,
    non_zero_loops: &FastHashSet<NodeId>,
    discharged: &FastHashSet<NodeId>,
    removed_from_orig: &mut [bool],
    hoist_before: &mut FastHashMap<NodeId, Vec<NodeId>>,
) -> Result<(), HoistCheckError> {
    let nid = step.node;
    let (node_region, node_kind, target_depth) = validate_step_header(out, step, tree)?;
    check_step_safety(out, nid, node_kind, node_region, tree)?;
    let (target_region, anchor_theta, crossed_thetas, crossed_regions) =
        find_hoist_target(out, node_region, target_depth, tree)
            .ok_or(HoistCheckError::CrossesConditional(nid))?;
    if target_region != step.to_region {
        return Err(HoistCheckError::TargetRegionMismatch {
            node: nid,
            expected: step.to_region,
            actual: target_region,
        });
    }
    check_step_trap_safety(
        out,
        nid,
        node_kind,
        &crossed_thetas,
        non_zero_loops,
        discharged,
    )?;

    let orig_inputs: Vec<ValueId> = out.node_inputs(nid).unwrap_or(&[]).to_vec();
    let (remapped, remap_count) = remap_inputs_for_target(
        out,
        &orig_inputs,
        target_region,
        &crossed_regions,
        inv_param_map,
        tree,
    )
    .ok_or(HoistCheckError::LoopVariantDependency(nid))?;
    if remap_count != step.remapped_inputs {
        return Err(HoistCheckError::RemapCountMismatch {
            node: nid,
            expected: step.remapped_inputs,
            actual: remap_count,
        });
    }

    apply_splice(
        out,
        nid,
        target_region,
        anchor_theta,
        &remapped,
        removed_from_orig,
        hoist_before,
    );
    Ok(())
}

fn validate_step_header(
    out: &ZirModule,
    step: HoistStepCert,
    tree: &VerifyRegionTree,
) -> Result<(RegionId, NodeKind, u16), HoistCheckError> {
    let nid = step.node;
    let Some(node) = out.nodes.get(nid).copied() else {
        return Err(HoistCheckError::NodeOutOfBounds(nid));
    };
    if node.region != step.from_region {
        return Err(HoistCheckError::RegionMismatch {
            node: nid,
            expected: step.from_region,
            actual: node.region,
        });
    }
    let from_depth = tree.loop_depth[node.region.index()];
    let target_depth = match step.kind {
        HoistStepKind::InitOnce => 0u16,
        HoistStepKind::LoopInvariant { target_depth, .. } => target_depth,
    };
    if from_depth == 0
        || from_depth != step.from_depth
        || target_depth != step.to_depth
        || target_depth >= from_depth
    {
        return Err(HoistCheckError::DepthNotShallower {
            node: nid,
            from_depth,
            to_depth: step.to_depth,
        });
    }
    Ok((node.region, node.kind, target_depth))
}

fn check_step_safety(
    out: &ZirModule,
    nid: NodeId,
    kind: NodeKind,
    from_region: RegionId,
    tree: &VerifyRegionTree,
) -> Result<(), HoistCheckError> {
    if tree.in_crypto[from_region.index()] {
        return Err(HoistCheckError::CryptosafeNode(nid));
    }
    let out_impure = out.node_outputs(nid).unwrap_or(&[]).iter().any(|&v| {
        out.edge_fact(v)
            .is_some_and(|f| f.purity != Purity::Pure || matches!(f.ty, ZirType::State(_)))
    });
    if matches!(kind, NodeKind::PortCall { .. }) || out_impure {
        return Err(HoistCheckError::ImpureNode(nid));
    }
    if tree.in_cond[from_region.index()] {
        return Err(HoistCheckError::CrossesConditional(nid));
    }
    if !matches!(kind, NodeKind::Const(_) | NodeKind::Prim(_)) {
        return Err(HoistCheckError::UnsupportedNodeKind(nid));
    }
    Ok(())
}

fn check_step_trap_safety(
    out: &ZirModule,
    nid: NodeId,
    kind: NodeKind,
    crossed_thetas: &[NodeId],
    non_zero_loops: &FastHashSet<NodeId>,
    discharged: &FastHashSet<NodeId>,
) -> Result<(), HoistCheckError> {
    let out_admits_atom = out
        .node_outputs(nid)
        .unwrap_or(&[])
        .iter()
        .any(|&v| out.edge_fact(v).is_some_and(|f| type_admits_atom(&f.ty)));
    let fallible =
        (is_node_fallible(out, nid, kind) || out_admits_atom) && !discharged.contains(&nid);
    if fallible && crossed_thetas.iter().any(|t| !non_zero_loops.contains(t)) {
        return Err(HoistCheckError::FallibleInZeroTripLoop(nid));
    }
    Ok(())
}

fn apply_splice(
    out: &mut ZirModule,
    nid: NodeId,
    target_region: RegionId,
    anchor_theta: NodeId,
    remapped_inputs: &[ValueId],
    removed_from_orig: &mut [bool],
    hoist_before: &mut FastHashMap<NodeId, Vec<NodeId>>,
) {
    let start = out.value_pool.len() as u32;
    let len = remapped_inputs.len() as u32;
    out.value_pool.extend_from_slice(remapped_inputs);

    let out_vids: Vec<ValueId> = out.node_outputs(nid).unwrap_or(&[]).to_vec();
    if let Some(node) = out.nodes.get_mut(nid) {
        node.region = target_region;
        node.inputs = IdSpan::new(start, len);
    }
    for vid in out_vids {
        if let Some(vdef) = out.values.get_mut(vid) {
            vdef.region = target_region;
        }
        if let Some(fact) = out.edge_facts.get_mut(vid.index())
            && fact.alias == AliasClass::Unique
        {
            fact.alias = AliasClass::Shared;
        }
    }
    removed_from_orig[nid.index()] = true;
    hoist_before.entry(anchor_theta).or_default().push(nid);
}

fn rebuild_region_node_lists(
    out: &mut ZirModule,
    removed_from_orig: &[bool],
    hoist_before: &FastHashMap<NodeId, Vec<NodeId>>,
) {
    for (_, reg) in out.regions.iter_enumerated_mut() {
        let mut next = Vec::with_capacity(reg.nodes.len());
        for &nid in &reg.nodes {
            if let Some(lifted) = hoist_before.get(&nid) {
                next.extend_from_slice(lifted);
            }
            if !removed_from_orig[nid.index()] {
                next.push(nid);
            }
        }
        reg.nodes = next;
    }
}

fn build_verify_region_tree(module: &ZirModule) -> VerifyRegionTree {
    let r_len = module.regions.len();
    let mut parent_region = vec![None; r_len];
    let mut owner_node = vec![None; r_len];
    let mut loop_depth = vec![0u16; r_len];
    let mut in_cond = vec![false; r_len];
    let mut in_crypto = vec![false; r_len];

    let mut crypto_par_forks = FastHashSet::default();
    for plan in &module.par_fork_plans {
        if plan.cryptosafe {
            crypto_par_forks.insert(plan.node);
        }
    }
    let mut stack: Vec<WalkFrame> = Vec::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        stack.push(WalkFrame {
            rid: func.body,
            parent: None,
            owner: None,
            depth: 0,
            crypto: module.is_cryptosafe_func(fid),
        });
    }
    while let Some(fr) = stack.pop() {
        let Some(reg) = module.regions.get(fr.rid) else {
            continue;
        };
        let my_depth = if reg.kind == RegionKind::ThetaBody {
            fr.depth.saturating_add(1)
        } else {
            fr.depth
        };
        let my_cond = matches!(
            reg.kind,
            RegionKind::GammaBranch
                | RegionKind::ElseHandler
                | RegionKind::ParBoolBranch
                | RegionKind::ParForkBranch
        );
        parent_region[fr.rid.index()] = fr.parent;
        owner_node[fr.rid.index()] = fr.owner;
        loop_depth[fr.rid.index()] = my_depth;
        in_cond[fr.rid.index()] = my_cond;
        in_crypto[fr.rid.index()] = fr.crypto;
        for &nid in &reg.nodes {
            if let Some(node) = module.nodes.get(nid) {
                let child_crypto = fr.crypto || crypto_par_forks.contains(&nid);
                push_children(
                    module,
                    fr.rid,
                    nid,
                    node.kind,
                    my_depth,
                    child_crypto,
                    &mut stack,
                );
            }
        }
    }
    VerifyRegionTree {
        parent_region,
        owner_node,
        loop_depth,
        in_cond,
        in_crypto,
    }
}

fn push_children(
    module: &ZirModule,
    parent: RegionId,
    nid: NodeId,
    kind: NodeKind,
    depth: u16,
    crypto: bool,
    stack: &mut Vec<WalkFrame>,
) {
    let mut push = |rid, c_crypto| {
        stack.push(WalkFrame {
            rid,
            parent: Some(parent),
            owner: Some(nid),
            depth,
            crypto: c_crypto,
        });
    };
    match kind {
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => push(body, crypto),
        NodeKind::Gamma { branches }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                push(br, crypto);
            }
        }
        NodeKind::ParBool {
            full_scan,
            branches,
            ..
        } => {
            let c_crypto = crypto || full_scan;
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                push(br, c_crypto);
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            push(body, crypto);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                push(arm.handler, crypto);
            }
            if let Some(def_r) = default_arm {
                push(def_r, crypto);
            }
        }
        _ => {}
    }
}

fn build_theta_invariant_param_map(module: &ZirModule) -> FastHashMap<ValueId, ValueId> {
    let mut map = FastHashMap::default();
    for (nid, node) in module.nodes.iter_enumerated() {
        let NodeKind::Theta { body } = node.kind else {
            continue;
        };
        let Some(breg) = module.regions.get(body) else {
            continue;
        };
        let inputs = module.node_inputs(nid).unwrap_or(&[]);
        for (slot, &pvid) in breg.params.iter().enumerate() {
            if breg.results.get(slot + 1).copied() == Some(pvid)
                && let Some(&outer_val) = inputs.get(slot)
            {
                map.insert(pvid, outer_val);
            }
        }
    }
    map
}

type HoistTarget = (RegionId, NodeId, Vec<NodeId>, FastHashSet<RegionId>);

fn find_hoist_target(
    module: &ZirModule,
    from_region: RegionId,
    target_depth: u16,
    tree: &VerifyRegionTree,
) -> Option<HoistTarget> {
    let mut cur = from_region;
    let mut crossed_thetas = Vec::new();
    let mut crossed_regions = FastHashSet::default();
    let mut last_anchor = None;

    while tree.loop_depth[cur.index()] > target_depth {
        if module.regions.get(cur)?.kind != RegionKind::ThetaBody {
            return None;
        }
        crossed_regions.insert(cur);
        let owner = tree.owner_node[cur.index()]?;
        let parent = tree.parent_region[cur.index()]?;
        crossed_thetas.push(owner);
        last_anchor = Some(owner);
        cur = parent;
    }
    Some((cur, last_anchor?, crossed_thetas, crossed_regions))
}

fn remap_inputs_for_target(
    out: &ZirModule,
    orig_inputs: &[ValueId],
    target_region: RegionId,
    crossed_regions: &FastHashSet<RegionId>,
    inv_param_map: &FastHashMap<ValueId, ValueId>,
    tree: &VerifyRegionTree,
) -> Option<(Vec<ValueId>, usize)> {
    let mut remapped = Vec::with_capacity(orig_inputs.len());
    let mut remap_count = 0usize;
    for &inp in orig_inputs {
        let mut cur = inp;
        while let Some(def) = out.values.get(cur) {
            if !crossed_regions.contains(&def.region) {
                break;
            }
            let &outer = inv_param_map.get(&cur)?;
            cur = outer;
        }
        let def_region = out.values.get(cur)?.region;
        if !region_dominates(def_region, target_region, tree) {
            return None;
        }
        if cur != inp {
            remap_count += 1;
        }
        remapped.push(cur);
    }
    Some((remapped, remap_count))
}

fn region_dominates(ancestor: RegionId, descendant: RegionId, tree: &VerifyRegionTree) -> bool {
    let mut cur = Some(descendant);
    while let Some(r) = cur {
        if r == ancestor {
            return true;
        }
        cur = tree.parent_region[r.index()];
    }
    false
}
