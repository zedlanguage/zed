//! `O(V + E)` iterative orphaned-pure-definition cleanup for fusion replay.

use zed_ds::Id;
use zed_zir::{
    IdSpan, NodeId, NodeKind, PrimOp, Purity, Region, RegionId, ValueId, ValueOrigin, ZirModule,
};

use super::analyze::replay_err;
use super::analyze_loop::find_sole_theta_in_region;
use super::error::FuseCheckError;
use super::guards::type_admits_atom;
use super::index::{EditBatch, VerifyIndex, collect_child_regions, gamma_brs, node_ins, node_outs};
pub(crate) use super::unique_alias::{
    downgrade_shared_container_aliases, find_multi_use_unique_values,
};

/// Cascade-deletes pure, non-failing definitions transitively orphaned by nodes
/// marked dead in `batch`, strictly in `O(V + E)` time.
pub(crate) fn prune_orphaned_pure_defs(module: &ZirModule, batch: &mut EditBatch) {
    let by_region = index_insertions_by_region(module, &batch.insert_before);
    let (mut live_uses, mut live_regions) = compute_live_use_counts(module, batch, &by_region);
    let mut worklist = seed_dead_node_inputs(module, batch);

    while let Some(v) = worklist.pop() {
        let Some(ValueOrigin::NodeOutput { node: def_nid, .. }) =
            module.values.get(v).map(|vd| vd.origin)
        else {
            continue;
        };
        let is_live_region = module
            .nodes
            .get(def_nid)
            .and_then(|n| live_regions.get(n.region.index()).copied())
            .unwrap_or(false);
        if !is_live_region || batch.is_dead(def_nid) || !is_orphan_prunable(module, def_nid) {
            continue;
        }
        let any_live_out = node_outs(module, def_nid).iter().any(|&o| {
            let ro = batch.resolve(o);
            live_uses.get(o.index()).copied().unwrap_or(0) > 0
                || live_uses.get(ro.index()).copied().unwrap_or(0) > 0
        });
        if any_live_out {
            continue;
        }
        batch.mark_dead(def_nid);
        decrement_node_uses(
            module,
            batch,
            def_nid,
            &by_region,
            &mut live_regions,
            &mut live_uses,
            &mut worklist,
        );
    }
}

fn index_insertions_by_region(
    module: &ZirModule,
    insertions: &[(RegionId, NodeId, NodeId)],
) -> Vec<Vec<NodeId>> {
    let mut by_region = vec![Vec::new(); module.regions.len()];
    for &(rid, _anchor, helper) in insertions {
        if let Some(slot) = by_region.get_mut(rid.index()) {
            slot.push(helper);
        }
    }
    by_region
}

fn compute_live_use_counts(
    module: &ZirModule,
    batch: &EditBatch,
    by_region: &[Vec<NodeId>],
) -> (Vec<u32>, Vec<bool>) {
    let mut live_uses = vec![0u32; module.values.len()];
    let mut visited = vec![false; module.regions.len()];
    let mut queue = Vec::with_capacity(module.regions.len());
    for (_, func) in module.funcs.iter_enumerated() {
        enqueue_region(func.body, &mut visited, &mut queue);
    }
    let mut head = 0usize;
    let mut child_buf = Vec::new();
    while head < queue.len() {
        let rid = queue[head];
        head += 1;
        if let Some(reg) = module.regions.get(rid) {
            for &rv in &reg.results {
                bump_use(&mut live_uses, batch.resolve(rv));
            }
            let extras = by_region.get(rid.index()).map_or(&[][..], Vec::as_slice);
            for &nid in reg.nodes.iter().chain(extras.iter()) {
                if !batch.is_dead(nid) {
                    for &iv in node_ins(module, nid) {
                        bump_use(&mut live_uses, batch.resolve(iv));
                    }
                    child_buf.clear();
                    collect_child_regions(module, nid, &mut child_buf);
                    for &cr in &child_buf {
                        enqueue_region(cr, &mut visited, &mut queue);
                    }
                }
            }
        }
    }
    for kp in &module.keypaths {
        bump_use(&mut live_uses, batch.resolve(kp.value));
        if let Some(src) = kp.source {
            bump_use(&mut live_uses, batch.resolve(src));
        }
        for step in kp.keypath.as_slice() {
            if let Some(dv) = step.dynamic_value() {
                bump_use(&mut live_uses, batch.resolve(dv));
            }
        }
    }
    (live_uses, visited)
}

fn seed_dead_node_inputs(module: &ZirModule, batch: &EditBatch) -> Vec<ValueId> {
    let mut worklist = Vec::new();
    let mut dead_regions = Vec::new();
    for (nid, _) in module.nodes.iter_enumerated() {
        if !batch.is_dead(nid) {
            continue;
        }
        for &iv in node_ins(module, nid) {
            worklist.push(batch.resolve(iv));
        }
        collect_child_regions(module, nid, &mut dead_regions);
    }
    while let Some(rid) = dead_regions.pop() {
        if let Some(reg) = module.regions.get(rid) {
            for &rv in &reg.results {
                worklist.push(batch.resolve(rv));
            }
            for &nid in &reg.nodes {
                for &iv in node_ins(module, nid) {
                    worklist.push(batch.resolve(iv));
                }
                collect_child_regions(module, nid, &mut dead_regions);
            }
        }
    }
    worklist
}

fn decrement_node_uses(
    module: &ZirModule,
    batch: &EditBatch,
    nid: NodeId,
    by_region: &[Vec<NodeId>],
    live_regions: &mut [bool],
    live_uses: &mut [u32],
    worklist: &mut Vec<ValueId>,
) {
    for &iv in node_ins(module, nid) {
        dec_use(live_uses, batch.resolve(iv), worklist);
    }
    let mut regions = Vec::new();
    collect_child_regions(module, nid, &mut regions);
    while let Some(rid) = regions.pop() {
        if let Some(slot) = live_regions.get_mut(rid.index())
            && *slot
            && let Some(reg) = module.regions.get(rid)
        {
            *slot = false;
            for &rv in &reg.results {
                dec_use(live_uses, batch.resolve(rv), worklist);
            }
            let extras = by_region.get(rid.index()).map_or(&[][..], Vec::as_slice);
            for &cnid in reg
                .nodes
                .iter()
                .chain(extras.iter())
                .filter(|&&n| !batch.is_dead(n))
            {
                for &iv in node_ins(module, cnid) {
                    dec_use(live_uses, batch.resolve(iv), worklist);
                }
                collect_child_regions(module, cnid, &mut regions);
            }
        }
    }
}

fn is_orphan_prunable(module: &ZirModule, nid: NodeId) -> bool {
    let Some(node) = module.nodes.get(nid) else {
        return false;
    };
    let pure_outs = node_outs(module, nid).iter().all(|&v| {
        module
            .edge_fact(v)
            .is_some_and(|f| f.purity == Purity::Pure)
    });
    pure_outs
        && match node.kind {
            NodeKind::Const(_) | NodeKind::LoadParam { .. } | NodeKind::Lambda { .. } => true,
            NodeKind::Prim(op) => matches!(
                op,
                PrimOp::ArrayLen
                    | PrimOp::RangeLen
                    | PrimOp::MapLen
                    | PrimOp::Lt
                    | PrimOp::Le
                    | PrimOp::Gt
                    | PrimOp::Ge
                    | PrimOp::Eq
                    | PrimOp::Ne
                    | PrimOp::Not
                    | PrimOp::And
                    | PrimOp::Or
                    | PrimOp::Add
                    | PrimOp::Sub
                    | PrimOp::Mul
                    | PrimOp::BitAnd
                    | PrimOp::BitOr
                    | PrimOp::BitXor
                    | PrimOp::ArrayMake
                    | PrimOp::MapMake
                    | PrimOp::SetMake
                    | PrimOp::SeqMake
                    | PrimOp::TupleMake
                    | PrimOp::RecordMake
                    | PrimOp::RangeMake { .. }
                    | PrimOp::SeqOrderedValues
                    | PrimOp::IsAnyAtom
            ),
            _ => false,
        }
}

fn bump_use(live_uses: &mut [u32], v: ValueId) {
    if let Some(c) = live_uses.get_mut(v.index()) {
        *c = c.saturating_add(1);
    }
}

fn dec_use(live_uses: &mut [u32], v: ValueId, worklist: &mut Vec<ValueId>) {
    if let Some(c) = live_uses.get_mut(v.index())
        && *c > 0
    {
        *c -= 1;
        if *c == 0 {
            worklist.push(v);
        }
    }
}

fn enqueue_region(rid: RegionId, visited: &mut [bool], queue: &mut Vec<RegionId>) {
    if let Some(slot) = visited.get_mut(rid.index())
        && !*slot
    {
        *slot = true;
        queue.push(rid);
    }
}

pub(crate) struct UnwrappedGuard {
    pub(crate) inner_gamma: NodeId,
    pub(crate) inner_branches: IdSpan,
    pub(crate) checked_vals: Vec<(ValueId, bool)>,
    pub(crate) unwrapped_regions: Vec<RegionId>,
}

pub(crate) fn unwrap_non_atom_guards(
    module: &ZirModule,
    idx: &VerifyIndex,
    gamma_nid: NodeId,
    branches: IdSpan,
) -> UnwrappedGuard {
    let mut cur_gamma = gamma_nid;
    let mut cur_branches = branches;
    let mut checked_vals = Vec::new();
    let mut unwrapped_regions = Vec::new();
    for _ in 0..4 {
        let Some((v, ret_v, false_br, next_gamma, next_branches)) =
            step_non_atom_guard(module, idx, cur_gamma, cur_branches)
        else {
            break;
        };
        checked_vals.push((v, ret_v));
        unwrapped_regions.push(false_br);
        cur_gamma = next_gamma;
        cur_branches = next_branches;
    }
    UnwrappedGuard {
        inner_gamma: cur_gamma,
        inner_branches: cur_branches,
        checked_vals,
        unwrapped_regions,
    }
}

fn step_non_atom_guard(
    module: &ZirModule,
    idx: &VerifyIndex,
    gamma_nid: NodeId,
    branches: IdSpan,
) -> Option<(ValueId, bool, RegionId, NodeId, IdSpan)> {
    let brs = gamma_brs(module, branches);
    let g_in = node_ins(module, gamma_nid);
    let g_outs = node_outs(module, gamma_nid);
    if brs.len() != 2 || g_in.len() != 1 || idx.use_count(g_in[0]) != 1 {
        return None;
    }
    let sel_nid = idx.producer(g_in[0])?;
    if !matches!(
        module.nodes.get(sel_nid).map(|n| n.kind),
        Some(NodeKind::Prim(PrimOp::IsAnyAtom))
    ) {
        return None;
    }
    let &[v] = node_ins(module, sel_nid) else {
        return None;
    };
    if !module
        .edge_fact(v)
        .is_some_and(|f| !type_admits_atom(&f.ty))
    {
        return None;
    }
    let (false_br, true_br) = (module.regions.get(brs[0])?, module.regions.get(brs[1])?);
    if !false_br.params.is_empty()
        || !true_br.params.is_empty()
        || true_br.results.len() != g_outs.len()
        || !true_br
            .nodes
            .iter()
            .all(|&n| matches!(module.nodes.get(n).map(|x| x.kind), Some(NodeKind::Return)))
    {
        return None;
    }
    let (next_gamma, next_brs) = find_sole_setup_gamma(module, false_br)?;
    if false_br.results.as_slice() != node_outs(module, next_gamma) {
        return None;
    }
    Some((
        v,
        true_br.results.as_slice() == [v],
        brs[0],
        next_gamma,
        next_brs,
    ))
}

fn find_sole_setup_gamma(module: &ZirModule, reg: &Region) -> Option<(NodeId, IdSpan)> {
    let mut found = None;
    for &nid in &reg.nodes {
        match module.nodes.get(nid)?.kind {
            NodeKind::Gamma { branches } => {
                if found.is_some() {
                    return None;
                }
                found = Some((nid, branches));
            }
            NodeKind::Return | NodeKind::Const(_) | NodeKind::LoadParam { .. } => {}
            NodeKind::Prim(
                PrimOp::IsAnyAtom
                | PrimOp::SeqOrderedValues
                | PrimOp::ArrayLen
                | PrimOp::RangeLen
                | PrimOp::Lt,
            ) => {}
            _ => return None,
        }
    }
    found
}

pub(crate) fn value_outside_regions(
    module: &ZirModule,
    v: ValueId,
    forbidden: &[RegionId],
) -> bool {
    if forbidden.is_empty() {
        return true;
    }
    let Some(vd) = module.values.get(v) else {
        return false;
    };
    let def_reg = match vd.origin {
        ValueOrigin::RegionParam { region, .. } => region,
        ValueOrigin::NodeOutput { node, .. } => match module.nodes.get(node) {
            Some(n) => n.region,
            None => return false,
        },
    };
    !forbidden.contains(&def_reg)
}

pub(crate) fn validate_guarded_branches<'a>(
    module: &'a ZirModule,
    brs: &[RegionId],
    g_in: &[ValueId],
    g_outs: &[ValueId],
    expected_len: ValueId,
    step_idx: usize,
) -> Result<(&'a zed_zir::Region, NodeId, RegionId, Option<ValueId>), FuseCheckError> {
    let (Some(empty_br), Some(loop_br)) = (module.regions.get(brs[0]), module.regions.get(brs[1]))
    else {
        return Err(FuseCheckError::ReplayMismatch {
            step: step_idx,
            reason: "missing empty or loop branch",
        });
    };
    let len_param = if g_in.len() == 2 {
        if g_in[1] != expected_len || empty_br.params.len() != 1 || loop_br.params.len() != 1 {
            return Err(replay_err(
                step_idx,
                "guarded loop length-param Gamma shape mismatch",
            ));
        }
        Some(loop_br.params[0])
    } else if !empty_br.params.is_empty() || !loop_br.params.is_empty() {
        return Err(replay_err(
            step_idx,
            "guarded loop empty/loop branch shape mismatch",
        ));
    } else {
        None
    };
    let empty_ret_only = empty_br
        .nodes
        .iter()
        .all(|&n| matches!(module.nodes.get(n).map(|x| x.kind), Some(NodeKind::Return)));
    if empty_br.results.len() != g_outs.len()
        || loop_br.results.len() != g_outs.len()
        || !empty_ret_only
    {
        return Err(replay_err(
            step_idx,
            "guarded loop empty/loop branch shape mismatch",
        ));
    }
    let Some((theta_nid, theta_body)) = find_sole_theta_in_region(module, loop_br) else {
        return Err(FuseCheckError::ReplayMismatch {
            step: step_idx,
            reason: "loop branch lacks sole Theta",
        });
    };
    let t_outs = node_outs(module, theta_nid);
    if t_outs.len() != g_outs.len() + 1 || loop_br.results.as_slice() != &t_outs[1..] {
        return Err(replay_err(
            step_idx,
            "loop branch results do not forward Theta accumulators",
        ));
    }
    Ok((empty_br, theta_nid, theta_body, len_param))
}
