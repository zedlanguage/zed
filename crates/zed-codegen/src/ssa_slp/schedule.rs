//! Dependency-aware chained SLP pack DAG scheduling and exact lane-extraction
//! mask materialization for [`super::plan`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{NodeId, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::proof_opts::ModuleOptPlan;

use super::plan::{RawCand, visit_node_uses};
use super::{RegionSlpPlan, ScheduledPack, SlpCgOp, resolve_const_bits, same_pack_lanes};

struct StepMaps {
    val_to_act: FastHashMap<ValueId, usize>,
    scalar_latest: FastHashMap<ValueId, usize>,
}

fn collect_step_maps(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    rid: RegionId,
    node_order: &[NodeId],
    cands: &[RawCand],
    active: &[bool],
) -> StepMaps {
    let mut val_to_act: FastHashMap<ValueId, usize> = FastHashMap::default();
    let mut act_nodes: FastHashSet<NodeId> = FastHashSet::default();
    for (ci, c) in cands.iter().enumerate() {
        if active[ci] {
            for &v in &c.outputs {
                val_to_act.insert(v, ci);
            }
            act_nodes.extend(c.nodes.iter().copied());
        }
    }
    let mut scalar_latest: FastHashMap<ValueId, usize> = FastHashMap::default();
    let mut in_order: FastHashSet<NodeId> = FastHashSet::default();
    for (pos, &nid) in node_order.iter().enumerate() {
        in_order.insert(nid);
        if !act_nodes.contains(&nid) {
            visit_node_uses(zir, opt, nid, |iv| {
                scalar_latest
                    .entry(iv)
                    .and_modify(|p| *p = (*p).min(pos))
                    .or_insert(pos);
            });
        }
    }
    if let Some(reg) = zir.regions.get(rid) {
        for &rv in &reg.results {
            scalar_latest.entry(rv).or_insert(node_order.len());
        }
        for &nid in &reg.nodes {
            if !in_order.contains(&nid) && !act_nodes.contains(&nid) {
                visit_node_uses(zir, opt, nid, |iv| {
                    scalar_latest.entry(iv).or_insert(node_order.len());
                });
            }
        }
    }
    StepMaps {
        val_to_act,
        scalar_latest,
    }
}

fn kahn_pack_schedule(
    zir: &ZirModule,
    rid: RegionId,
    pos_map: &FastHashMap<NodeId, usize>,
    cands: &[RawCand],
    active: &[bool],
    val_to_act: &FastHashMap<ValueId, usize>,
) -> (Vec<usize>, Vec<usize>) {
    let n = cands.len();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut indeg = vec![0usize; n];
    let mut emit_pos = vec![0usize; n];
    for (ci, c) in cands.iter().enumerate() {
        if !active[ci] {
            continue;
        }
        for lanes in &c.inputs {
            for &iv in lanes {
                if let Some(&prod) = val_to_act.get(&iv) {
                    adj[prod].push(ci);
                    indeg[ci] += 1;
                } else if resolve_const_bits(zir, iv, c.carrier).is_none()
                    && let Some(vd) = zir.values.get(iv)
                    && vd.region == rid
                    && let ValueOrigin::NodeOutput { node: src_n, .. } = vd.origin
                    && let Some(&p) = pos_map.get(&src_n)
                {
                    emit_pos[ci] = emit_pos[ci].max(p + 1);
                }
            }
        }
    }
    let mut topo: Vec<usize> = (0..n).filter(|&ci| active[ci] && indeg[ci] == 0).collect();
    let mut head = 0usize;
    while head < topo.len() {
        let u = topo[head];
        head += 1;
        for &v in &adj[u] {
            emit_pos[v] = emit_pos[v].max(emit_pos[u]);
            indeg[v] -= 1;
            if indeg[v] == 0 {
                topo.push(v);
            }
        }
    }
    (emit_pos, topo)
}

/// Fixpoint-prunes cyclic or window-violating active packs, returning `(emit_pos, topo_order)`.
pub(super) fn resolve_schedule(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    rid: RegionId,
    node_order: &[NodeId],
    pos_map: &FastHashMap<NodeId, usize>,
    cands: &[RawCand],
    active: &mut [bool],
) -> (Vec<usize>, Vec<usize>) {
    loop {
        let maps = collect_step_maps(zir, opt, rid, node_order, cands, active);
        let (emit_pos, topo) =
            kahn_pack_schedule(zir, rid, pos_map, cands, active, &maps.val_to_act);
        let in_topo: FastHashSet<usize> = topo.iter().copied().collect();
        let mut changed = false;
        for (ci, c) in cands.iter().enumerate() {
            if !active[ci] {
                continue;
            }
            let latest = c
                .outputs
                .iter()
                .filter_map(|v| maps.scalar_latest.get(v).copied())
                .min()
                .unwrap_or(node_order.len());
            if !in_topo.contains(&ci) || emit_pos[ci] > latest || emit_pos[ci] > node_order.len() {
                active[ci] = false;
                changed = true;
            }
        }
        if !changed {
            return (emit_pos, topo);
        }
    }
}

fn collect_needs_extract(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    rid: RegionId,
    cands: &[RawCand],
    active: &[bool],
    val_to_act: &FastHashMap<ValueId, (usize, usize)>,
    act_nodes: &FastHashSet<NodeId>,
) -> FastHashSet<ValueId> {
    let mut needs_extract: FastHashSet<ValueId> = FastHashSet::default();
    if let Some(reg) = zir.regions.get(rid) {
        needs_extract.extend(reg.results.iter().copied());
        for &nid in &reg.nodes {
            if !act_nodes.contains(&nid) {
                visit_node_uses(zir, opt, nid, |iv| {
                    needs_extract.insert(iv);
                });
            }
        }
    }
    for (ci, c) in cands.iter().enumerate() {
        if !active[ci] {
            continue;
        }
        for (slot, lanes) in c.inputs.iter().enumerate() {
            let is_vec_slot = match c.op {
                SlpCgOp::VecLoad => false,
                SlpCgOp::VecStore => slot == 2,
                _ => true,
            };
            if !is_vec_slot || same_pack_lanes(lanes, val_to_act).is_none() {
                needs_extract.extend(lanes.iter().copied());
            }
        }
    }
    needs_extract
}

/// Materializes the final [`RegionSlpPlan`] in pack-DAG topological order with exact `extract_mask`.
#[expect(clippy::too_many_arguments, reason = "internal schedule materializer")]
pub(super) fn materialize_plan(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    rid: RegionId,
    node_order: &[NodeId],
    cands: &[RawCand],
    active: &[bool],
    emit_pos: &[usize],
    topo_order: &[usize],
) -> RegionSlpPlan {
    let mut plan = RegionSlpPlan {
        by_pos: vec![Vec::new(); node_order.len() + 1],
        ..RegionSlpPlan::default()
    };
    let mut val_to_act: FastHashMap<ValueId, (usize, usize)> = FastHashMap::default();
    let mut act_nodes: FastHashSet<NodeId> = FastHashSet::default();
    for (ci, c) in cands.iter().enumerate() {
        if active[ci] {
            if c.op != SlpCgOp::VecStore {
                for (li, &v) in c.outputs.iter().enumerate() {
                    val_to_act.insert(v, (ci, li));
                }
            }
            act_nodes.extend(c.nodes.iter().copied());
        }
    }
    let needs_extract =
        collect_needs_extract(zir, opt, rid, cands, active, &val_to_act, &act_nodes);
    for &ci in topo_order {
        let c = &cands[ci];
        let pid = plan.packs.len();
        let mut extract_mask = 0u8;
        if c.op != SlpCgOp::VecStore {
            for (li, &vid) in c.outputs.iter().enumerate() {
                plan.val_to_pack.insert(vid, (pid, li));
                if needs_extract.contains(&vid) {
                    extract_mask |= 1u8 << li;
                }
            }
        }
        let mem_nodes = if c.op == SlpCgOp::VecStore && c.nodes.len() == 2 {
            Some([c.nodes[0], c.nodes[1]])
        } else {
            None
        };
        plan.packed_nodes.extend(c.nodes.iter().copied());
        plan.by_pos[emit_pos[ci]].push(pid);
        plan.packs.push(ScheduledPack {
            op: c.op,
            carrier: c.carrier,
            inputs: c.inputs.clone(),
            outputs: c.outputs.clone(),
            extract_mask,
            elide_bounds: c.elide_bounds,
            mem_nodes,
        });
    }
    plan
}

/// Collects every region reachable from any `@cryptosafe` function in `zir`.
pub(crate) fn collect_cryptosafe_regions(zir: &ZirModule) -> FastHashSet<RegionId> {
    let mut out = FastHashSet::default();
    let mut stack = Vec::new();
    for &fid in &zir.cryptosafe_funcs {
        if let Some(fdef) = zir.funcs.get(fid) {
            stack.push(fdef.body);
        }
    }
    while let Some(rid) = stack.pop() {
        if out.insert(rid)
            && let Some(reg) = zir.regions.get(rid)
        {
            for &nid in &reg.nodes {
                if let Some(node) = zir.nodes.get(nid) {
                    if let zed_zir::NodeKind::Lambda { body, .. } = node.kind {
                        stack.push(body);
                    } else {
                        crate::ssa_lower_frame::push_child_regions(zir, node.kind, &mut stack);
                    }
                }
            }
        }
    }
    out
}

/// Checks if a region's `VecLoad`/`VecStore` packs do not interfere with other packed nodes.
pub(super) fn dedup_mem_vs_arith(arith: Vec<RawCand>, mem: Vec<RawCand>) -> Vec<RawCand> {
    let mut used: FastHashSet<NodeId> = FastHashSet::default();
    let mut out = Vec::with_capacity(arith.len() + mem.len());
    for c in mem {
        if c.nodes.iter().all(|n| !used.contains(n)) {
            used.extend(c.nodes.iter().copied());
            out.push(c);
        }
    }
    for c in arith {
        if c.nodes.iter().all(|n| !used.contains(n)) {
            used.extend(c.nodes.iter().copied());
            out.push(c);
        }
    }
    out
}

#[cfg(test)]
#[path = "schedule_tests.rs"]
mod tests;
