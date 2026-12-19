//! Tree-level profitability scorer and pack emission for [`super::plan_strict_ieee_slp`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{NodeId, NodeKind, RegionId, ValueId, ValueOrigin, ZirModule};

use super::analyze::{CandPack, PlanAcc};
use super::{MAX_SLP_TREE_DEPTH, SlpConfig, SlpCostBreakdown, SlpOp, SlpTreePack};

fn uf_find(parent: &mut [usize], mut x: usize) -> usize {
    while parent[x] != x {
        parent[x] = parent[parent[x]];
        x = parent[x];
    }
    x
}

fn uf_union(parent: &mut [usize], a: usize, b: usize) {
    let (ra, rb) = (uf_find(parent, a), uf_find(parent, b));
    if ra != rb {
        parent[rb] = ra;
    }
}

fn is_const_val(module: &ZirModule, vid: ValueId) -> bool {
    let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(vid).map(|vd| vd.origin)
    else {
        return false;
    };
    matches!(
        module.nodes.get(node).map(|n| n.kind),
        Some(NodeKind::Const(_))
    )
}

fn all_const_lanes(module: &ZirModule, lanes: &[ValueId]) -> bool {
    !lanes.is_empty() && lanes.iter().all(|&vid| is_const_val(module, vid))
}

pub(super) fn score_and_emit(
    module: &ZirModule,
    rid: RegionId,
    cfg: &SlpConfig,
    cands: &[CandPack],
    acc: &mut PlanAcc,
) {
    if cands.is_empty() {
        return;
    }
    let mut val_to_pack: FastHashMap<ValueId, (usize, usize)> = FastHashMap::default();
    let mut packed_set: FastHashSet<NodeId> = FastHashSet::default();
    for (pi, cp) in cands.iter().enumerate() {
        for (li, &vid) in cp.outputs.iter().enumerate() {
            val_to_pack.insert(vid, (pi, li));
        }
        packed_set.extend(cp.nodes.iter().copied());
    }
    let mut scalar_uses = FastHashSet::default();
    if let Some(reg) = module.regions.get(rid) {
        scalar_uses.extend(reg.results.iter().copied());
        let mut work = Vec::new();
        for &nid in &reg.nodes {
            if !packed_set.contains(&nid) {
                scalar_uses.extend(module.node_inputs(nid).unwrap_or(&[]).iter().copied());
                super::mem::visit_nested_uses(module, nid, &mut work, |iv| {
                    scalar_uses.insert(iv);
                });
            }
        }
    }
    let mut parent: Vec<usize> = (0..cands.len()).collect();
    let max_span = cfg.max_tree_depth.min(MAX_SLP_TREE_DEPTH) as u32;
    let costs: Vec<SlpCostBreakdown> = cands
        .iter()
        .enumerate()
        .map(|(pi, cp)| {
            score_one_pack(
                module,
                pi,
                cp,
                cands,
                max_span,
                &val_to_pack,
                &scalar_uses,
                &mut parent,
            )
        })
        .collect();
    emit_profitable_trees(rid, cfg, cands, &costs, &mut parent, acc);
}

#[expect(clippy::too_many_arguments, reason = "internal pack cost scorer")]
fn score_one_pack(
    module: &ZirModule,
    pi: usize,
    cp: &CandPack,
    cands: &[CandPack],
    max_span: u32,
    val_to_pack: &FastHashMap<ValueId, (usize, usize)>,
    scalar_uses: &FastHashSet<ValueId>,
    parent: &mut [usize],
) -> SlpCostBreakdown {
    let mut insert_cost = 0u32;
    let mut prev_lanes: Option<Vec<ValueId>> = None;
    let slot_range = match cp.op {
        SlpOp::VecLoad => 0..0,
        SlpOp::VecStore => 2..3,
        _ => 0..cp.op.arity(),
    };
    for slot in slot_range {
        let lanes: Vec<ValueId> = cp
            .nodes
            .iter()
            .filter_map(|&nid| {
                module
                    .node_inputs(nid)
                    .and_then(|ins| ins.get(slot).copied())
            })
            .collect();
        if prev_lanes.as_deref() == Some(lanes.as_slice()) {
            continue;
        }
        match super::mem::match_producer_pack(&lanes, val_to_pack) {
            super::mem::PackInputMatch::Identity(prod_p)
                if cp.topo_depth.saturating_sub(cands[prod_p].topo_depth) <= max_span =>
            {
                uf_union(parent, pi, prod_p);
            }
            super::mem::PackInputMatch::Shuffle(prod_p)
                if cp.topo_depth.saturating_sub(cands[prod_p].topo_depth) <= max_span =>
            {
                uf_union(parent, pi, prod_p);
                insert_cost += 1;
            }
            _ if lanes.windows(2).all(|w| w[0] == w[1]) || all_const_lanes(module, &lanes) => {
                insert_cost += 1;
            }
            _ if super::mem::lanes_share_aggregate(module, &lanes) => {
                insert_cost += (cp.lanes as u32).saturating_sub(1).max(1);
            }
            _ => {
                insert_cost += cp.lanes as u32;
            }
        }
        prev_lanes = Some(lanes);
    }
    let extract_cost = if cp.op == SlpOp::VecStore {
        0
    } else {
        cp.outputs
            .iter()
            .filter(|v| scalar_uses.contains(v))
            .count() as u32
    };
    let sc = (cp.lanes as u32).saturating_mul(cp.op.scalar_unit_cost());
    SlpCostBreakdown::new(sc, cp.op.scalar_unit_cost(), insert_cost, extract_cost)
}

fn emit_profitable_trees(
    rid: RegionId,
    cfg: &SlpConfig,
    cands: &[CandPack],
    costs: &[SlpCostBreakdown],
    parent: &mut [usize],
    acc: &mut PlanAcc,
) {
    let mut sums: FastHashMap<usize, (u32, u32, u32, u32)> = FastHashMap::default();
    for (pi, c) in costs.iter().enumerate() {
        let e = sums.entry(uf_find(parent, pi)).or_insert((0, 0, 0, 0));
        e.0 += c.scalar_cost;
        e.1 += c.vector_cost;
        e.2 += c.insert_cost;
        e.3 += c.extract_cost;
    }
    let mut groups: FastHashMap<usize, u32> = FastHashMap::default();
    let mut next_g = 0u32;
    for (pi, cp) in cands.iter().enumerate() {
        let root = uf_find(parent, pi);
        let &(sc, vc, ic, ec) = sums.get(&root).unwrap_or(&(0, 0, 0, 0));
        if SlpCostBreakdown::new(sc, vc, ic, ec).net_savings >= cfg.min_profit_margin {
            let grp = *groups.entry(root).or_insert_with(|| {
                let g = next_g;
                next_g += 1;
                g
            });
            acc.packs.push(SlpTreePack {
                pack_id: acc.packs.len() as u32,
                region: rid,
                topo_depth: cp.topo_depth,
                op: cp.op,
                elem: cp.elem,
                lanes: cp.lanes as u8,
                nodes: cp.nodes.clone(),
                outputs: cp.outputs.clone(),
                tree_group: grp,
                cost: costs[pi],
            });
            acc.packed_nodes += cp.lanes;
        } else {
            acc.rejected_unprofitable += 1;
            acc.skipped_nodes += cp.lanes;
        }
    }
}

/// Filters `cands` through Kahn's algorithm on the inter-pack dependency DAG (`O(V + E)`).
pub(super) fn filter_acyclic_packs(
    module: &ZirModule,
    rid: RegionId,
    cands: Vec<CandPack>,
) -> Vec<CandPack> {
    let k = cands.len();
    if k <= 1 {
        return cands;
    }
    let mut node_to_pack: FastHashMap<NodeId, usize> = FastHashMap::default();
    for (pi, cp) in cands.iter().enumerate() {
        for &nid in &cp.nodes {
            node_to_pack.insert(nid, pi);
        }
    }
    let mut indeg = vec![0u32; k];
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); k];
    for (dst, cp) in cands.iter().enumerate() {
        for &nid in &cp.nodes {
            for &iv in module.node_inputs(nid).unwrap_or(&[]) {
                if let Some(vd) = module.values.get(iv)
                    && vd.region == rid
                    && let ValueOrigin::NodeOutput { node: src_n, .. } = vd.origin
                    && let Some(&src) = node_to_pack.get(&src_n)
                    && src != dst
                {
                    adj[src].push(dst);
                    indeg[dst] += 1;
                }
            }
        }
    }
    let mut q: Vec<usize> = (0..k).filter(|&i| indeg[i] == 0).collect();
    let mut head = 0usize;
    let mut ok = vec![false; k];
    while head < q.len() {
        let u = q[head];
        head += 1;
        ok[u] = true;
        for &v in &adj[u] {
            indeg[v] -= 1;
            if indeg[v] == 0 {
                q.push(v);
            }
        }
    }
    cands
        .into_iter()
        .enumerate()
        .filter_map(|(i, cp)| ok[i].then_some(cp))
        .collect()
}
