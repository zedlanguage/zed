//! Internal `O(V + E)` region analysis, safety guards, and tree-level
//! profitability scorer for [`super::plan_strict_ieee_slp`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ApplyTarget, IntrinsicId, NodeId, NodeKind, PrimOp, Purity, RegionId, RegionKind, ValueId,
    ValueOrigin, ZirModule, ZirType,
};

use crate::vectorize::SimdElemKind;

type BucketMap = FastHashMap<(u32, SlpOp, SimdElemKind), Vec<(NodeId, ValueId)>>;

use super::{
    MAX_SLP_LANES, MAX_SLP_TREE_DEPTH, SlpConfig, SlpCostBreakdown, SlpOp, SlpTreePack,
    i64_proved_no_overflow,
};

#[derive(Default)]
pub(super) struct PlanAcc {
    pub(super) packs: Vec<SlpTreePack>,
    pub(super) packed_nodes: usize,
    pub(super) skipped_nodes: usize,
    pub(super) rejected_unprofitable: usize,
    pub(super) rejected_overflow: usize,
    pub(super) rejected_cryptosafe: usize,
}

struct CandPack {
    topo_depth: u32,
    op: SlpOp,
    elem: SimdElemKind,
    lanes: usize,
    nodes: Vec<NodeId>,
    outputs: Vec<ValueId>,
}

fn propagate_secret(
    module: &ZirModule,
    rid: RegionId,
    seeds: &FastHashSet<ValueId>,
) -> FastHashSet<ValueId> {
    let mut tainted = seeds.clone();
    if tainted.is_empty() {
        return tainted;
    }
    let Some(reg) = module.regions.get(rid) else {
        return tainted;
    };
    let mut work = Vec::new();
    for &nid in &reg.nodes {
        let mut secret_in = module
            .node_inputs(nid)
            .is_some_and(|ins| ins.iter().any(|iv| tainted.contains(iv)));
        if !secret_in {
            visit_nested_uses(module, nid, &mut work, |iv| {
                if tainted.contains(&iv) {
                    secret_in = true;
                }
            });
        }
        if secret_in && let Some(outs) = module.node_outputs(nid) {
            tainted.extend(outs.iter().copied());
        }
    }
    tainted
}

fn classify_node(module: &ZirModule, nid: NodeId, ty: &ZirType) -> Option<(SlpOp, SimdElemKind)> {
    let node = module.nodes.get(nid)?;
    let elem = match ty {
        ZirType::F64 => SimdElemKind::F64,
        ZirType::F32 => SimdElemKind::F32,
        ZirType::Int => SimdElemKind::I64,
        _ => return None,
    };
    let op = match node.kind {
        NodeKind::Prim(PrimOp::Add) => SlpOp::Add,
        NodeKind::Prim(PrimOp::Sub) => SlpOp::Sub,
        NodeKind::Prim(PrimOp::Mul) => SlpOp::Mul,
        NodeKind::Prim(PrimOp::Div) if elem.is_float() => SlpOp::Div,
        NodeKind::Prim(PrimOp::Neg) => SlpOp::Neg,
        NodeKind::Prim(PrimOp::Abs) => SlpOp::Abs,
        NodeKind::Prim(PrimOp::BitAnd) if elem == SimdElemKind::I64 => SlpOp::BitAnd,
        NodeKind::Prim(PrimOp::BitOr) if elem == SimdElemKind::I64 => SlpOp::BitOr,
        NodeKind::Prim(PrimOp::BitXor) if elem == SimdElemKind::I64 => SlpOp::BitXor,
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } if elem.is_float() && module.intrinsic_of(fid) == Some(IntrinsicId::MathSqrt) => {
            SlpOp::Sqrt
        }
        _ => return None,
    };
    Some((op, elem))
}

fn compute_topo_depths(module: &ZirModule, rid: RegionId, nodes: &[NodeId]) -> Vec<u32> {
    let k = nodes.len();
    let mut idx_map: FastHashMap<NodeId, usize> = FastHashMap::default();
    idx_map.reserve(k);
    for (i, &nid) in nodes.iter().enumerate() {
        idx_map.insert(nid, i);
    }
    let mut indeg = vec![0u32; k];
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); k];
    for (dst, &nid) in nodes.iter().enumerate() {
        for &iv in module.node_inputs(nid).unwrap_or(&[]) {
            if let Some(vd) = module.values.get(iv)
                && vd.region == rid
                && let ValueOrigin::NodeOutput { node: src_n, .. } = vd.origin
                && let Some(&src) = idx_map.get(&src_n)
                && src != dst
            {
                adj[src].push(dst);
                indeg[dst] += 1;
            }
        }
    }
    let mut depths = vec![0u32; k];
    let mut q: Vec<usize> = (0..k).filter(|&i| indeg[i] == 0).collect();
    let mut head = 0usize;
    while head < q.len() {
        let u = q[head];
        head += 1;
        let nd = depths[u].saturating_add(1);
        for &v in &adj[u] {
            depths[v] = depths[v].max(nd);
            indeg[v] -= 1;
            if indeg[v] == 0 {
                q.push(v);
            }
        }
    }
    depths
}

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

fn lanes_from_same_pack(
    lanes: &[ValueId],
    val_to_pack: &FastHashMap<ValueId, (usize, usize)>,
) -> Option<usize> {
    let &(first_p, first_l) = val_to_pack.get(lanes.first()?)?;
    if first_l != 0 {
        return None;
    }
    for (i, &vid) in lanes.iter().enumerate() {
        let &(p, l) = val_to_pack.get(&vid)?;
        if p != first_p || l != i {
            return None;
        }
    }
    Some(first_p)
}

pub(super) fn plan_region_slp(
    module: &ZirModule,
    rid: RegionId,
    cfg: &SlpConfig,
    reg_crypto: bool,
    non_affine: &FastHashSet<NodeId>,
    acc: &mut PlanAcc,
) {
    let Some(reg) = module.regions.get(rid) else {
        return;
    };
    if !matches!(
        reg.kind,
        RegionKind::Function | RegionKind::ThetaBody | RegionKind::GammaBranch | RegionKind::Lambda
    ) {
        return;
    }
    let secret = propagate_secret(module, rid, &cfg.secret_values);
    let depths = compute_topo_depths(module, rid, &reg.nodes);
    let mut buckets: BucketMap = FastHashMap::default();
    let mut keys: Vec<(u32, SlpOp, SimdElemKind)> = Vec::new();
    for (idx, &nid) in reg.nodes.iter().enumerate() {
        collect_candidate(
            module,
            nid,
            depths[idx],
            cfg,
            reg_crypto,
            &secret,
            non_affine,
            &mut buckets,
            &mut keys,
            acc,
        );
    }
    keys.sort_unstable();
    let cands = build_cand_packs(cfg, &keys, &mut buckets, acc);
    score_and_emit(module, rid, cfg, &cands, acc);
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal candidate filter helper"
)]
fn collect_candidate(
    module: &ZirModule,
    nid: NodeId,
    depth: u32,
    cfg: &SlpConfig,
    reg_crypto: bool,
    secret: &FastHashSet<ValueId>,
    non_affine: &FastHashSet<NodeId>,
    buckets: &mut BucketMap,
    keys: &mut Vec<(u32, SlpOp, SimdElemKind)>,
    acc: &mut PlanAcc,
) {
    let Some(&[out_vid]) = module.node_outputs(nid) else {
        return;
    };
    let Some(fact) = module.edge_fact(out_vid) else {
        return;
    };
    let Some((op, elem)) = classify_node(module, nid, &fact.ty) else {
        return;
    };
    let Some(ins) = module.node_inputs(nid) else {
        return;
    };
    if ins.len() != op.arity()
        || !ins
            .iter()
            .all(|&iv| module.edge_fact(iv).is_some_and(|f| f.ty == fact.ty))
    {
        return;
    }
    let is_sec = secret.contains(&out_vid) || ins.iter().any(|iv| secret.contains(iv));
    if non_affine.contains(&nid) || fact.purity == Purity::Impure {
        acc.skipped_nodes += 1;
        return;
    }
    if ((reg_crypto || is_sec) && (elem.is_float() || op.is_var_latency())) || is_sec {
        acc.rejected_cryptosafe += 1;
        acc.skipped_nodes += 1;
        return;
    }
    if elem == SimdElemKind::I64
        && op.needs_i64_overflow_proof()
        && !i64_proved_no_overflow(module, nid, op, fact)
    {
        acc.rejected_overflow += 1;
        acc.skipped_nodes += 1;
        return;
    }
    let max_lanes = cfg.target.lanes_for(elem).min(MAX_SLP_LANES);
    if (elem == SimdElemKind::F64 && !cfg.target.supports_f64) || max_lanes < 2 {
        acc.skipped_nodes += 1;
        return;
    }
    let key = (depth, op, elem);
    buckets
        .entry(key)
        .or_insert_with(|| {
            keys.push(key);
            Vec::new()
        })
        .push((nid, out_vid));
}

fn build_cand_packs(
    cfg: &SlpConfig,
    keys: &[(u32, SlpOp, SimdElemKind)],
    buckets: &mut BucketMap,
    acc: &mut PlanAcc,
) -> Vec<CandPack> {
    let mut cands = Vec::new();
    for &key in keys {
        if let Some(items) = buckets.get_mut(&key) {
            items.sort_unstable_by_key(|&(nid, _)| nid);
            let max_lanes = cfg.target.lanes_for(key.2).min(MAX_SLP_LANES);
            let mut pos = 0usize;
            while items.len() - pos >= 2 {
                let width = if max_lanes >= 4 && items.len() - pos >= 4 {
                    4
                } else {
                    2
                };
                let slice = &items[pos..(pos + width)];
                cands.push(CandPack {
                    topo_depth: key.0,
                    op: key.1,
                    elem: key.2,
                    lanes: width,
                    nodes: slice.iter().map(|&(n, _)| n).collect(),
                    outputs: slice.iter().map(|&(_, v)| v).collect(),
                });
                pos += width;
            }
            acc.skipped_nodes += items.len() - pos;
        }
    }
    cands
}

fn score_and_emit(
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
                visit_nested_uses(module, nid, &mut work, |iv| {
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
    for slot in 0..cp.op.arity() {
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
        if let Some(prod_p) = lanes_from_same_pack(&lanes, val_to_pack)
            && cp.topo_depth.saturating_sub(cands[prod_p].topo_depth) <= max_span
        {
            uf_union(parent, pi, prod_p);
        } else if lanes.windows(2).all(|w| w[0] == w[1]) || all_const_lanes(module, &lanes) {
            insert_cost += 1;
        } else {
            insert_cost += cp.lanes as u32;
        }
        prev_lanes = Some(lanes);
    }
    let extract_cost = cp
        .outputs
        .iter()
        .filter(|v| scalar_uses.contains(v))
        .count() as u32;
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

fn visit_nested_uses(
    module: &ZirModule,
    nid: NodeId,
    work: &mut Vec<RegionId>,
    mut on_use: impl FnMut(ValueId),
) {
    work.clear();
    if let Some(node) = module.nodes.get(nid) {
        super::push_child_regions(module, node.kind, work);
    }
    while let Some(crid) = work.pop() {
        let Some(creg) = module.regions.get(crid) else {
            continue;
        };
        for &rv in &creg.results {
            on_use(rv);
        }
        for &cnid in &creg.nodes {
            for &iv in module.node_inputs(cnid).unwrap_or(&[]) {
                on_use(iv);
            }
            if let Some(cnode) = module.nodes.get(cnid) {
                super::push_child_regions(module, cnode.kind, work);
            }
        }
    }
}
