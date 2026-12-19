//! Internal `O(V + E)` region analysis and safety guards for
//! [`super::plan_strict_ieee_slp`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ApplyTarget, IntrinsicId, NodeId, NodeKind, PrimOp, Purity, RegionId, RegionKind, ValueId,
    ValueOrigin, ZirModule, ZirType,
};

use crate::vectorize::SimdElemKind;

use super::iso::{
    EligibleInfo, EligibleMap, build_use_map, grow_bottom_up, pack_isomorphic_remaining,
    seed_from_mem_loads,
};
use super::score::{filter_acyclic_packs, score_and_emit};
use super::{MAX_SLP_LANES, SlpConfig, SlpOp, SlpTreePack, i64_proved_no_overflow};

type BucketMap = FastHashMap<(u32, SlpOp, SimdElemKind), Vec<(NodeId, ValueId)>>;

#[derive(Default)]
pub(super) struct PlanAcc {
    pub(super) packs: Vec<SlpTreePack>,
    pub(super) packed_nodes: usize,
    pub(super) skipped_nodes: usize,
    pub(super) rejected_unprofitable: usize,
    pub(super) rejected_overflow: usize,
    pub(super) rejected_cryptosafe: usize,
}

pub(super) struct CandPack {
    pub(super) topo_depth: u32,
    pub(super) op: SlpOp,
    pub(super) elem: SimdElemKind,
    pub(super) lanes: usize,
    pub(super) nodes: Vec<NodeId>,
    pub(super) outputs: Vec<ValueId>,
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
            super::mem::visit_nested_uses(module, nid, &mut work, |iv| {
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
    let mut node_depth: FastHashMap<NodeId, u32> = FastHashMap::default();
    let mut eligible: EligibleMap = FastHashMap::default();
    for (idx, &nid) in reg.nodes.iter().enumerate() {
        node_depth.insert(nid, depths[idx]);
        collect_candidate(
            module,
            nid,
            depths[idx],
            cfg,
            reg_crypto,
            &secret,
            non_affine,
            &mut eligible,
            acc,
        );
    }
    let load_cands = super::mem::collect_vec_load_cands(
        module, reg, &depths, cfg, reg_crypto, &secret, non_affine, acc,
    );
    let store_cands = super::mem::collect_vec_store_cands(
        module, reg, &depths, cfg, reg_crypto, &secret, non_affine, acc,
    );
    let arith_cands = match_arith_packs(
        module,
        rid,
        cfg,
        &reg.nodes,
        &eligible,
        &node_depth,
        &load_cands,
        &store_cands,
        acc,
    );
    let mut cands = load_cands;
    cands.extend(arith_cands);
    cands.extend(store_cands);
    cands.sort_unstable_by_key(|cp| {
        (
            cp.topo_depth,
            cp.op.tag(),
            cp.elem.tag(),
            cp.nodes.first().copied().map_or(0, |n| n.0),
        )
    });
    let cands = filter_acyclic_packs(module, rid, cands);
    score_and_emit(module, rid, cfg, &cands, acc);
}

#[expect(clippy::too_many_arguments, reason = "internal arithmetic matcher")]
fn match_arith_packs(
    module: &ZirModule,
    rid: RegionId,
    cfg: &SlpConfig,
    reg_nodes: &[NodeId],
    eligible: &EligibleMap,
    node_depth: &FastHashMap<NodeId, u32>,
    load_cands: &[CandPack],
    store_cands: &[CandPack],
    acc: &mut PlanAcc,
) -> Vec<CandPack> {
    let Some(reg) = module.regions.get(rid) else {
        return Vec::new();
    };
    let (uses_of, use_cnt) = build_use_map(module, reg);
    let mut claimed: FastHashSet<NodeId> = FastHashSet::default();
    for cp in load_cands.iter().chain(store_cands.iter()) {
        claimed.extend(cp.nodes.iter().copied());
    }
    let mut arith_cands = Vec::new();
    for sp in store_cands {
        grow_bottom_up(
            module,
            rid,
            cfg,
            sp,
            eligible,
            node_depth,
            &mut claimed,
            &mut arith_cands,
        );
    }
    seed_from_mem_loads(
        module,
        rid,
        cfg,
        load_cands,
        eligible,
        node_depth,
        &uses_of,
        &mut claimed,
        &mut arith_cands,
    );
    pack_isomorphic_remaining(
        module,
        rid,
        cfg,
        reg_nodes,
        eligible,
        node_depth,
        &uses_of,
        &use_cnt,
        &mut claimed,
        &mut arith_cands,
    );
    arith_cands.extend(pack_fallback_buckets(
        module, cfg, reg_nodes, eligible, &claimed, acc,
    ));
    arith_cands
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
    eligible: &mut EligibleMap,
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
    eligible.insert(
        nid,
        EligibleInfo {
            depth,
            op,
            elem,
            out: out_vid,
        },
    );
}

fn pack_fallback_buckets(
    module: &ZirModule,
    cfg: &SlpConfig,
    reg_nodes: &[NodeId],
    eligible: &EligibleMap,
    claimed: &FastHashSet<NodeId>,
    acc: &mut PlanAcc,
) -> Vec<CandPack> {
    let mut buckets: BucketMap = FastHashMap::default();
    let mut keys: Vec<(u32, SlpOp, SimdElemKind)> = Vec::new();
    for &nid in reg_nodes {
        if claimed.contains(&nid) {
            continue;
        }
        let Some(info) = eligible.get(&nid) else {
            continue;
        };
        let key = (info.depth, info.op, info.elem);
        buckets
            .entry(key)
            .or_insert_with(|| {
                keys.push(key);
                Vec::new()
            })
            .push((nid, info.out));
    }
    keys.sort_unstable();
    let mut cands = Vec::new();
    for key in keys {
        if let Some(items) = buckets.get_mut(&key) {
            items.sort_unstable_by_key(|&(nid, _)| super::mem::producer_affinity_key(module, nid));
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

#[cfg(test)]
#[path = "f64_3d_tests.rs"]
mod f64_3d_tests;
