//! `O(V + E)` region SLP candidate matching, profitability scoring, and
//! barrier-free schedule builder for [`super`].

#![forbid(unsafe_code)]

use cranelift_module::Module;
use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ApplyTarget, IntrinsicId, NodeId, NodeKind, PrimOp, Purity, RegionId, RegionKind, ValueId,
    ValueOrigin, ZirModule,
};

use crate::abi_map::ValRepr;
use crate::ssa_lower::LowerModuleCtx;

type CgBucketMap = FastHashMap<(u32, SlpCgOp, SlpCarrier), Vec<(NodeId, ValueId)>>;

use super::{RegionSlpPlan, ScheduledPack, SlpCarrier, SlpCgOp, same_pack_lanes};

/// Maximum horizontal SLP tree depth span (`O(V + E)` bound).
const MAX_TREE_SPAN: u32 = 16;

struct RawCand {
    topo_depth: u32,
    op: SlpCgOp,
    carrier: SlpCarrier,
    nodes: Vec<NodeId>,
    outputs: Vec<ValueId>,
    inputs: Vec<Vec<ValueId>>,
}

fn classify_cg_node(zir: &ZirModule, nid: NodeId, repr: ValRepr) -> Option<(SlpCgOp, SlpCarrier)> {
    let node = zir.nodes.get(nid)?;
    let carrier = match repr {
        ValRepr::UnboxedF64 => SlpCarrier::F64X2,
        ValRepr::UnboxedF32 => SlpCarrier::F32X4,
        ValRepr::UnboxedI64 => SlpCarrier::I64X2,
        _ => return None,
    };
    let op = match node.kind {
        NodeKind::Prim(PrimOp::Add) => SlpCgOp::Add,
        NodeKind::Prim(PrimOp::Sub) => SlpCgOp::Sub,
        NodeKind::Prim(PrimOp::Mul) => SlpCgOp::Mul,
        NodeKind::Prim(PrimOp::Div) if carrier.is_float() => SlpCgOp::Div,
        NodeKind::Prim(PrimOp::Neg) => SlpCgOp::Neg,
        NodeKind::Prim(PrimOp::Abs) if carrier.is_float() => SlpCgOp::Abs,
        NodeKind::Prim(PrimOp::BitAnd) if carrier == SlpCarrier::I64X2 => SlpCgOp::BitAnd,
        NodeKind::Prim(PrimOp::BitOr) if carrier == SlpCarrier::I64X2 => SlpCgOp::BitOr,
        NodeKind::Prim(PrimOp::BitXor) if carrier == SlpCarrier::I64X2 => SlpCgOp::BitXor,
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } if carrier.is_float() && zir.intrinsic_of(fid) == Some(IntrinsicId::MathSqrt) => {
            SlpCgOp::Sqrt
        }
        _ => return None,
    };
    Some((op, carrier))
}

fn visit_node_uses(zir: &ZirModule, nid: NodeId, mut f: impl FnMut(ValueId)) {
    for &iv in zir.node_inputs(nid).unwrap_or(&[]) {
        f(iv);
    }
    let mut stack = Vec::new();
    if let Some(node) = zir.nodes.get(nid) {
        if let NodeKind::Lambda { body, .. } = node.kind {
            stack.push(body);
        } else {
            crate::ssa_lower_frame::push_child_regions(zir, node.kind, &mut stack);
        }
    }
    while let Some(child_rid) = stack.pop() {
        if let Some(reg) = zir.regions.get(child_rid) {
            for &rv in &reg.results {
                f(rv);
            }
            for &cnid in &reg.nodes {
                for &iv in zir.node_inputs(cnid).unwrap_or(&[]) {
                    f(iv);
                }
                if let Some(cnode) = zir.nodes.get(cnid) {
                    if let NodeKind::Lambda { body, .. } = cnode.kind {
                        stack.push(body);
                    } else {
                        crate::ssa_lower_frame::push_child_regions(zir, cnode.kind, &mut stack);
                    }
                }
            }
        }
    }
}

fn compute_depths_and_pos(
    zir: &ZirModule,
    rid: RegionId,
    node_order: &[NodeId],
) -> (FastHashMap<NodeId, usize>, Vec<u32>) {
    let k = node_order.len();
    let mut pos_map = FastHashMap::default();
    pos_map.reserve(k);
    for (i, &nid) in node_order.iter().enumerate() {
        pos_map.insert(nid, i);
    }
    let mut depths = vec![0u32; k];
    for (dst, &nid) in node_order.iter().enumerate() {
        let mut d = 0u32;
        visit_node_uses(zir, nid, |iv| {
            if let Some(vd) = zir.values.get(iv)
                && vd.region == rid
                && let ValueOrigin::NodeOutput { node: src_n, .. } = vd.origin
                && let Some(&src) = pos_map.get(&src_n)
                && src < dst
            {
                d = d.max(depths[src].saturating_add(1));
            }
        });
        depths[dst] = d;
    }
    (pos_map, depths)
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

/// Builds a barrier-free, profitable `O(V + E)` 128-bit SIMD SLP schedule for `rid`.
pub(crate) fn build_region_slp_plan<M: Module>(
    mctx: &LowerModuleCtx<'_, M>,
    rid: RegionId,
    node_order: &[NodeId],
    tail_nid: Option<NodeId>,
) -> RegionSlpPlan {
    if !mctx.slp.enabled || !mctx.opt.enabled || node_order.len() < 2 {
        return RegionSlpPlan::default();
    }
    let Some(reg) = mctx.zir.regions.get(rid) else {
        return RegionSlpPlan::default();
    };
    if !matches!(
        reg.kind,
        RegionKind::Function | RegionKind::ThetaBody | RegionKind::GammaBranch | RegionKind::Lambda
    ) {
        return RegionSlpPlan::default();
    }
    let reg_crypto = mctx.slp.crypto_regions.contains(&rid);
    let (pos_map, depths) = compute_depths_and_pos(mctx.zir, rid, node_order);
    let cands = collect_cands(mctx, node_order, tail_nid, reg_crypto, &depths);
    if cands.is_empty() {
        return RegionSlpPlan::default();
    }
    schedule_profitable_cands(mctx.zir, rid, node_order, &pos_map, &cands)
}

fn collect_cands<M: Module>(
    mctx: &LowerModuleCtx<'_, M>,
    node_order: &[NodeId],
    tail_nid: Option<NodeId>,
    reg_crypto: bool,
    depths: &[u32],
) -> Vec<RawCand> {
    let mut buckets: CgBucketMap = FastHashMap::default();
    let mut keys: Vec<(u32, SlpCgOp, SlpCarrier)> = Vec::new();
    for (pos, &nid) in node_order.iter().enumerate() {
        if tail_nid == Some(nid) {
            continue;
        }
        let nopt = mctx.opt.node(nid);
        if nopt.is_dead || nopt.cse_alias.is_some() || nopt.const_fold.is_some() {
            continue;
        }
        if mctx
            .rc
            .node(nid)
            .is_some_and(|rc| !rc.pre.is_empty() || !rc.post.is_empty())
        {
            continue;
        }
        let Some(&[out_vid]) = mctx.zir.node_outputs(nid) else {
            continue;
        };
        if mctx
            .zir
            .edge_fact(out_vid)
            .is_none_or(|f| f.purity == Purity::Impure)
        {
            continue;
        }
        let repr = mctx.opt.repr(out_vid);
        let Some((op, carrier)) = classify_cg_node(mctx.zir, nid, repr) else {
            continue;
        };
        if reg_crypto && (carrier.is_float() || op.is_var_latency()) {
            continue;
        }
        if carrier == SlpCarrier::I64X2 && op.needs_overflow_proof() && !nopt.elide_overflow {
            continue;
        }
        let Some(ins) = mctx.zir.node_inputs(nid) else {
            continue;
        };
        if ins.len() != op.arity() || !ins.iter().all(|&iv| mctx.opt.repr(iv) == repr) {
            continue;
        }
        let key = (depths[pos], op, carrier);
        buckets
            .entry(key)
            .or_insert_with(|| {
                keys.push(key);
                Vec::new()
            })
            .push((nid, out_vid));
    }
    keys.sort_unstable();
    chunk_cands(mctx.zir, &keys, &buckets)
}

fn chunk_cands(
    zir: &ZirModule,
    keys: &[(u32, SlpCgOp, SlpCarrier)],
    buckets: &CgBucketMap,
) -> Vec<RawCand> {
    let mut cands = Vec::new();
    for &key in keys {
        if let Some(items) = buckets.get(&key) {
            let lanes = key.2.lanes();
            for chunk in items.chunks_exact(lanes) {
                let nodes: Vec<NodeId> = chunk.iter().map(|&(n, _)| n).collect();
                let outputs: Vec<ValueId> = chunk.iter().map(|&(_, v)| v).collect();
                let mut inputs = Vec::with_capacity(key.1.arity());
                for slot in 0..key.1.arity() {
                    inputs.push(
                        nodes
                            .iter()
                            .filter_map(|&n| zir.node_inputs(n).and_then(|s| s.get(slot).copied()))
                            .collect(),
                    );
                }
                cands.push(RawCand {
                    topo_depth: key.0,
                    op: key.1,
                    carrier: key.2,
                    nodes,
                    outputs,
                    inputs,
                });
            }
        }
    }
    cands
}

fn schedule_profitable_cands(
    zir: &ZirModule,
    rid: RegionId,
    node_order: &[NodeId],
    pos_map: &FastHashMap<NodeId, usize>,
    cands: &[RawCand],
) -> RegionSlpPlan {
    let mut val_to_cand: FastHashMap<ValueId, (usize, usize)> = FastHashMap::default();
    let mut cand_nodes: FastHashSet<NodeId> = FastHashSet::default();
    for (ci, c) in cands.iter().enumerate() {
        for (li, &v) in c.outputs.iter().enumerate() {
            val_to_cand.insert(v, (ci, li));
        }
        cand_nodes.extend(c.nodes.iter().copied());
    }
    let mut first_use: FastHashMap<ValueId, usize> = FastHashMap::default();
    let mut scalar_uses: FastHashSet<ValueId> = FastHashSet::default();
    if let Some(reg) = zir.regions.get(rid) {
        for &rv in &reg.results {
            scalar_uses.insert(rv);
            first_use.entry(rv).or_insert(node_order.len());
        }
    }
    for (pos, &nid) in node_order.iter().enumerate() {
        let is_packed = cand_nodes.contains(&nid);
        visit_node_uses(zir, nid, |iv| {
            if !is_packed {
                scalar_uses.insert(iv);
            }
            first_use
                .entry(iv)
                .and_modify(|p| *p = (*p).min(pos))
                .or_insert(pos);
        });
    }
    let mut parent: Vec<usize> = (0..cands.len()).collect();
    let mut sums: FastHashMap<usize, (u32, u32)> = FastHashMap::default();
    let mut per_cand = Vec::with_capacity(cands.len());
    for (ci, c) in cands.iter().enumerate() {
        let mut ins_cost = 0u32;
        for (slot, lanes) in c.inputs.iter().enumerate() {
            if slot > 0 && c.inputs[slot - 1] == *lanes {
                continue;
            }
            if let Some(p) = same_pack_lanes(lanes, &val_to_cand)
                && c.topo_depth.saturating_sub(cands[p].topo_depth) <= MAX_TREE_SPAN
            {
                uf_union(&mut parent, ci, p);
            } else if lanes.windows(2).all(|w| w[0] == w[1]) {
                ins_cost += 1;
            } else {
                ins_cost += lanes.len() as u32;
            }
        }
        let ext_cost = c.outputs.iter().filter(|v| scalar_uses.contains(v)).count() as u32;
        let sc = (c.carrier.lanes() as u32) * c.op.scalar_cost();
        let vc = c.op.scalar_cost() + ins_cost + ext_cost;
        per_cand.push((sc, vc));
    }
    for (ci, &(sc, vc)) in per_cand.iter().enumerate() {
        let e = sums.entry(uf_find(&mut parent, ci)).or_insert((0, 0));
        e.0 += sc;
        e.1 += vc;
    }
    build_final_schedule(
        zir,
        rid,
        node_order,
        pos_map,
        cands,
        &mut parent,
        &sums,
        &first_use,
    )
}

#[expect(clippy::too_many_arguments, reason = "internal schedule materializer")]
fn build_final_schedule(
    zir: &ZirModule,
    rid: RegionId,
    node_order: &[NodeId],
    pos_map: &FastHashMap<NodeId, usize>,
    cands: &[RawCand],
    parent: &mut [usize],
    sums: &FastHashMap<usize, (u32, u32)>,
    first_use: &FastHashMap<ValueId, usize>,
) -> RegionSlpPlan {
    let mut plan = RegionSlpPlan {
        by_pos: vec![Vec::new(); node_order.len() + 1],
        ..RegionSlpPlan::default()
    };
    for (ci, c) in cands.iter().enumerate() {
        let root = uf_find(parent, ci);
        let &(sc, vc) = sums.get(&root).unwrap_or(&(0, 0));
        if vc >= sc {
            continue;
        }
        let mut earliest = 0usize;
        for lanes in &c.inputs {
            for &iv in lanes {
                if let Some(vd) = zir.values.get(iv)
                    && vd.region == rid
                    && let ValueOrigin::NodeOutput { node: src_n, .. } = vd.origin
                    && let Some(&p) = pos_map.get(&src_n)
                {
                    earliest = earliest.max(p + 1);
                }
            }
        }
        let min_member = c
            .nodes
            .iter()
            .filter_map(|n| pos_map.get(n).copied())
            .min()
            .unwrap_or(0);
        let latest = c
            .outputs
            .iter()
            .filter_map(|v| first_use.get(v).copied())
            .min()
            .unwrap_or(node_order.len());
        let emit_pos = earliest.max(min_member);
        if emit_pos > latest || emit_pos > node_order.len() {
            continue;
        }
        let pid = plan.packs.len();
        for (li, &vid) in c.outputs.iter().enumerate() {
            plan.val_to_pack.insert(vid, (pid, li));
        }
        plan.packed_nodes.extend(c.nodes.iter().copied());
        plan.by_pos[emit_pos].push(pid);
        plan.packs.push(ScheduledPack {
            op: c.op,
            carrier: c.carrier,
            topo_depth: c.topo_depth,
            inputs: c.inputs.clone(),
            outputs: c.outputs.clone(),
            extract_mask: (1u8 << c.carrier.lanes()) - 1,
        });
    }
    for slot in &mut plan.by_pos {
        slot.sort_by_key(|&pid| plan.packs[pid].topo_depth);
    }
    plan
}
