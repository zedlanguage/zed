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
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_lower::LowerModuleCtx;

type CgBucketMap = FastHashMap<(u32, SlpCgOp, SlpCarrier), Vec<(NodeId, ValueId)>>;
type LeftoverMap = FastHashMap<(SlpCgOp, SlpCarrier), Vec<(u32, NodeId, ValueId)>>;

use super::{
    RegionSlpPlan, SlpCarrier, SlpCgOp, resolve_const_bits, same_pack_lanes,
    schedule::{materialize_plan, resolve_schedule},
};

/// Maximum horizontal SLP tree depth span (`O(V + E)` bound).
const MAX_TREE_SPAN: u32 = 16;

pub(super) struct RawCand {
    pub(super) topo_depth: u32,
    pub(super) op: SlpCgOp,
    pub(super) carrier: SlpCarrier,
    pub(super) nodes: Vec<NodeId>,
    pub(super) outputs: Vec<ValueId>,
    pub(super) inputs: Vec<Vec<ValueId>>,
    pub(super) elide_bounds: bool,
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

pub(super) fn visit_node_uses(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    nid: NodeId,
    mut f: impl FnMut(ValueId),
) {
    if let Some(alias) = opt.node(nid).cse_alias {
        f(alias);
    }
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
                if let Some(alias) = opt.node(cnid).cse_alias {
                    f(alias);
                }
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
    opt: &ModuleOptPlan,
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
        visit_node_uses(zir, opt, nid, |iv| {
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

/// Returns `true` iff `src_node` transitively depends on `target_node` inside `rid`.
fn node_depends_on(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    rid: RegionId,
    pos_map: &FastHashMap<NodeId, usize>,
    depths: &[u32],
    src_node: NodeId,
    target_node: NodeId,
) -> bool {
    let min_depth = pos_map.get(&target_node).map_or(0, |&p| depths[p]);
    let mut visited = FastHashSet::default();
    let mut stack = vec![src_node];
    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        let mut hit = false;
        visit_node_uses(zir, opt, cur, |iv| {
            if let Some(vd) = zir.values.get(iv)
                && vd.region == rid
                && let ValueOrigin::NodeOutput { node: dep, .. } = vd.origin
            {
                if dep == target_node {
                    hit = true;
                } else if let Some(&p) = pos_map.get(&dep)
                    && depths[p] >= min_depth
                {
                    stack.push(dep);
                }
            }
        });
        if hit {
            return true;
        }
    }
    false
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
    let (pos_map, depths) = compute_depths_and_pos(mctx.zir, mctx.opt, rid, node_order);
    let arith = collect_cands(
        mctx, rid, node_order, tail_nid, reg_crypto, &pos_map, &depths,
    );
    let mem =
        super::mem::collect_cg_mem_cands(mctx, rid, node_order, tail_nid, reg_crypto, &depths);
    let cands = super::schedule::dedup_mem_vs_arith(arith, mem);
    if cands.is_empty() {
        return RegionSlpPlan::default();
    }
    schedule_profitable_cands(mctx.zir, mctx.opt, rid, node_order, &pos_map, &cands)
}

fn collect_cands<M: Module>(
    mctx: &LowerModuleCtx<'_, M>,
    rid: RegionId,
    node_order: &[NodeId],
    tail_nid: Option<NodeId>,
    reg_crypto: bool,
    pos_map: &FastHashMap<NodeId, usize>,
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
    chunk_cands(mctx.zir, mctx.opt, rid, pos_map, depths, &keys, &buckets)
}

fn make_cand(
    zir: &ZirModule,
    topo_depth: u32,
    op: SlpCgOp,
    carrier: SlpCarrier,
    chunk: &[(NodeId, ValueId)],
) -> RawCand {
    let nodes: Vec<NodeId> = chunk.iter().map(|&(n, _)| n).collect();
    let outputs: Vec<ValueId> = chunk.iter().map(|&(_, v)| v).collect();
    let mut inputs = Vec::with_capacity(op.arity());
    for slot in 0..op.arity() {
        inputs.push(
            nodes
                .iter()
                .filter_map(|&n| zir.node_inputs(n).and_then(|s| s.get(slot).copied()))
                .collect(),
        );
    }
    RawCand {
        topo_depth,
        op,
        carrier,
        nodes,
        outputs,
        inputs,
        elide_bounds: false,
    }
}

fn chunk_cands(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    rid: RegionId,
    pos_map: &FastHashMap<NodeId, usize>,
    depths: &[u32],
    keys: &[(u32, SlpCgOp, SlpCarrier)],
    buckets: &CgBucketMap,
) -> Vec<RawCand> {
    let mut cands = Vec::new();
    let mut leftovers: LeftoverMap = FastHashMap::default();
    let mut leftover_keys: Vec<(SlpCgOp, SlpCarrier)> = Vec::new();
    for &key in keys {
        let Some(items) = buckets.get(&key) else {
            continue;
        };
        let lanes = key.2.lanes();
        let mut iter = items.chunks_exact(lanes);
        for chunk in &mut iter {
            cands.push(make_cand(zir, key.0, key.1, key.2, chunk));
        }
        if key.1.is_var_latency()
            && lanes == 2
            && let &[rem] = iter.remainder()
        {
            let lk = (key.1, key.2);
            leftovers
                .entry(lk)
                .or_insert_with(|| {
                    leftover_keys.push(lk);
                    Vec::new()
                })
                .push((key.0, rem.0, rem.1));
        }
    }
    for lk in leftover_keys {
        let Some(items) = leftovers.get(&lk) else {
            continue;
        };
        let mut used = vec![false; items.len()];
        for i in 0..items.len() {
            if used[i] {
                continue;
            }
            for j in (i + 1)..items.len() {
                if !used[j]
                    && !node_depends_on(zir, opt, rid, pos_map, depths, items[j].1, items[i].1)
                {
                    used[i] = true;
                    used[j] = true;
                    let pair = [(items[i].1, items[i].2), (items[j].1, items[j].2)];
                    cands.push(make_cand(zir, items[j].0, lk.0, lk.1, &pair));
                    break;
                }
            }
        }
    }
    cands
}

fn score_cand_and_union(
    zir: &ZirModule,
    cands: &[RawCand],
    ci: usize,
    c: &RawCand,
    val_to_cand: &FastHashMap<ValueId, (usize, usize)>,
    scalar_uses: &FastHashSet<ValueId>,
    parent: &mut [usize],
) -> (u32, u32) {
    let mut ins_cost = 0u32;
    let slot_range = match c.op {
        SlpCgOp::VecLoad => 0..0,
        SlpCgOp::VecStore => 2..3,
        _ => 0..c.inputs.len(),
    };
    for slot in slot_range {
        let lanes = &c.inputs[slot];
        if slot > 0 && c.op != SlpCgOp::VecStore && c.inputs[slot - 1] == *lanes {
            continue;
        }
        if let Some(p) = same_pack_lanes(lanes, val_to_cand)
            && c.topo_depth.saturating_sub(cands[p].topo_depth) <= MAX_TREE_SPAN
        {
            uf_union(parent, ci, p);
        } else if lanes.windows(2).all(|w| w[0] == w[1])
            || lanes
                .iter()
                .all(|&iv| resolve_const_bits(zir, iv, c.carrier).is_some())
        {
            ins_cost += 1;
        } else {
            ins_cost += lanes.len() as u32;
        }
    }
    let ext_cost = if c.op == SlpCgOp::VecStore {
        0
    } else {
        c.outputs.iter().filter(|v| scalar_uses.contains(v)).count() as u32
    };
    let sc = (c.carrier.lanes() as u32) * c.op.scalar_cost();
    (sc, c.op.scalar_cost() + ins_cost + ext_cost)
}

fn schedule_profitable_cands(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    rid: RegionId,
    node_order: &[NodeId],
    pos_map: &FastHashMap<NodeId, usize>,
    cands: &[RawCand],
) -> RegionSlpPlan {
    let mut val_to_cand: FastHashMap<ValueId, (usize, usize)> = FastHashMap::default();
    let mut cand_nodes: FastHashSet<NodeId> = FastHashSet::default();
    for (ci, c) in cands.iter().enumerate() {
        if c.op != SlpCgOp::VecStore {
            for (li, &v) in c.outputs.iter().enumerate() {
                val_to_cand.insert(v, (ci, li));
            }
        }
        cand_nodes.extend(c.nodes.iter().copied());
    }
    let mut scalar_uses: FastHashSet<ValueId> = FastHashSet::default();
    if let Some(reg) = zir.regions.get(rid) {
        scalar_uses.extend(reg.results.iter().copied());
    }
    for &nid in node_order {
        if !cand_nodes.contains(&nid) {
            visit_node_uses(zir, opt, nid, |iv| {
                scalar_uses.insert(iv);
            });
        }
    }
    let mut parent: Vec<usize> = (0..cands.len()).collect();
    let mut sums: FastHashMap<usize, (u32, u32)> = FastHashMap::default();
    let per_cand: Vec<(u32, u32)> = cands
        .iter()
        .enumerate()
        .map(|(ci, c)| {
            score_cand_and_union(zir, cands, ci, c, &val_to_cand, &scalar_uses, &mut parent)
        })
        .collect();
    for (ci, &(sc, vc)) in per_cand.iter().enumerate() {
        let e = sums.entry(uf_find(&mut parent, ci)).or_insert((0, 0));
        e.0 += sc;
        e.1 += vc;
    }
    let mut active: Vec<bool> = (0..cands.len())
        .map(|ci| {
            let &(sc, vc) = sums.get(&uf_find(&mut parent, ci)).unwrap_or(&(0, 0));
            vc < sc
        })
        .collect();
    let (emit_pos, topo_order) =
        resolve_schedule(zir, opt, rid, node_order, pos_map, cands, &mut active);
    materialize_plan(
        zir,
        opt,
        rid,
        node_order,
        cands,
        &active,
        &emit_pos,
        &topo_order,
    )
}
