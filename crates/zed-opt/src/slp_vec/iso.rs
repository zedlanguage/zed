//! Strict-IEEE horizontal SLP isomorphism seeding, bounded cross-depth
//! independence verification, and cycle-free pack DAG filtering (`O(V + E)`).

#![forbid(unsafe_code)]

use std::cmp::Reverse;
use std::collections::VecDeque;

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{NodeId, NodeKind, PrimOp, Region, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::vectorize::SimdElemKind;

use super::analyze::CandPack;
use super::{MAX_SLP_LANES, MAX_SLP_TREE_DEPTH, SlpConfig, SlpOp};

const MAX_DEPTH_SKEW: u32 = 2;
const MAX_DEP_STEPS: usize = 32;

#[derive(Clone, Copy)]
pub(super) struct EligibleInfo {
    pub(super) depth: u32,
    pub(super) op: SlpOp,
    pub(super) elem: SimdElemKind,
    pub(super) out: ValueId,
}

pub(super) type EligibleMap = FastHashMap<NodeId, EligibleInfo>;
pub(super) type UseMap = FastHashMap<ValueId, Vec<(NodeId, usize)>>;

pub(super) fn build_use_map(
    module: &ZirModule,
    reg: &Region,
) -> (UseMap, FastHashMap<ValueId, u32>) {
    let mut uses_of: UseMap = FastHashMap::default();
    let mut use_cnt: FastHashMap<ValueId, u32> = FastHashMap::default();
    for &nid in &reg.nodes {
        for (slot, &iv) in module.node_inputs(nid).unwrap_or(&[]).iter().enumerate() {
            uses_of.entry(iv).or_default().push((nid, slot));
            *use_cnt.entry(iv).or_insert(0) += 1;
        }
    }
    (uses_of, use_cnt)
}

/// Returns `true` iff no node in `nodes` transitively depends on another node in `nodes`.
///
/// Bounded by `MAX_DEP_STEPS` (`O(1)` per candidate pack); fails closed (`false`) if exceeded.
pub(super) fn are_independent(
    module: &ZirModule,
    rid: RegionId,
    nodes: &[NodeId],
    node_depth: &FastHashMap<NodeId, u32>,
) -> bool {
    let mut min_d = u32::MAX;
    let mut max_d = 0u32;
    for &nid in nodes {
        let d = node_depth.get(&nid).copied().unwrap_or(0);
        min_d = min_d.min(d);
        max_d = max_d.max(d);
    }
    if min_d == max_d {
        return true;
    }
    if max_d.saturating_sub(min_d) > MAX_DEPTH_SKEW {
        return false;
    }
    let mut stack: Vec<NodeId> = nodes
        .iter()
        .copied()
        .filter(|n| node_depth.get(n).copied().unwrap_or(0) > min_d)
        .collect();
    let mut seen: FastHashSet<NodeId> = FastHashSet::default();
    let mut steps = 0usize;
    while let Some(cur) = stack.pop() {
        for &iv in module.node_inputs(cur).unwrap_or(&[]) {
            let Some(vd) = module.values.get(iv) else {
                continue;
            };
            if vd.region != rid {
                continue;
            }
            let ValueOrigin::NodeOutput { node: src, .. } = vd.origin else {
                continue;
            };
            if nodes.contains(&src) {
                return false;
            }
            let sd = node_depth.get(&src).copied().unwrap_or(0);
            if sd > min_d && seen.insert(src) {
                steps += 1;
                if steps > MAX_DEP_STEPS {
                    return false;
                }
                stack.push(src);
            }
        }
    }
    true
}

fn slot_range_for(op: SlpOp) -> std::ops::Range<usize> {
    match op {
        SlpOp::VecLoad => 0..0,
        SlpOp::VecStore => 2..3,
        _ => 0..op.arity(),
    }
}

fn try_build_pack(
    module: &ZirModule,
    rid: RegionId,
    cfg: &SlpConfig,
    nodes: &[NodeId],
    eligible: &EligibleMap,
    node_depth: &FastHashMap<NodeId, u32>,
    claimed: &FastHashSet<NodeId>,
) -> Option<CandPack> {
    let w = nodes.len();
    if w != 2 && w != 4 {
        return None;
    }
    let first = eligible.get(&nodes[0])?;
    let max_lanes = cfg.target.lanes_for(first.elem).min(MAX_SLP_LANES);
    if max_lanes < w {
        return None;
    }
    let mut max_d = 0u32;
    let mut outputs = Vec::with_capacity(w);
    for (i, &nid) in nodes.iter().enumerate() {
        if claimed.contains(&nid) || nodes[..i].contains(&nid) {
            return None;
        }
        let info = eligible.get(&nid)?;
        if info.op != first.op || info.elem != first.elem {
            return None;
        }
        max_d = max_d.max(info.depth);
        outputs.push(info.out);
    }
    if !are_independent(module, rid, nodes, node_depth) {
        return None;
    }
    Some(CandPack {
        topo_depth: max_d,
        op: first.op,
        elem: first.elem,
        lanes: w,
        nodes: nodes.to_vec(),
        outputs,
    })
}

/// Grows isomorphic operand packs bottom-up from `seed` up to `cfg.max_tree_depth`.
#[expect(clippy::too_many_arguments, reason = "internal bottom-up SLP grower")]
pub(super) fn grow_bottom_up(
    module: &ZirModule,
    rid: RegionId,
    cfg: &SlpConfig,
    seed: &CandPack,
    eligible: &EligibleMap,
    node_depth: &FastHashMap<NodeId, u32>,
    claimed: &mut FastHashSet<NodeId>,
    out_cands: &mut Vec<CandPack>,
) {
    let max_depth = cfg.max_tree_depth.min(MAX_SLP_TREE_DEPTH);
    let mut queue: VecDeque<(SlpOp, Vec<NodeId>, usize)> = VecDeque::new();
    queue.push_back((seed.op, seed.nodes.clone(), 0));
    while let Some((op, cur_nodes, level)) = queue.pop_front() {
        if level >= max_depth {
            continue;
        }
        for slot in slot_range_for(op) {
            let mut prods = Vec::with_capacity(cur_nodes.len());
            let mut ok = true;
            for &nid in &cur_nodes {
                let Some(iv) = module
                    .node_inputs(nid)
                    .and_then(|ins| ins.get(slot))
                    .copied()
                else {
                    ok = false;
                    break;
                };
                let Some(vd) = module.values.get(iv) else {
                    ok = false;
                    break;
                };
                if vd.region != rid {
                    ok = false;
                    break;
                }
                if let ValueOrigin::NodeOutput { node: pn, .. } = vd.origin {
                    prods.push(pn);
                } else {
                    ok = false;
                    break;
                }
            }
            if !ok {
                continue;
            }
            if let Some(pack) =
                try_build_pack(module, rid, cfg, &prods, eligible, node_depth, claimed)
            {
                claimed.extend(pack.nodes.iter().copied());
                let next_op = pack.op;
                let next_nodes = pack.nodes.clone();
                out_cands.push(pack);
                queue.push_back((next_op, next_nodes, level + 1));
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal top-down consumer matcher"
)]
fn pick_matching_consumer(
    module: &ZirModule,
    uses: &[(NodeId, usize)],
    want_slot: usize,
    want_op: SlpOp,
    want_elem: SimdElemKind,
    want_other: Option<ValueId>,
    eligible: &EligibleMap,
    claimed: &FastHashSet<NodeId>,
    picked: &[NodeId],
) -> Option<NodeId> {
    let mut fallback = None;
    for &(cn, slot) in uses {
        if slot != want_slot || claimed.contains(&cn) || picked.contains(&cn) {
            continue;
        }
        let Some(info) = eligible.get(&cn) else {
            continue;
        };
        if info.op != want_op || info.elem != want_elem {
            continue;
        }
        if let Some(ov) = want_other
            && let Some(ins) = module.node_inputs(cn)
            && ins.len() == 2
            && ins[1 - want_slot] == ov
        {
            return Some(cn);
        }
        if fallback.is_none() {
            fallback = Some(cn);
        }
    }
    fallback
}

/// Seeds top-down producer-aligned packs from `VecLoad` packs (e.g. unrolled dot products).
#[expect(clippy::too_many_arguments, reason = "internal top-down load seeder")]
pub(super) fn seed_from_mem_loads(
    module: &ZirModule,
    rid: RegionId,
    cfg: &SlpConfig,
    load_packs: &[CandPack],
    eligible: &EligibleMap,
    node_depth: &FastHashMap<NodeId, u32>,
    uses_of: &UseMap,
    claimed: &mut FastHashSet<NodeId>,
    out_cands: &mut Vec<CandPack>,
) {
    let max_depth = cfg.max_tree_depth.min(MAX_SLP_TREE_DEPTH);
    let mut queue: VecDeque<(Vec<ValueId>, usize)> = load_packs
        .iter()
        .map(|lp| (lp.outputs.clone(), 0))
        .collect();
    while let Some((outs, level)) = queue.pop_front() {
        if level >= max_depth || outs.len() < 2 {
            continue;
        }
        let Some(c0_list) = uses_of.get(&outs[0]) else {
            continue;
        };
        for &(c0, slot) in c0_list {
            if claimed.contains(&c0) {
                continue;
            }
            let Some(info0) = eligible.get(&c0) else {
                continue;
            };
            let other0 = module
                .node_inputs(c0)
                .filter(|ins| ins.len() == 2)
                .map(|ins| ins[1 - slot]);
            let mut lane_nodes = Vec::with_capacity(outs.len());
            lane_nodes.push(c0);
            for &ov in &outs[1..] {
                let Some(u_list) = uses_of.get(&ov) else {
                    break;
                };
                if let Some(cn) = pick_matching_consumer(
                    module,
                    u_list,
                    slot,
                    info0.op,
                    info0.elem,
                    other0,
                    eligible,
                    claimed,
                    &lane_nodes,
                ) {
                    lane_nodes.push(cn);
                } else {
                    break;
                }
            }
            if lane_nodes.len() == outs.len()
                && let Some(pack) =
                    try_build_pack(module, rid, cfg, &lane_nodes, eligible, node_depth, claimed)
            {
                claimed.extend(pack.nodes.iter().copied());
                queue.push_back((pack.outputs.clone(), level + 1));
                grow_bottom_up(
                    module, rid, cfg, &pack, eligible, node_depth, claimed, out_cands,
                );
                out_cands.push(pack);
            }
        }
    }
}

fn consumer_signature(module: &ZirModule, uses_of: &UseMap, out_vid: ValueId) -> (u8, u8) {
    let Some(list) = uses_of.get(&out_vid) else {
        return (0, 0);
    };
    let Some(&(cn, slot)) = list.first() else {
        return (0, 0);
    };
    match module.nodes.get(cn).map(|n| n.kind) {
        Some(NodeKind::Prim(PrimOp::Add)) => (1, 0),
        Some(NodeKind::Prim(PrimOp::Sub)) => (2, slot as u8),
        Some(NodeKind::Prim(PrimOp::Mul)) => (3, 0),
        Some(NodeKind::Prim(PrimOp::Div)) => (4, slot as u8),
        Some(NodeKind::Prim(PrimOp::ArraySet)) => (5, slot as u8),
        _ => (0, 0),
    }
}

type IsoKey = (SlpOp, SimdElemKind, bool, (u8, u8), Option<(u8, ValueId)>);

fn iso_key_for(
    module: &ZirModule,
    nid: NodeId,
    info: EligibleInfo,
    uses_of: &UseMap,
    use_cnt: &FastHashMap<ValueId, u32>,
) -> IsoKey {
    let ins = module.node_inputs(nid).unwrap_or(&[]);
    let self_rep = ins.len() == 2 && ins[0] == ins[1];
    let cons = consumer_signature(module, uses_of, info.out);
    let splat = if ins.len() == 2 && !self_rep {
        if use_cnt.get(&ins[1]).copied().unwrap_or(0) >= 2 {
            Some((1u8, ins[1]))
        } else if use_cnt.get(&ins[0]).copied().unwrap_or(0) >= 2 {
            Some((0u8, ins[0]))
        } else {
            None
        }
    } else {
        None
    };
    (info.op, info.elem, self_rep, cons, splat)
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal isomorphic bucket packer"
)]
fn pack_iso_bucket(
    module: &ZirModule,
    rid: RegionId,
    cfg: &SlpConfig,
    max_lanes: usize,
    items: &mut [(u32, NodeId)],
    eligible: &EligibleMap,
    node_depth: &FastHashMap<NodeId, u32>,
    claimed: &mut FastHashSet<NodeId>,
    out_cands: &mut Vec<CandPack>,
) {
    items.sort_unstable();
    let avail: Vec<NodeId> = items
        .iter()
        .filter_map(|&(_, n)| (!claimed.contains(&n)).then_some(n))
        .collect();
    let mut pos = 0usize;
    while pos + 1 < avail.len() {
        if claimed.contains(&avail[pos]) {
            pos += 1;
            continue;
        }
        let pack4 = if max_lanes >= 4 && pos + 4 <= avail.len() {
            try_build_pack(
                module,
                rid,
                cfg,
                &avail[pos..pos + 4],
                eligible,
                node_depth,
                claimed,
            )
        } else {
            None
        };
        let pack = pack4.or_else(|| {
            try_build_pack(
                module,
                rid,
                cfg,
                &avail[pos..pos + 2],
                eligible,
                node_depth,
                claimed,
            )
        });
        if let Some(p) = pack {
            let w = p.lanes;
            claimed.extend(p.nodes.iter().copied());
            grow_bottom_up(
                module, rid, cfg, &p, eligible, node_depth, claimed, out_cands,
            );
            out_cands.push(p);
            pos += w;
        } else {
            pos += 1;
        }
    }
}

/// Groups remaining unclaimed nodes by isomorphic consumer + splat signature and grows trees.
#[expect(
    clippy::too_many_arguments,
    reason = "internal isomorphic bucket packer"
)]
pub(super) fn pack_isomorphic_remaining(
    module: &ZirModule,
    rid: RegionId,
    cfg: &SlpConfig,
    reg_nodes: &[NodeId],
    eligible: &EligibleMap,
    node_depth: &FastHashMap<NodeId, u32>,
    uses_of: &UseMap,
    use_cnt: &FastHashMap<ValueId, u32>,
    claimed: &mut FastHashSet<NodeId>,
    out_cands: &mut Vec<CandPack>,
) {
    let mut buckets: FastHashMap<IsoKey, Vec<(u32, NodeId)>> = FastHashMap::default();
    let mut bucket_max_d: FastHashMap<IsoKey, u32> = FastHashMap::default();
    for &nid in reg_nodes {
        if claimed.contains(&nid) {
            continue;
        }
        let Some(&info) = eligible.get(&nid) else {
            continue;
        };
        let key = iso_key_for(module, nid, info, uses_of, use_cnt);
        buckets.entry(key).or_default().push((info.depth, nid));
        let md = bucket_max_d.entry(key).or_insert(0);
        *md = (*md).max(info.depth);
    }
    let mut keys: Vec<(Reverse<usize>, Reverse<u32>, IsoKey)> = bucket_max_d
        .into_iter()
        .map(|(k, md)| {
            let max_w = cfg.target.lanes_for(k.1).min(MAX_SLP_LANES);
            let cnt = buckets.get(&k).map_or(0, Vec::len);
            let target_w = if max_w >= 4 && cnt >= 4 { 4 } else { 2 };
            (Reverse(target_w), Reverse(md), k)
        })
        .collect();
    keys.sort_unstable();
    for (_, _, key) in keys {
        if let Some(items) = buckets.get_mut(&key) {
            let max_lanes = cfg.target.lanes_for(key.1).min(MAX_SLP_LANES);
            pack_iso_bucket(
                module, rid, cfg, max_lanes, items, eligible, node_depth, claimed, out_cands,
            );
        }
    }
}
