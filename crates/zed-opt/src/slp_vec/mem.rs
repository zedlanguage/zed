//! Consecutive `FlatF64`/`FlatI64` vector load/store pack discovery (`O(V + E)`).
//!
//! Recognizes adjacent 2-lane and 4-lane `PrimOp::ArrayGet` groups and linear
//! 2-step or 4-step `PrimOp::ArraySet` chains at consecutive indices (`k..k+w`,
//! `base + k..base + k + w`, or `row + (k + c)`) while strictly excluding
//! `@cryptosafe` regions and `#secret`-tainted values.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ConstVal, NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::vectorize::SimdElemKind;

#[cfg(test)]
pub(super) use super::affinity::aggregate_lane_source;
pub(super) use super::affinity::{
    PackInputMatch, lanes_share_aggregate, match_producer_pack, producer_affinity_key,
};
use super::analyze::{CandPack, PlanAcc};
use super::{MAX_SLP_LANES, SlpConfig, SlpOp};

const MAX_IDX_HOPS: usize = 4;

/// Canonical base of an array index expression (`Const`, `base + off`, or `a + b + off`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum IndexBase {
    Const,
    Rel(ValueId),
    Sum(ValueId, ValueId),
}

type LoadBucketKey = (ValueId, IndexBase, SimdElemKind);
type LoadItem = (i64, u32, NodeId, ValueId);
type LoadBucketMap = FastHashMap<LoadBucketKey, Vec<LoadItem>>;

fn const_i64_of(module: &ZirModule, vid: ValueId) -> Option<i64> {
    if let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(vid).map(|v| v.origin)
        && let Some(NodeKind::Const(cid)) = module.nodes.get(node).map(|n| n.kind)
        && let Some(ConstVal::Int(i)) = module.const_val(cid)
    {
        return i.to_i64();
    }
    None
}

fn peel_const_offset(module: &ZirModule, mut vid: ValueId) -> (ValueId, i64) {
    let mut off = 0i64;
    for _ in 0..MAX_IDX_HOPS {
        let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(vid).map(|v| v.origin)
        else {
            break;
        };
        let (Some(kind), Some(&[a, b])) = (
            module.nodes.get(node).map(|n| n.kind),
            module.node_inputs(node),
        ) else {
            break;
        };
        match kind {
            NodeKind::Prim(PrimOp::Add) => {
                if let Some(k) = const_i64_of(module, b)
                    && let Some(next_off) = off.checked_add(k)
                {
                    vid = a;
                    off = next_off;
                    continue;
                }
                if let Some(k) = const_i64_of(module, a)
                    && let Some(next_off) = off.checked_add(k)
                {
                    vid = b;
                    off = next_off;
                    continue;
                }
            }
            NodeKind::Prim(PrimOp::Sub) => {
                if let Some(k) = const_i64_of(module, b)
                    && let Some(next_off) = off.checked_sub(k)
                {
                    vid = a;
                    off = next_off;
                    continue;
                }
            }
            _ => {}
        }
        break;
    }
    (vid, off)
}

/// Decomposes an index `ValueId` into `(base, offset)` in bounded `O(1)`.
pub(super) fn classify_index(module: &ZirModule, vid: ValueId) -> (IndexBase, i64) {
    let (base_v, off) = peel_const_offset(module, vid);
    if let Some(k) = const_i64_of(module, base_v)
        && let Some(total) = k.checked_add(off)
    {
        return (IndexBase::Const, total);
    }
    if let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(base_v).map(|v| v.origin)
        && matches!(
            module.nodes.get(node).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::Add))
        )
        && let Some(&[a, b]) = module.node_inputs(node)
    {
        let (ba, oa) = peel_const_offset(module, a);
        let (bb, ob) = peel_const_offset(module, b);
        if let Some(total) = off.checked_add(oa).and_then(|s| s.checked_add(ob)) {
            let (lo, hi) = if ba <= bb { (ba, bb) } else { (bb, ba) };
            return (IndexBase::Sum(lo, hi), total);
        }
    }
    (IndexBase::Rel(base_v), off)
}

fn flat_elem_of(ty: &ZirType) -> Option<SimdElemKind> {
    match ty {
        ZirType::F64 => Some(SimdElemKind::F64),
        ZirType::F32 => Some(SimdElemKind::F32),
        ZirType::Int => Some(SimdElemKind::I64),
        _ => None,
    }
}

fn mem_target_max_lanes(cfg: &SlpConfig, elem: SimdElemKind) -> usize {
    if elem == SimdElemKind::F64 && !cfg.target.supports_f64 {
        return 0;
    }
    cfg.target.lanes_for(elem).min(MAX_SLP_LANES)
}

/// Collects consecutive 2-lane and 4-lane `FlatF64`/`FlatI64` `ArrayGet` packs in `rid`.
#[expect(
    clippy::too_many_arguments,
    reason = "internal memory candidate collector"
)]
pub(super) fn collect_vec_load_cands(
    module: &ZirModule,
    reg: &zed_zir::Region,
    depths: &[u32],
    cfg: &SlpConfig,
    reg_crypto: bool,
    secret: &FastHashSet<ValueId>,
    non_affine: &FastHashSet<NodeId>,
    acc: &mut PlanAcc,
) -> Vec<CandPack> {
    let mut buckets: LoadBucketMap = FastHashMap::default();
    let mut keys: Vec<LoadBucketKey> = Vec::new();
    for (idx, &nid) in reg.nodes.iter().enumerate() {
        let Some(NodeKind::Prim(PrimOp::ArrayGet)) = module.nodes.get(nid).map(|n| n.kind) else {
            continue;
        };
        let (Some(&[out_vid]), Some(&[arr_vid, idx_vid])) =
            (module.node_outputs(nid), module.node_inputs(nid))
        else {
            continue;
        };
        let Some(fact) = module.edge_fact(out_vid) else {
            continue;
        };
        let Some(elem) = flat_elem_of(&fact.ty) else {
            continue;
        };
        if non_affine.contains(&nid) || fact.purity == Purity::Impure {
            acc.skipped_nodes += 1;
            continue;
        }
        let is_sec =
            secret.contains(&out_vid) || secret.contains(&arr_vid) || secret.contains(&idx_vid);
        if reg_crypto || is_sec {
            acc.rejected_cryptosafe += 1;
            acc.skipped_nodes += 1;
            continue;
        }
        if mem_target_max_lanes(cfg, elem) < 2 {
            acc.skipped_nodes += 1;
            continue;
        }
        let (base, off) = classify_index(module, idx_vid);
        if base == IndexBase::Const && off < 0 {
            continue;
        }
        let key = (arr_vid, base, elem);
        buckets
            .entry(key)
            .or_insert_with(|| {
                keys.push(key);
                Vec::new()
            })
            .push((off, depths[idx], nid, out_vid));
    }
    pack_consecutive_loads(cfg, keys, &mut buckets)
}

fn try_take_run(
    items: &[LoadItem],
    used: &mut [bool],
    start: usize,
    width: usize,
) -> Option<[usize; 4]> {
    let base_off = items[start].0;
    let mut picks = [0usize; 4];
    picks[0] = start;
    let mut found = 1usize;
    let mut j = start + 1;
    while j < items.len() && found < width {
        let want = base_off.checked_add(found as i64)?;
        if items[j].0 > want {
            return None;
        }
        if !used[j] && items[j].0 == want {
            picks[found] = j;
            found += 1;
        }
        j += 1;
    }
    if found == width {
        for &idx in &picks[..width] {
            used[idx] = true;
        }
        Some(picks)
    } else {
        None
    }
}

fn pack_consecutive_loads(
    cfg: &SlpConfig,
    mut keys: Vec<LoadBucketKey>,
    buckets: &mut LoadBucketMap,
) -> Vec<CandPack> {
    keys.sort_unstable();
    let mut cands = Vec::new();
    for key in keys {
        let max_lanes = mem_target_max_lanes(cfg, key.2);
        let Some(items) = buckets.get_mut(&key) else {
            continue;
        };
        items.sort_unstable_by_key(|&(off, _, nid, _)| (off, nid));
        let mut used = vec![false; items.len()];
        for i in 0..items.len() {
            if used[i] {
                continue;
            }
            let picked = if max_lanes >= 4 {
                try_take_run(items, &mut used, i, 4)
                    .map(|p| (4usize, p))
                    .or_else(|| try_take_run(items, &mut used, i, 2).map(|p| (2usize, p)))
            } else {
                try_take_run(items, &mut used, i, 2).map(|p| (2usize, p))
            };
            if let Some((w, idxs)) = picked {
                let mut depth = 0u32;
                let mut nodes = Vec::with_capacity(w);
                let mut outputs = Vec::with_capacity(w);
                for &k in &idxs[..w] {
                    depth = depth.max(items[k].1);
                    nodes.push(items[k].2);
                    outputs.push(items[k].3);
                }
                cands.push(CandPack {
                    topo_depth: depth,
                    op: SlpOp::VecLoad,
                    elem: key.2,
                    lanes: w,
                    nodes,
                    outputs,
                });
            }
        }
    }
    cands
}

fn count_region_uses(module: &ZirModule, reg: &zed_zir::Region) -> FastHashMap<ValueId, usize> {
    let mut uses: FastHashMap<ValueId, usize> = FastHashMap::default();
    for &rv in &reg.results {
        *uses.entry(rv).or_insert(0) += 2;
    }
    let mut work = Vec::new();
    for &nid in &reg.nodes {
        for &iv in module.node_inputs(nid).unwrap_or(&[]) {
            *uses.entry(iv).or_insert(0) += 1;
        }
        visit_nested_uses(module, nid, &mut work, |iv| {
            *uses.entry(iv).or_insert(0) += 1;
        });
    }
    uses
}

struct StoreStep {
    node: NodeId,
    arr_in: ValueId,
    idx: ValueId,
    val: ValueId,
    arr_out: ValueId,
    elem: SimdElemKind,
    base: IndexBase,
    off: i64,
}

fn decode_store_step(module: &ZirModule, nid: NodeId) -> Option<StoreStep> {
    if !matches!(
        module.nodes.get(nid).map(|x| x.kind),
        Some(NodeKind::Prim(PrimOp::ArraySet))
    ) {
        return None;
    }
    let (Some(&[arr_in, idx, val]), Some(&[arr_out])) =
        (module.node_inputs(nid), module.node_outputs(nid))
    else {
        return None;
    };
    let elem = module.edge_fact(val).and_then(|f| flat_elem_of(&f.ty))?;
    let (base, off) = classify_index(module, idx);
    Some(StoreStep {
        node: nid,
        arr_in,
        idx,
        val,
        arr_out,
        elem,
        base,
        off,
    })
}

fn match_store_chain(
    module: &ZirModule,
    use_counts: &FastHashMap<ValueId, usize>,
    slice: &[NodeId],
    non_affine: &FastHashSet<NodeId>,
) -> Option<Vec<StoreStep>> {
    let mut steps = Vec::with_capacity(slice.len());
    for &nid in slice {
        if non_affine.contains(&nid) {
            return None;
        }
        steps.push(decode_store_step(module, nid)?);
    }
    let first = steps.first()?;
    if first.base == IndexBase::Const && first.off < 0 {
        return None;
    }
    for k in 1..steps.len() {
        let prev = &steps[k - 1];
        let cur = &steps[k];
        if cur.arr_in != prev.arr_out
            || use_counts.get(&prev.arr_out).copied().unwrap_or(0) != 1
            || cur.elem != first.elem
            || cur.base != first.base
            || cur.off != prev.off.checked_add(1)?
        {
            return None;
        }
    }
    Some(steps)
}

fn chain_has_secret(steps: &[StoreStep], secret: &FastHashSet<ValueId>) -> bool {
    steps.iter().any(|s| {
        secret.contains(&s.arr_in)
            || secret.contains(&s.idx)
            || secret.contains(&s.val)
            || secret.contains(&s.arr_out)
    })
}

/// Collects linear 2-step and 4-step consecutive `FlatF64`/`FlatI64` `ArraySet` packs in `rid`.
#[expect(clippy::too_many_arguments, reason = "internal store chain collector")]
pub(super) fn collect_vec_store_cands(
    module: &ZirModule,
    reg: &zed_zir::Region,
    depths: &[u32],
    cfg: &SlpConfig,
    reg_crypto: bool,
    secret: &FastHashSet<ValueId>,
    non_affine: &FastHashSet<NodeId>,
    acc: &mut PlanAcc,
) -> Vec<CandPack> {
    let use_counts = count_region_uses(module, reg);
    let mut cands = Vec::new();
    let mut i = 0usize;
    while i + 1 < reg.nodes.len() {
        let chain4 = if i + 3 < reg.nodes.len() {
            match_store_chain(module, &use_counts, &reg.nodes[i..i + 4], non_affine)
                .filter(|st| mem_target_max_lanes(cfg, st[0].elem) >= 4)
        } else {
            None
        };
        let chain = chain4.or_else(|| {
            match_store_chain(module, &use_counts, &reg.nodes[i..i + 2], non_affine)
                .filter(|st| mem_target_max_lanes(cfg, st[0].elem) >= 2)
        });
        let Some(steps) = chain else {
            i += 1;
            continue;
        };
        let w = steps.len();
        if reg_crypto || chain_has_secret(&steps, secret) {
            acc.rejected_cryptosafe += w;
            acc.skipped_nodes += w;
            i += w;
            continue;
        }
        cands.push(CandPack {
            topo_depth: depths[i + w - 1],
            op: SlpOp::VecStore,
            elem: steps[0].elem,
            lanes: w,
            nodes: steps.iter().map(|s| s.node).collect(),
            outputs: steps.iter().map(|s| s.arr_out).collect(),
        });
        i += w;
    }
    cands
}

pub(super) fn visit_nested_uses(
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
