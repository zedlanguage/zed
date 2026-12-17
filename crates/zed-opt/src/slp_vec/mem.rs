//! Consecutive `FlatF64`/`FlatI64` vector load/store pack discovery (`O(V + E)`).
//!
//! Recognizes adjacent `PrimOp::ArrayGet` pairs and linear 2-step `PrimOp::ArraySet`
//! chains at consecutive indices (`k, k + 1` or `base + k, base + k + 1`) while
//! strictly excluding `@cryptosafe` regions and `#secret`-tainted values.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{
    ConstVal, NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::vectorize::SimdElemKind;

use super::analyze::{CandPack, PlanAcc};
use super::{MAX_SLP_LANES, SlpConfig, SlpOp};

/// Canonical base of an array index expression (`Const` or `base + offset`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) enum IndexBase {
    Const,
    Rel(ValueId),
}

type LoadBucketKey = (ValueId, IndexBase, SimdElemKind);
type LoadBucketMap = FastHashMap<LoadBucketKey, Vec<(i64, u32, NodeId, ValueId)>>;

fn const_i64_of(module: &ZirModule, vid: ValueId) -> Option<i64> {
    if let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(vid).map(|v| v.origin)
        && let Some(NodeKind::Const(cid)) = module.nodes.get(node).map(|n| n.kind)
        && let Some(ConstVal::Int(i)) = module.const_val(cid)
    {
        return i.to_i64();
    }
    None
}

/// Decomposes an index `ValueId` into `(base, offset)` in `O(1)`.
pub(super) fn classify_index(module: &ZirModule, vid: ValueId) -> (IndexBase, i64) {
    if let Some(k) = const_i64_of(module, vid) {
        return (IndexBase::Const, k);
    }
    if let Some(ValueOrigin::NodeOutput { node, .. }) = module.values.get(vid).map(|v| v.origin)
        && let Some(kind) = module.nodes.get(node).map(|n| n.kind)
        && let Some(&[a, b]) = module.node_inputs(node)
    {
        match kind {
            NodeKind::Prim(PrimOp::Add) => {
                if let Some(k) = const_i64_of(module, b) {
                    return (IndexBase::Rel(a), k);
                }
                if let Some(k) = const_i64_of(module, a) {
                    return (IndexBase::Rel(b), k);
                }
            }
            NodeKind::Prim(PrimOp::Sub) => {
                if let Some(k) = const_i64_of(module, b)
                    && let Some(neg) = k.checked_neg()
                {
                    return (IndexBase::Rel(a), neg);
                }
            }
            _ => {}
        }
    }
    (IndexBase::Rel(vid), 0)
}

fn flat_elem_of(ty: &ZirType) -> Option<SimdElemKind> {
    match ty {
        ZirType::F64 => Some(SimdElemKind::F64),
        ZirType::Int => Some(SimdElemKind::I64),
        _ => None,
    }
}

fn mem_target_supports(cfg: &SlpConfig, elem: SimdElemKind) -> bool {
    let max_lanes = cfg.target.lanes_for(elem).min(MAX_SLP_LANES);
    !(elem == SimdElemKind::F64 && !cfg.target.supports_f64) && max_lanes >= 2
}

/// Collects consecutive 2-lane `FlatF64`/`FlatI64` `ArrayGet` packs in `rid`.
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
        if !mem_target_supports(cfg, elem) {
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
    pair_consecutive_loads(keys, &mut buckets)
}

fn pair_consecutive_loads(
    mut keys: Vec<LoadBucketKey>,
    buckets: &mut LoadBucketMap,
) -> Vec<CandPack> {
    keys.sort_unstable();
    let mut cands = Vec::new();
    for key in keys {
        if let Some(items) = buckets.get_mut(&key) {
            items.sort_unstable_by_key(|&(off, _, nid, _)| (off, nid));
            let mut i = 0usize;
            while i + 1 < items.len() {
                if items[i + 1].0 == items[i].0.saturating_add(1) {
                    cands.push(CandPack {
                        topo_depth: items[i].1.max(items[i + 1].1),
                        op: SlpOp::VecLoad,
                        elem: key.2,
                        lanes: 2,
                        nodes: vec![items[i].2, items[i + 1].2],
                        outputs: vec![items[i].3, items[i + 1].3],
                    });
                    i += 2;
                } else {
                    i += 1;
                }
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

fn match_store_pair(
    module: &ZirModule,
    use_counts: &FastHashMap<ValueId, usize>,
    n0: NodeId,
    n1: NodeId,
) -> Option<(
    ValueId,
    ValueId,
    ValueId,
    ValueId,
    ValueId,
    ValueId,
    ValueId,
)> {
    let is_set = |n| {
        matches!(
            module.nodes.get(n).map(|x| x.kind),
            Some(NodeKind::Prim(PrimOp::ArraySet))
        )
    };
    if !is_set(n0) || !is_set(n1) {
        return None;
    }
    let (Some(&[arr0, idx0, val0]), Some(&[arr1_in, idx1, val1]), Some(&[arr1]), Some(&[arr2])) = (
        module.node_inputs(n0),
        module.node_inputs(n1),
        module.node_outputs(n0),
        module.node_outputs(n1),
    ) else {
        return None;
    };
    (arr1_in == arr1 && use_counts.get(&arr1).copied().unwrap_or(0) == 1)
        .then_some((arr0, idx0, val0, arr1, idx1, val1, arr2))
}

/// Collects linear 2-step consecutive `FlatF64`/`FlatI64` `ArraySet` packs in `rid`.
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
        let (n0, n1) = (reg.nodes[i], reg.nodes[i + 1]);
        let Some((arr0, idx0, val0, arr1, idx1, val1, arr2)) =
            match_store_pair(module, &use_counts, n0, n1)
        else {
            i += 1;
            continue;
        };
        let (Some(e0), Some(e1)) = (
            module.edge_fact(val0).and_then(|f| flat_elem_of(&f.ty)),
            module.edge_fact(val1).and_then(|f| flat_elem_of(&f.ty)),
        ) else {
            i += 1;
            continue;
        };
        if e0 != e1 || non_affine.contains(&n0) || non_affine.contains(&n1) {
            i += 1;
            continue;
        }
        let any_sec = [arr0, idx0, val0, arr1, idx1, val1, arr2]
            .iter()
            .any(|v| secret.contains(v));
        if reg_crypto || any_sec {
            acc.rejected_cryptosafe += 2;
            acc.skipped_nodes += 2;
            i += 2;
            continue;
        }
        let ((b0, o0), (b1, o1)) = (classify_index(module, idx0), classify_index(module, idx1));
        if b0 == b1
            && !(b0 == IndexBase::Const && o0 < 0)
            && o1 == o0.saturating_add(1)
            && mem_target_supports(cfg, e0)
        {
            cands.push(CandPack {
                topo_depth: depths[i + 1],
                op: SlpOp::VecStore,
                elem: e0,
                lanes: 2,
                nodes: vec![n0, n1],
                outputs: vec![arr1, arr2],
            });
            i += 2;
        } else {
            i += 1;
        }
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
