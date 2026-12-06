//! Strictly iterative `O(V + E)` DDG CSR builder, Kahn antichain leveler,
//! HEFT upward priority ranker, and proof-unlock set indexing.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_zir::{CostHint, NodeId, NodeKind, ValueId, ValueOrigin, ZirModule, ZirType};

use super::model::PlacementConfig;
use crate::proof_catalog::DdgUnlockReport;

pub(super) struct DdgCsr {
    pub(super) offsets: Vec<usize>,
    pub(super) succs: Vec<usize>,
    pub(super) in_deg: Vec<u32>,
}

pub(super) fn build_ddg_csr(module: &ZirModule) -> DdgCsr {
    let n = module.ddg_ranks.len();
    let mut val_to_idx: FastHashMap<ValueId, usize> = FastHashMap::default();
    val_to_idx.reserve(n);
    for (idx, r) in module.ddg_ranks.iter().enumerate() {
        val_to_idx.insert(r.value, idx);
    }
    let mut out_deg = vec![0usize; n];
    let mut in_deg = vec![0u32; n];
    for (idx, r) in module.ddg_ranks.iter().enumerate() {
        if let Some(src) = r.source
            && let Some(&src_idx) = val_to_idx.get(&src)
        {
            out_deg[src_idx] += 1;
            in_deg[idx] += 1;
        }
    }
    let mut offsets = Vec::with_capacity(n + 1);
    let mut acc = 0usize;
    offsets.push(0);
    for &deg in &out_deg {
        acc += deg;
        offsets.push(acc);
    }
    let mut cursor = offsets[..n].to_vec();
    let mut succs = vec![0usize; acc];
    for (idx, r) in module.ddg_ranks.iter().enumerate() {
        if let Some(src) = r.source
            && let Some(&src_idx) = val_to_idx.get(&src)
        {
            succs[cursor[src_idx]] = idx;
            cursor[src_idx] += 1;
        }
    }
    DdgCsr {
        offsets,
        succs,
        in_deg,
    }
}

fn estimate_work_and_transfer(
    module: &ZirModule,
    val: ValueId,
    config: &PlacementConfig,
) -> (u64, u64) {
    if let Some(&(w, b)) = config.work_overrides.get(&val) {
        return (w.max(1), b);
    }
    let Some(fact) = module.edge_fact(val) else {
        return (1, 8);
    };
    let base_bytes = default_transfer_bytes(&fact.ty);
    match fact.cost {
        CostHint::Unknown => (4, base_bytes),
        CostHint::Constant(steps) => (steps.max(1), base_bytes),
        CostHint::Linear => (64, base_bytes.max(4096)),
        CostHint::LinearLog => (192, base_bytes.max(8192)),
        CostHint::Bounded { work, alloc_bytes } => (work.max(1), alloc_bytes.max(8)),
        CostHint::WorkSpan {
            work_lb,
            work_ub,
            alloc_bytes_ub,
            ..
        } => (work_lb.max(work_ub / 2).max(1), alloc_bytes_ub.max(8)),
    }
}

fn default_transfer_bytes(ty: &ZirType) -> u64 {
    match ty {
        ZirType::Unit | ZirType::Bool | ZirType::F32 | ZirType::Atom(_) | ZirType::State(_) => 8,
        ZirType::Int | ZirType::F64 | ZirType::Unknown => 16,
        ZirType::Rat | ZirType::Str | ZirType::Bytes | ZirType::Range(_) => 256,
        ZirType::Array(_) | ZirType::Map(_, _) | ZirType::Set(_) => 4096,
        ZirType::Tuple(elems) => (elems.len() as u64).saturating_mul(16).max(16),
        ZirType::Record(fields) => (fields.len() as u64).saturating_mul(16).max(16),
        ZirType::Function { .. } | ZirType::Union(_) => 32,
    }
}

/// Returns `Some(full_scan)` iff `val` is produced by a [`NodeKind::ParBool`] node.
pub(super) fn value_is_par_bool(module: &ZirModule, val: ValueId) -> Option<bool> {
    let vdef = module.values.get(val)?;
    let ValueOrigin::NodeOutput { node, .. } = vdef.origin else {
        return None;
    };
    match module.nodes.get(node)?.kind {
        NodeKind::ParBool { full_scan, .. } => Some(full_scan),
        _ => None,
    }
}

pub(super) fn type_uses_f64(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::F64 => return true,
            ZirType::Array(inner) | ZirType::Set(inner) | ZirType::Range(inner) => {
                stack.push(inner);
            }
            ZirType::Map(k, v) => {
                stack.push(k);
                stack.push(v);
            }
            ZirType::Tuple(elems) | ZirType::Union(elems) => stack.extend(elems.iter()),
            ZirType::Record(fields) => stack.extend(fields.iter().map(|(_, t)| t)),
            ZirType::Function { params, results } => {
                stack.extend(params.iter());
                stack.extend(results.iter());
            }
            _ => {}
        }
    }
    false
}

pub(super) struct NodeMetrics {
    pub(super) topo_order: Vec<usize>,
    pub(super) levels: Vec<u32>,
    pub(super) max_level: u32,
    pub(super) secret: Vec<bool>,
    pub(super) work_us: Vec<u64>,
    pub(super) transfer_bytes: Vec<u64>,
    pub(super) upward_rank: Vec<u64>,
    pub(super) critical_path_us: u64,
}

pub(super) fn compute_antichains_and_ranks(
    module: &ZirModule,
    csr: &DdgCsr,
    config: &PlacementConfig,
) -> NodeMetrics {
    let n = module.ddg_ranks.len();
    let mut in_deg = csr.in_deg.clone();
    let mut topo_order = Vec::with_capacity(n);
    let mut levels = vec![0u32; n];
    let mut secret = vec![false; n];
    let mut work_us = vec![0u64; n];
    let mut transfer_bytes = vec![0u64; n];
    for (idx, r) in module.ddg_ranks.iter().enumerate() {
        if in_deg[idx] == 0 {
            topo_order.push(idx);
        }
        let (w, b) = estimate_work_and_transfer(module, r.value, config);
        work_us[idx] = w;
        transfer_bytes[idx] = b;
        secret[idx] = config.cryptosafe_mode
            || config.secret_values.contains(&r.value)
            || value_is_par_bool(module, r.value) == Some(true);
    }

    let mut head = 0usize;
    let mut max_level = 0u32;
    while head < topo_order.len() {
        let u = topo_order[head];
        head += 1;
        let next_lvl = levels[u].saturating_add(1);
        for &v in &csr.succs[csr.offsets[u]..csr.offsets[u + 1]] {
            if next_lvl > levels[v] {
                levels[v] = next_lvl;
                max_level = max_level.max(next_lvl);
            }
            secret[v] |= secret[u];
            in_deg[v] -= 1;
            if in_deg[v] == 0 {
                topo_order.push(v);
            }
        }
    }

    let mut upward_rank = vec![0u64; n];
    let mut critical_path_us = 0u64;
    for &u in topo_order.iter().rev() {
        let mut max_succ = 0u64;
        for &v in &csr.succs[csr.offsets[u]..csr.offsets[u + 1]] {
            let comm = (transfer_bytes[u] / 16_384).min(16);
            max_succ = max_succ.max(upward_rank[v].saturating_add(comm));
        }
        upward_rank[u] = work_us[u].saturating_add(max_succ);
        critical_path_us = critical_path_us.max(upward_rank[u]);
    }
    NodeMetrics {
        topo_order,
        levels,
        max_level,
        secret,
        work_us,
        transfer_bytes,
        upward_rank,
        critical_path_us,
    }
}

pub(super) struct UnlockSets {
    pub(super) vectorizable: FastHashSet<ValueId>,
    pub(super) hyperplane_by_val: FastHashMap<ValueId, u32>,
    pub(super) non_affine_nodes: FastHashSet<NodeId>,
}

pub(super) fn collect_unlock_sets(module: &ZirModule, unlocks: &DdgUnlockReport) -> UnlockSets {
    let mut vectorizable: FastHashSet<ValueId> = FastHashSet::default();
    vectorizable.reserve(unlocks.vectorizable_values.len());
    for &v in &unlocks.vectorizable_values {
        vectorizable.insert(v);
    }
    let mut hyperplane_by_val: FastHashMap<ValueId, u32> = FastHashMap::default();
    hyperplane_by_val.reserve(unlocks.hyperplane_unlocks.len());
    for hp in &unlocks.hyperplane_unlocks {
        hyperplane_by_val.insert(hp.target_value, hp.schedule_id);
    }
    let mut non_affine_nodes: FastHashSet<NodeId> = FastHashSet::default();
    for r in &module.remaps {
        if r.cert.as_ref().is_some_and(|c| !c.is_affine()) {
            non_affine_nodes.insert(r.node);
        }
    }
    UnlockSets {
        vectorizable,
        hyperplane_by_val,
        non_affine_nodes,
    }
}
