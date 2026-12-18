//! Strictly iterative, bounded `O(V + E)` pure scalar sub-DAG extraction,
//! lowering, and in-place splicing inside `Theta` loop bodies and `Gamma`
//! branch regions.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, NodeId, NodeKind, PrimOp, Region, RegionId, ValueId, ZirModule, ZirType};

use super::super::extract::ExtractedDag;
use super::lower::{ScalarTy, checked_scalar_ty, classify_pure_ac_op, eval_const_int_prim};

/// Bounds for pure scalar sub-DAG extraction inside `Theta`/`Gamma` regions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SubdagConfig {
    /// Maximum nested regions visited per function (including the body region).
    pub max_regions_per_func: usize,
    /// Maximum pure sub-DAG roots extracted per region.
    pub max_subdags_per_region: usize,
    /// Maximum ZIR nodes included in a single extracted sub-DAG.
    pub max_subdag_nodes: usize,
    /// Minimum pure scalar `Prim` operations required to consider a sub-DAG.
    pub min_prim_ops: usize,
}

impl Default for SubdagConfig {
    fn default() -> Self {
        Self {
            max_regions_per_func: 64,
            max_subdags_per_region: 16,
            max_subdag_nodes: 128,
            min_prim_ops: 2,
        }
    }
}

/// A maximal pure, statically typed scalar sub-DAG located inside a single ZIR region.
#[derive(Clone, Debug)]
pub struct PureSubdag {
    /// Owning region (`FuncBody`, `ThetaBody`, or `GammaBranch`).
    pub region: RegionId,
    /// Defining ZIR node of `root_value` inside `region`.
    pub root_node: NodeId,
    /// Output ZIR value produced by `root_node`.
    pub root_value: ValueId,
    /// Concrete scalar ZIR type of `root_value`.
    pub root_type: ZirType,
    /// Topologically ordered eligible nodes belonging to this sub-DAG.
    pub node_ids: Vec<NodeId>,
    /// Number of pure scalar `Prim` operations in `node_ids`.
    pub prim_op_count: usize,
    /// External/leaf ZIR values bound to `ENode::Var(0..k)`.
    pub var_values: Vec<ValueId>,
    /// Exact scalar ZIR types for each entry in `var_values`.
    pub var_types: Vec<ZirType>,
}

/// Verified replacement for one [`PureSubdag`] to splice back into a [`ZirModule`].
#[derive(Clone, Debug)]
pub struct SubdagReplacement<'a> {
    /// Owning region.
    pub region: RegionId,
    /// Original root ZIR node to replace in `region.nodes`.
    pub root_node: NodeId,
    /// Original root ZIR value to substitute.
    pub root_value: ValueId,
    /// Concrete scalar type of `root_value`.
    pub root_type: ZirType,
    /// Leaf ZIR values corresponding to `ENode::Var(0..k)`.
    pub var_values: Vec<ValueId>,
    /// Concrete scalar types corresponding to `var_values`.
    pub var_types: Vec<ZirType>,
    /// Extracted and verified e-graph DAG.
    pub extracted: &'a ExtractedDag,
    /// Source span for emitted nodes.
    pub span: Span,
}

/// Iteratively collects `root_region` and nested `Theta`/`Gamma` regions up to `max_regions`.
#[must_use]
pub fn collect_nested_regions(
    module: &ZirModule,
    root_region: RegionId,
    max_regions: usize,
) -> Vec<RegionId> {
    if max_regions == 0 {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut seen = FastHashSet::default();
    let mut queue = std::collections::VecDeque::new();
    seen.insert(root_region);
    queue.push_back(root_region);
    while let Some(rid) = queue.pop_front() {
        if out.len() >= max_regions {
            break;
        }
        out.push(rid);
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Theta { body } => {
                    if seen.insert(body) {
                        queue.push_back(body);
                    }
                }
                NodeKind::Gamma { branches } => {
                    let start = branches.start as usize;
                    let end = start.saturating_add(branches.len as usize);
                    if let Some(slice) = module.region_pool.get(start..end) {
                        for &br in slice {
                            if seen.insert(br) {
                                queue.push_back(br);
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    }
    out
}

struct RegionScan {
    node_pos: FastHashMap<NodeId, usize>,
    val_def: FastHashMap<ValueId, NodeId>,
    eligible_const: FastHashSet<NodeId>,
    const_eval_prim: FastHashSet<NodeId>,
    eligible_prim: FastHashSet<NodeId>,
    total_uses: FastHashMap<ValueId, u32>,
    eligible_prim_uses: FastHashMap<ValueId, u32>,
}

fn is_eligible_const_val(cv: &ConstVal, ty: ScalarTy) -> bool {
    matches!(
        (cv, ty),
        (ConstVal::Int(_), ScalarTy::Int)
            | (ConstVal::Rat(_), ScalarTy::Rat)
            | (ConstVal::F64(_), ScalarTy::F64)
            | (ConstVal::F32(_), ScalarTy::F32)
            | (ConstVal::Bool(_), ScalarTy::Bool)
    )
}

fn is_supported_scalar_prim(
    op: PrimOp,
    in_tys: &[ScalarTy],
    out_ty: ScalarTy,
    rhs_const: Option<&Int>,
) -> bool {
    let Some(&first) = in_tys.first() else {
        return false;
    };
    if !in_tys.iter().all(|&t| t == first) {
        return false;
    }
    if in_tys.len() == 2 && classify_pure_ac_op(op, first, first, out_ty).is_some() {
        return true;
    }
    match first {
        ScalarTy::F64 | ScalarTy::F32 => {
            out_ty == first
                && matches!(
                    (op, in_tys.len()),
                    (PrimOp::Add | PrimOp::Sub | PrimOp::Mul | PrimOp::Div, 2)
                        | (PrimOp::Neg | PrimOp::Abs, 1)
                )
        }
        ScalarTy::Bool => {
            out_ty == ScalarTy::Bool
                && matches!(
                    (op, in_tys.len()),
                    (PrimOp::Not, 1) | (PrimOp::Eq | PrimOp::Ne, 2)
                )
        }
        ScalarTy::Int => {
            let small_ok = rhs_const
                .and_then(Int::to_i64)
                .is_some_and(|n| (0..=64).contains(&n));
            match (op, in_tys.len(), out_ty) {
                (PrimOp::Neg | PrimOp::Abs | PrimOp::BitNot, 1, ScalarTy::Int)
                | (PrimOp::Sub, 2, ScalarTy::Int)
                | (
                    PrimOp::Eq | PrimOp::Ne | PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge,
                    2,
                    ScalarTy::Bool,
                ) => true,
                (PrimOp::Div, 2, ScalarTy::Int) => rhs_const.is_some_and(|k| !k.is_zero()),
                (PrimOp::Mod, 2, ScalarTy::Int) => rhs_const.is_some_and(Int::is_positive),
                (PrimOp::Shr, 2, ScalarTy::Int) => rhs_const.is_some_and(|k| *k >= Int::zero()),
                (PrimOp::Shl | PrimOp::Pow, 2, ScalarTy::Int) => small_ok,
                _ => false,
            }
        }
        ScalarTy::Rat => false,
    }
}

fn scan_region_eligibility(module: &ZirModule, region: &Region) -> RegionScan {
    let mut scan = RegionScan {
        node_pos: FastHashMap::default(),
        val_def: FastHashMap::default(),
        eligible_const: FastHashSet::default(),
        const_eval_prim: FastHashSet::default(),
        eligible_prim: FastHashSet::default(),
        total_uses: FastHashMap::default(),
        eligible_prim_uses: FastHashMap::default(),
    };
    let mut const_ints: FastHashMap<ValueId, Int> = FastHashMap::default();
    for (pos, &nid) in region.nodes.iter().enumerate() {
        scan.node_pos.insert(nid, pos);
        let Some(node) = module.nodes.get(nid) else {
            continue;
        };
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        for &iv in ins {
            *scan.total_uses.entry(iv).or_insert(0) += 1;
        }
        let outs = module.node_outputs(nid).unwrap_or(&[]);
        if outs.len() != 1 {
            continue;
        }
        let out_vid = outs[0];
        scan.val_def.insert(out_vid, nid);
        let Ok(out_ty) = checked_scalar_ty(module, out_vid) else {
            continue;
        };
        match node.kind {
            NodeKind::Const(cid) => {
                if let Some(cv) = module.consts.get(cid)
                    && is_eligible_const_val(cv, out_ty)
                {
                    if let ConstVal::Int(n) = cv {
                        const_ints.insert(out_vid, n.clone());
                    }
                    scan.eligible_const.insert(nid);
                }
            }
            NodeKind::Prim(op) => {
                let mut in_tys = Vec::with_capacity(ins.len());
                let mut all_ok = !ins.is_empty();
                for &iv in ins {
                    match checked_scalar_ty(module, iv) {
                        Ok(t) => in_tys.push(t),
                        Err(_) => {
                            all_ok = false;
                            break;
                        }
                    }
                }
                let rhs_const = ins.get(1).and_then(|iv| const_ints.get(iv));
                if all_ok && is_supported_scalar_prim(op, &in_tys, out_ty, rhs_const) {
                    if out_ty == ScalarTy::Int
                        && let Some(val) = eval_const_int_prim(op, ins, &const_ints)
                    {
                        const_ints.insert(out_vid, val);
                        scan.const_eval_prim.insert(nid);
                    }
                    scan.eligible_prim.insert(nid);
                    for &iv in ins {
                        *scan.eligible_prim_uses.entry(iv).or_insert(0) += 1;
                    }
                }
            }
            _ => {}
        }
    }
    for &rv in &region.results {
        *scan.total_uses.entry(rv).or_insert(0) += 1;
    }
    scan
}

/// Extracts maximal pure scalar sub-DAGs in `region_id` bounded by `cfg`.
#[must_use]
pub fn extract_pure_subdags_in_region(
    module: &ZirModule,
    region_id: RegionId,
    cfg: SubdagConfig,
) -> Vec<PureSubdag> {
    let Some(region) = module.regions.get(region_id) else {
        return Vec::new();
    };
    let scan = scan_region_eligibility(module, region);
    let mut subdags = Vec::new();
    for &nid in &region.nodes {
        if subdags.len() >= cfg.max_subdags_per_region {
            break;
        }
        if !scan.eligible_prim.contains(&nid) {
            continue;
        }
        let out_vid = module.node_outputs(nid).unwrap_or(&[])[0];
        let tot = scan.total_uses.get(&out_vid).copied().unwrap_or(0);
        let ep = scan.eligible_prim_uses.get(&out_vid).copied().unwrap_or(0);
        if tot == 1 && ep == 1 {
            continue;
        }
        if let Some(sd) = build_subdag_from_root(module, region_id, nid, out_vid, &scan, cfg) {
            subdags.push(sd);
        }
    }
    subdags
}

fn build_subdag_from_root(
    module: &ZirModule,
    region: RegionId,
    root_node: NodeId,
    root_value: ValueId,
    scan: &RegionScan,
    cfg: SubdagConfig,
) -> Option<PureSubdag> {
    let mut visited = FastHashSet::default();
    let mut node_ids = Vec::new();
    let mut var_seen = FastHashSet::default();
    let mut var_values = Vec::new();
    let mut stack = vec![root_node];
    let mut prim_op_count = 0usize;

    while let Some(cur) = stack.pop() {
        if !visited.insert(cur) {
            continue;
        }
        node_ids.push(cur);
        if scan.eligible_prim.contains(&cur) {
            prim_op_count += 1;
        }
        let ins = module.node_inputs(cur).unwrap_or(&[]);
        for &iv in ins {
            let single_use = scan.total_uses.get(&iv).copied().unwrap_or(0) <= 1;
            let def_eligible = scan.val_def.get(&iv).copied().filter(|dn| {
                ((scan.eligible_prim.contains(dn) && single_use)
                    || scan.eligible_const.contains(dn)
                    || scan.const_eval_prim.contains(dn))
                    && (visited.contains(dn)
                        || visited.len().saturating_add(stack.len()) < cfg.max_subdag_nodes)
            });
            if let Some(dn) = def_eligible {
                if !visited.contains(&dn) {
                    stack.push(dn);
                }
            } else if var_seen.insert(iv) {
                var_values.push(iv);
            }
        }
    }
    if prim_op_count < cfg.min_prim_ops {
        return None;
    }
    node_ids.sort_by_key(|nid| scan.node_pos.get(nid).copied().unwrap_or(usize::MAX));
    let root_type = module.edge_facts.get(root_value.0 as usize)?.ty.clone();
    let mut var_types = Vec::with_capacity(var_values.len());
    for &vv in &var_values {
        var_types.push(module.edge_facts.get(vv.0 as usize)?.ty.clone());
    }
    Some(PureSubdag {
        region,
        root_node,
        root_value,
        root_type,
        node_ids,
        prim_op_count,
        var_values,
        var_types,
    })
}

#[cfg(test)]
#[path = "subdag_const_tests.rs"]
mod tests;
