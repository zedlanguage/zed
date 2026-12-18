//! Fail-closed eligibility analysis and profitability sizing for counted
//! `Theta` loop unrolling (`2x`/`4x`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FxHashMap;
use zed_num::Int;
use zed_zir::{
    ConstVal, NodeId, NodeKind, PrimOp, Region, RegionId, ValueId, ValueOrigin, ZirModule,
};

use super::LoopUnrollConfig;

/// Verified counted `Theta` unrolling candidate.
#[derive(Clone, Debug)]
pub(super) struct UnrollCandidate {
    /// Function root region containing `region` (for value-replacement sweep).
    pub(super) func_root: RegionId,
    /// Enclosing region directly owning `theta`.
    pub(super) region: RegionId,
    /// Original counted `Theta` node ID.
    pub(super) theta: NodeId,
    /// Body region of `theta`.
    pub(super) body: RegionId,
    /// Zero-based slot index of the unit-stride induction variable.
    pub(super) iv_slot: usize,
    /// Loop-invariant upper bound value (in `region` / dominating scope).
    pub(super) bound: ValueId,
    /// Unroll factor (`4` for small bodies `<= max_unroll4_nodes`, else `2`).
    pub(super) factor: u8,
}

/// Scans all non-`@cryptosafe` functions in `module` and returns profitable,
/// fail-closed counted `Theta` unroll candidates within the growth budget.
pub(super) fn find_unroll_candidates(
    module: &ZirModule,
    cfg: &LoopUnrollConfig,
) -> (Vec<UnrollCandidate>, usize, usize) {
    let mut candidates = Vec::new();
    let mut inspected = 0usize;
    let mut skipped = 0usize;
    let mut growth_used = 0usize;

    let def_map = build_def_map(module);
    for (fid, fdef) in module.funcs.iter_enumerated() {
        if module.is_cryptosafe_func(fid) {
            continue;
        }
        let mut stack = vec![fdef.body];
        while let Some(rid) = stack.pop() {
            let nodes = module
                .regions
                .get(rid)
                .map_or(&[][..], |r| r.nodes.as_slice());
            for &nid in nodes {
                match module.nodes.get(nid).map(|n| n.kind) {
                    Some(NodeKind::Theta { body }) => {
                        inspected += 1;
                        if let Some(cand) = check_theta(
                            module,
                            &def_map,
                            fdef.body,
                            rid,
                            nid,
                            body,
                            cfg,
                            &mut growth_used,
                        ) {
                            candidates.push(cand);
                        } else {
                            skipped += 1;
                        }
                    }
                    Some(NodeKind::Gamma { branches }) => {
                        stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                    }
                    Some(NodeKind::Lambda { body, .. }) => {
                        stack.push(body);
                    }
                    _ => {}
                }
            }
        }
    }
    (candidates, inspected, skipped)
}

fn build_def_map(module: &ZirModule) -> FxHashMap<ValueId, NodeId> {
    let mut map = FxHashMap::default();
    for raw in 0..module.values.len() {
        if let Ok(u) = u32::try_from(raw) {
            let vid = ValueId::from_u32(u);
            if let Some(vdef) = module.values.get(vid)
                && let ValueOrigin::NodeOutput { node, .. } = vdef.origin
            {
                map.insert(vid, node);
            }
        }
    }
    map
}

#[expect(
    clippy::too_many_arguments,
    reason = "theta eligibility check validates body purity, unit stride, bound invariance, and growth budget"
)]
fn check_theta(
    module: &ZirModule,
    def_map: &FxHashMap<ValueId, NodeId>,
    func_root: RegionId,
    region: RegionId,
    theta: NodeId,
    body: RegionId,
    cfg: &LoopUnrollConfig,
    growth_used: &mut usize,
) -> Option<UnrollCandidate> {
    let body_reg = module.regions.get(body)?;
    let body_nodes = count_region_nodes(module, body, 0)?;
    if body_nodes == 0 || body_nodes > cfg.max_body_nodes {
        return None;
    }
    if !is_pure_non_allocating_region(module, body, 0) {
        return None;
    }
    let theta_ins = module.node_inputs(theta)?;
    let (iv_slot, bound) = match_unit_stride_counted(module, def_map, theta_ins, body_reg)?;
    let factor: u8 = if body_nodes <= cfg.max_unroll4_nodes {
        4
    } else {
        2
    };
    let est_growth = body_nodes
        .saturating_mul(usize::from(factor) + 1)
        .saturating_add(24);
    if growth_used.saturating_add(est_growth) > cfg.max_module_growth_nodes {
        return None;
    }
    *growth_used = growth_used.saturating_add(est_growth);
    Some(UnrollCandidate {
        func_root,
        region,
        theta,
        body,
        iv_slot,
        bound,
        factor,
    })
}

fn count_region_nodes(module: &ZirModule, rid: RegionId, depth: usize) -> Option<usize> {
    if depth > 4 {
        return None;
    }
    let reg = module.regions.get(rid)?;
    let mut total = reg.nodes.len();
    for &nid in &reg.nodes {
        match module.nodes.get(nid).map(|n| n.kind)? {
            NodeKind::Gamma { branches } => {
                for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                    total = total.saturating_add(count_region_nodes(module, br, depth + 1)?);
                }
            }
            NodeKind::Theta { .. }
            | NodeKind::Apply { .. }
            | NodeKind::PortCall { .. }
            | NodeKind::Lambda { .. }
            | NodeKind::ElseHandle { .. }
            | NodeKind::ParBool { .. }
            | NodeKind::ParFork { .. }
            | NodeKind::DagSchedule { .. } => return None,
            _ => {}
        }
    }
    Some(total)
}

fn is_pure_non_allocating_region(module: &ZirModule, rid: RegionId, depth: usize) -> bool {
    if depth > 4 {
        return false;
    }
    let Some(reg) = module.regions.get(rid) else {
        return false;
    };
    for &nid in &reg.nodes {
        match module.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Const(_) | NodeKind::LoadParam { .. }) => {}
            Some(NodeKind::Prim(op)) if is_safe_unroll_prim(op) => {}
            Some(NodeKind::Gamma { branches }) => {
                let brs = module.gamma_branches(branches).unwrap_or(&[]);
                if brs.is_empty()
                    || !brs
                        .iter()
                        .all(|&b| is_pure_non_allocating_region(module, b, depth + 1))
                {
                    return false;
                }
            }
            _ => return false,
        }
    }
    true
}

/// Pure, non-allocating, non-mutating scalar/reduction/read primitives safe for
/// loop unrolling (fail-closed on all heap allocations, mutations, and traps).
const fn is_safe_unroll_prim(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::Add
            | PrimOp::Sub
            | PrimOp::Mul
            | PrimOp::Neg
            | PrimOp::BitAnd
            | PrimOp::BitOr
            | PrimOp::BitXor
            | PrimOp::BitNot
            | PrimOp::Shl
            | PrimOp::Shr
            | PrimOp::Eq
            | PrimOp::Ne
            | PrimOp::Lt
            | PrimOp::Le
            | PrimOp::Gt
            | PrimOp::Ge
            | PrimOp::And
            | PrimOp::Or
            | PrimOp::Not
            | PrimOp::ArrayGet
            | PrimOp::ArrayLen
            | PrimOp::BytesGet
            | PrimOp::BytesLen
            | PrimOp::StrByteAt
            | PrimOp::StrByteLen
            | PrimOp::RecordGet(_)
            | PrimOp::TupleGet(_)
    )
}

fn resolve_param_alias(
    module: &ZirModule,
    def_map: &FxHashMap<ValueId, NodeId>,
    body_reg: &Region,
    val: ValueId,
) -> ValueId {
    if let Some(&nid) = def_map.get(&val)
        && let Some(NodeKind::LoadParam { index }) = module.nodes.get(nid).map(|n| n.kind)
        && let Some(&p) = body_reg.params.get(index as usize)
    {
        return p;
    }
    val
}

fn is_const_one(module: &ZirModule, def_map: &FxHashMap<ValueId, NodeId>, val: ValueId) -> bool {
    let Some(&nid) = def_map.get(&val) else {
        return false;
    };
    let Some(NodeKind::Const(cid)) = module.nodes.get(nid).map(|n| n.kind) else {
        return false;
    };
    matches!(module.const_val(cid), Some(ConstVal::Int(n)) if *n == Int::from(1))
}

fn match_unit_stride_counted(
    module: &ZirModule,
    def_map: &FxHashMap<ValueId, NodeId>,
    theta_ins: &[ValueId],
    body_reg: &Region,
) -> Option<(usize, ValueId)> {
    let pred_val = *body_reg.results.first()?;
    let pred_nid = *def_map.get(&pred_val)?;
    if module.nodes.get(pred_nid)?.kind != NodeKind::Prim(PrimOp::Lt) {
        return None;
    }
    let c_ins = module.node_inputs(pred_nid)?;
    if c_ins.len() != 2 {
        return None;
    }
    let bound = resolve_invariant_bound(module, def_map, theta_ins, body_reg, c_ins[1])?;
    for (slot, &p_iv) in body_reg.params.iter().enumerate() {
        let next_v = *body_reg.results.get(slot + 1)?;
        if next_v != c_ins[0] {
            continue;
        }
        let add_nid = *def_map.get(&next_v)?;
        if module.nodes.get(add_nid)?.kind != NodeKind::Prim(PrimOp::Add) {
            continue;
        }
        let a_ins = module.node_inputs(add_nid)?;
        if a_ins.len() != 2 {
            continue;
        }
        let a0 = resolve_param_alias(module, def_map, body_reg, a_ins[0]);
        let a1 = resolve_param_alias(module, def_map, body_reg, a_ins[1]);
        let unit_step = (a0 == p_iv && is_const_one(module, def_map, a1))
            || (a1 == p_iv && is_const_one(module, def_map, a0));
        if unit_step {
            return Some((slot, bound));
        }
    }
    None
}

fn resolve_invariant_bound(
    module: &ZirModule,
    def_map: &FxHashMap<ValueId, NodeId>,
    theta_ins: &[ValueId],
    body_reg: &Region,
    raw: ValueId,
) -> Option<ValueId> {
    let val = resolve_param_alias(module, def_map, body_reg, raw);
    if let Some(pos) = body_reg.params.iter().position(|&p| p == val) {
        let next = resolve_param_alias(module, def_map, body_reg, *body_reg.results.get(pos + 1)?);
        return (next == val).then(|| theta_ins.get(pos).copied()).flatten();
    }
    // Outer value: must not be defined inside `body_reg`.
    if let Some(&nid) = def_map.get(&val)
        && body_reg.nodes.contains(&nid)
    {
        return None;
    }
    Some(val)
}
