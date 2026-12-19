//! Cache-friendly 2D and 3D `Theta` loop-nest tiling and interchange planner
//! (`100% #![forbid(unsafe_code)]`, strictly `O(|V| + |E|)`).
//!
//! Analyzes 2D and 3D nested `Theta` loops (dense matrix-multiply, stencil, and
//! batched ML/physics kernels), derives affine `(outer, inner)` element strides
//! across `ArrayGet`/`ArraySet` accesses (including inside `ElseHandle` bodies),
//! and computes L1-cache-resident [`TileFactors`] and [`InterchangeDecision`]
//! while preserving `@cryptosafe`, strict IEEE-754 order, and Perceus RC linearity.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FxHashMap;
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use crate::vectorize::SimdElemKind;
use crate::wave_o8_util::compute_region_preorder_and_crypto;

use super::LoopNestOptConfig;
use super::signs::{
    array_elem_type, const_int_i64, elem_kind_of_type, is_exact_int_carrier, is_float_carrier,
    is_unit_increment_of, peel_load_param,
};
use super::util::{is_additive_acc, region_subtree_is_pure};

/// Target L1d cache working-set budget in bytes for loop tiling (`16 KiB`).
pub const DEFAULT_L1_TILE_BYTES: usize = 16_384;

/// Fail-closed rejection reason produced by [`plan_loop_nest_tile_interchange`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TileRejectReason {
    /// Enclosing function or loop region is tagged `@cryptosafe`.
    CryptosafeRegion,
    /// Loop nest body performs impure calls/ports or unsupported control flow.
    ImpureBody,
    /// Outer or inner `Theta` lacks a unit-stride integer induction variable (`i' = i + 1`).
    NonUnitStrideIv,
    /// Inner loop carries a strict IEEE-754 float reduction without `approx_float`.
    StrictFloatCarriedDep,
    /// Loop-carried array handle aliases multiple live consumers (Perceus `RC > 1` risk).
    PerceusRcAliasing,
    /// Inner loop has no affine array access depending on both outer and inner IVs.
    NoAffineArrayAccess,
}

/// Loop-nest ordering decision for a 2D or 3D nested `Theta`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum InterchangeDecision {
    /// Inner access is already unit-stride (`inner_stride == 1`); tile in place.
    KeepOrder,
    /// Outer access is unit-stride while inner is strided; interchange for contiguous lanes.
    InterchangeOuterInner,
    /// Nest failed closed and remains untouched.
    Rejected(TileRejectReason),
}

/// L1-cache tile edge lengths for a 2D or 3D loop nest.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TileFactors {
    /// Outer loop tile size (`>= 1`).
    pub outer: usize,
    /// Optional middle loop tile size for 3D nests.
    pub mid: Option<usize>,
    /// Inner loop tile size (`>= 1`).
    pub inner: usize,
}

/// Per-nest tiling and interchange plan emitted by [`plan_loop_nest_tile_interchange`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TileInterchangePlan {
    /// Outermost `NodeKind::Theta` in the nest.
    pub outer_theta: NodeId,
    /// Optional middle `NodeKind::Theta` when the nest is 3D.
    pub mid_theta: Option<NodeId>,
    /// Innermost `NodeKind::Theta` in the nest.
    pub inner_theta: NodeId,
    /// Dominant scalar element carrier (`F64`, `F32`, `I64`, `I32`).
    pub elem: SimdElemKind,
    /// Derived affine stride with respect to the outer induction variable.
    pub outer_stride: i64,
    /// Derived affine stride with respect to the inner induction variable.
    pub inner_stride: i64,
    /// Interchange decision or fail-closed rejection reason.
    pub decision: InterchangeDecision,
    /// L1-cache-resident tile dimensions.
    pub tile: TileFactors,
}

/// Computes deterministic L1-cache-friendly [`TileFactors`] for `elem` and nesting depth.
#[must_use]
pub const fn compute_l1_tile_factors(elem: SimdElemKind, is_3d: bool) -> TileFactors {
    let wide_4b = matches!(elem, SimdElemKind::F32 | SimdElemKind::I32);
    let edge = match (is_3d, wide_4b) {
        (true, true) => 32,
        (true, false) => 16,
        (false, true) => 64,
        (false, false) => 32,
    };
    TileFactors {
        outer: edge,
        mid: if is_3d { Some(edge) } else { None },
        inner: edge,
    }
}

/// Plans cache-friendly tiling and outer/inner interchange across all 2D and 3D
/// nested `Theta` loops in `module` in strictly `O(|V| + |E|)` time.
#[must_use]
pub fn plan_loop_nest_tile_interchange(
    module: &ZirModule,
    cfg: &LoopNestOptConfig,
) -> Vec<TileInterchangePlan> {
    let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
    let mut owners = vec![None::<NodeId>; module.regions.len()];
    for &rid in &preorder {
        for &nid in module.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            if let Some(kind) = module.nodes.get(nid).map(|n| n.kind) {
                record_child_owners(module, nid, kind, &mut owners);
            }
        }
    }
    let mut plans = Vec::new();
    for parent_rid in preorder {
        for &nid in module.regions.get(parent_rid).map_or(&[][..], |r| &r.nodes) {
            let Some(NodeKind::Theta { body: ibody }) = module.nodes.get(nid).map(|n| n.kind)
            else {
                continue;
            };
            let ancestors = enclosing_thetas(module, &owners, nid, 2);
            let Some(&(outer_theta, obody)) = ancestors.last() else {
                continue;
            };
            let mid_theta = (ancestors.len() == 2).then_some(ancestors[0].0);
            let is_crypto = in_crypto.get(parent_rid.index()).copied().unwrap_or(false)
                || in_crypto.get(ibody.index()).copied().unwrap_or(false)
                || in_crypto.get(obody.index()).copied().unwrap_or(false);
            plans.push(analyze_nest(
                module,
                cfg,
                (outer_theta, obody),
                mid_theta,
                (nid, ibody),
                is_crypto,
            ));
        }
    }
    plans
}

fn record_child_owners(
    module: &ZirModule,
    nid: NodeId,
    kind: NodeKind,
    owners: &mut [Option<NodeId>],
) {
    let mut set = |r: RegionId| {
        if let Some(slot) = owners.get_mut(r.index()) {
            *slot = Some(nid);
        }
    };
    match kind {
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => set(body),
        NodeKind::Gamma { branches } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                set(br);
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            set(body);
            for a in module.else_arms(arms).unwrap_or(&[]) {
                set(a.handler);
            }
            if let Some(d) = default_arm {
                set(d);
            }
        }
        _ => {}
    }
}

fn enclosing_thetas(
    module: &ZirModule,
    owners: &[Option<NodeId>],
    start: NodeId,
    max_depth: usize,
) -> Vec<(NodeId, RegionId)> {
    let mut out = Vec::with_capacity(max_depth);
    let Some(mut region) = module.nodes.get(start).map(|n| n.region) else {
        return out;
    };
    for _ in 0..module.regions.len() {
        let Some(own) = owners.get(region.index()).copied().flatten() else {
            break;
        };
        let Some(n) = module.nodes.get(own) else {
            break;
        };
        if let NodeKind::Theta { body } = n.kind {
            if out.iter().any(|&(seen, _)| seen == own) {
                break;
            }
            out.push((own, body));
            if out.len() >= max_depth {
                break;
            }
        }
        region = n.region;
    }
    out
}

fn find_unit_iv(module: &ZirModule, body_rid: RegionId) -> Option<ValueId> {
    let breg = module.regions.get(body_rid)?;
    breg.params
        .iter()
        .zip(breg.results.iter().skip(1))
        .find_map(|(&bp, &next_v)| {
            let ok = module
                .edge_fact(bp)
                .is_some_and(|f| is_exact_int_carrier(&f.ty))
                && is_unit_increment_of(module, body_rid, bp, next_v);
            ok.then_some(bp)
        })
}

fn has_strict_float_reduction(
    module: &ZirModule,
    body_rid: RegionId,
    cfg: &LoopNestOptConfig,
) -> bool {
    if cfg.approx_float {
        return false;
    }
    module.regions.get(body_rid).is_some_and(|breg| {
        breg.params
            .iter()
            .zip(breg.results.iter().skip(1))
            .any(|(&bp, &next_v)| {
                peel_load_param(module, next_v) != bp
                    && module
                        .edge_fact(bp)
                        .is_some_and(|f| is_float_carrier(&f.ty))
                    && is_additive_acc(module, body_rid, bp, next_v)
            })
    })
}

fn has_rc_aliasing_array_slot(module: &ZirModule, body_rid: RegionId) -> bool {
    let Some(breg) = module.regions.get(body_rid) else {
        return false;
    };
    for (&bp, &next_v) in breg.params.iter().zip(breg.results.iter().skip(1)) {
        let is_arr = module
            .edge_fact(bp)
            .is_some_and(|f| array_elem_type(&f.ty).is_some());
        if !is_arr || peel_load_param(module, next_v) == bp {
            continue;
        }
        let uses: usize = breg
            .nodes
            .iter()
            .flat_map(|&nid| module.node_inputs(nid).unwrap_or(&[]).iter())
            .filter(|&&iv| peel_load_param(module, iv) == bp)
            .count();
        if uses > 1 {
            return true;
        }
    }
    false
}

fn reject_plan(
    outer_theta: NodeId,
    mid_theta: Option<NodeId>,
    inner_theta: NodeId,
    reason: TileRejectReason,
) -> TileInterchangePlan {
    TileInterchangePlan {
        outer_theta,
        mid_theta,
        inner_theta,
        elem: SimdElemKind::I64,
        outer_stride: 0,
        inner_stride: 0,
        decision: InterchangeDecision::Rejected(reason),
        tile: compute_l1_tile_factors(SimdElemKind::I64, mid_theta.is_some()),
    }
}

fn analyze_nest(
    module: &ZirModule,
    cfg: &LoopNestOptConfig,
    (outer_theta, obody): (NodeId, RegionId),
    mid_theta: Option<NodeId>,
    (inner_theta, ibody): (NodeId, RegionId),
    is_crypto: bool,
) -> TileInterchangePlan {
    let rej = |r| reject_plan(outer_theta, mid_theta, inner_theta, r);
    if is_crypto {
        return rej(TileRejectReason::CryptosafeRegion);
    }
    if !region_subtree_is_pure(module, obody) || !region_subtree_is_pure(module, ibody) {
        return rej(TileRejectReason::ImpureBody);
    }
    let (Some(outer_iv), Some(inner_iv)) =
        (find_unit_iv(module, obody), find_unit_iv(module, ibody))
    else {
        return rej(TileRejectReason::NonUnitStrideIv);
    };
    if has_rc_aliasing_array_slot(module, obody) || has_rc_aliasing_array_slot(module, ibody) {
        return rej(TileRejectReason::PerceusRcAliasing);
    }
    let Some((elem, outer_stride, inner_stride)) =
        find_dominant_access(module, ibody, outer_iv, inner_iv)
    else {
        return rej(TileRejectReason::NoAffineArrayAccess);
    };
    let decision = if inner_stride == 1 {
        InterchangeDecision::KeepOrder
    } else if outer_stride == 1 {
        if has_strict_float_reduction(module, ibody, cfg) {
            InterchangeDecision::Rejected(TileRejectReason::StrictFloatCarriedDep)
        } else {
            InterchangeDecision::InterchangeOuterInner
        }
    } else {
        InterchangeDecision::Rejected(TileRejectReason::NoAffineArrayAccess)
    };
    TileInterchangePlan {
        outer_theta,
        mid_theta,
        inner_theta,
        elem,
        outer_stride,
        inner_stride,
        decision,
        tile: compute_l1_tile_factors(elem, mid_theta.is_some()),
    }
}

fn push_fwd(
    module: &ZirModule,
    rid: RegionId,
    ins: &[ValueId],
    fwd: &mut FxHashMap<ValueId, ValueId>,
    stack: &mut Vec<RegionId>,
) {
    if let Some(reg) = module.regions.get(rid) {
        for (&bp, &iv) in reg.params.iter().zip(ins.iter()) {
            fwd.insert(bp, iv);
        }
    }
    stack.push(rid);
}

fn peel_fwd(module: &ZirModule, fwd: &FxHashMap<ValueId, ValueId>, mut v: ValueId) -> ValueId {
    for _ in 0..8 {
        let p = peel_load_param(module, v);
        if let Some(&next) = fwd.get(&p) {
            v = next;
        } else {
            return p;
        }
    }
    peel_load_param(module, v)
}

fn find_dominant_access(
    module: &ZirModule,
    ibody: RegionId,
    outer_iv: ValueId,
    inner_iv: ValueId,
) -> Option<(SimdElemKind, i64, i64)> {
    let (mut stack, mut fwd) = (vec![ibody], FxHashMap::default());
    let (mut visited, limit) = (0usize, module.regions.len().max(1));
    let mut keep = (0usize, None::<(SimdElemKind, i64, i64)>);
    let mut swap = (0usize, None::<(SimdElemKind, i64, i64)>);
    while let Some(rid) = stack.pop() {
        visited += 1;
        if visited > limit {
            break;
        }
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(kind) = module.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            match kind {
                NodeKind::Prim(PrimOp::ArrayGet | PrimOp::ArraySet) => {
                    let (Some(&arr), Some(&idx)) = (ins.first(), ins.get(1)) else {
                        continue;
                    };
                    let Some((so, si)) =
                        derive_iv_strides(module, &fwd, idx, outer_iv, inner_iv, 0)
                    else {
                        continue;
                    };
                    let elem = module
                        .edge_fact(peel_fwd(module, &fwd, arr))
                        .and_then(|f| array_elem_type(&f.ty))
                        .map_or(SimdElemKind::I64, elem_kind_of_type);
                    if si == 1 {
                        keep.0 += 1;
                        keep.1.get_or_insert((elem, so, si));
                    } else if so == 1 {
                        swap.0 += 1;
                        swap.1.get_or_insert((elem, so, si));
                    }
                }
                NodeKind::ElseHandle { body, .. } => {
                    push_fwd(module, body, ins, &mut fwd, &mut stack)
                }
                NodeKind::Gamma { branches } => {
                    let g_ins = ins.get(1..).unwrap_or(&[]);
                    for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                        push_fwd(module, br, g_ins, &mut fwd, &mut stack);
                    }
                }
                _ => {}
            }
        }
    }
    if swap.0 > keep.0 && swap.1.is_some() {
        swap.1
    } else {
        keep.1.or(swap.1)
    }
}

fn derive_iv_strides(
    module: &ZirModule,
    fwd: &FxHashMap<ValueId, ValueId>,
    v: ValueId,
    outer_iv: ValueId,
    inner_iv: ValueId,
    depth: u32,
) -> Option<(i64, i64)> {
    if depth > 8 {
        return None;
    }
    let pv = peel_fwd(module, fwd, v);
    if pv == inner_iv {
        return Some((0, 1));
    }
    if pv == outer_iv {
        return Some((1, 0));
    }
    let ValueOrigin::NodeOutput { node, .. } = module.values.get(pv)?.origin else {
        return Some((0, 0));
    };
    let kind = module.nodes.get(node)?.kind;
    let ins = module.node_inputs(node).unwrap_or(&[]);
    let rec = |x| derive_iv_strides(module, fwd, x, outer_iv, inner_iv, depth + 1);
    match (kind, ins) {
        (NodeKind::Prim(PrimOp::Add), &[a, b]) => {
            let ((ao, ai), (bo, bi)) = (rec(a)?, rec(b)?);
            Some((ao.saturating_add(bo), ai.saturating_add(bi)))
        }
        (NodeKind::Prim(PrimOp::Sub), &[a, b]) => {
            let ((ao, ai), (bo, bi)) = (rec(a)?, rec(b)?);
            Some((ao.saturating_sub(bo), ai.saturating_sub(bi)))
        }
        (NodeKind::Prim(PrimOp::Shl), &[a, s]) => {
            let sh = u32::try_from(const_int_i64(module, s)?)
                .ok()
                .filter(|&sh| sh < 63)?;
            let k = 1i64.checked_shl(sh)?;
            let (so, si) = rec(a)?;
            Some((so.saturating_mul(k), si.saturating_mul(k)))
        }
        (NodeKind::Prim(PrimOp::Mul), &[a, b]) => {
            let (var, k) = match (const_int_i64(module, a), const_int_i64(module, b)) {
                (_, Some(k)) => (a, k),
                (Some(k), None) => (b, k),
                (None, None) => return Some((0, 0)),
            };
            let (so, si) = rec(var)?;
            Some((so.saturating_mul(k), si.saturating_mul(k)))
        }
        _ => Some((0, 0)),
    }
}
