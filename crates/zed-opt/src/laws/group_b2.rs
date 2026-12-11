//! Group B2 laws (Laws 10–11): `MapReduceFusion` and demand-honest `DeadPruning`,
//! plus shared fold/scan classification helpers.

use zed_ds::Id;
use zed_num::Int;
use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{
    ConstVal, EdgeFact, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirType,
};

use crate::fold_plan::{FoldCarrier, MonoidOp, MonoidSpec, classify_monoid};
use crate::fold_plan_zir_map::{carrier_of, monoid_op_of, prim_op_of};

use super::clone::{node_span, set_region_results};
use super::group_a1::{collect_prim_nodes, is_identity_lambda};
use super::guards::{
    debug_filter_allows, is_pure_total_lambda_val, is_pure_total_node, lambda_arity,
    lambda_body_of, proved_nonzero_int, region_cannot_fail,
};
use super::index::{ModuleIndex, RewriteBatch};
use super::linear::prove_nonzero_int;
use super::{LawConfig, LawWitnessDetail};

const SCAN_STRATEGY_MASK: i64 = 3 << 2;
const SCAN_FAST_OP_MASK: i64 = 0x1F << 5;

/// Law 10 (`MapReduceFusion`):
/// `fold(reindex(f, id, g), ⊕, z) ≡ fold(f, λ(acc, x). acc ⊕ g(x), z)`.
pub(crate) fn apply_map_reduce_fusion(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, PrimOp::PrefixScan) {
        if !batch.can_visit(nid) {
            continue;
        }
        try_map_reduce_one(module, idx, config, batch, rid, nid);
    }
}

fn try_map_reduce_one(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
    rid: RegionId,
    nid: NodeId,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let Some(r_nid) = (inputs.len() >= 4 && outputs.len() == 1)
        .then(|| idx.producer(inputs[0]))
        .flatten()
    else {
        return;
    };
    let r_in = module.node_inputs(r_nid).unwrap_or(&[]).to_vec();
    let (sp_n, sp_r) = (node_span(module, nid), node_span(module, r_nid));
    if !is_map_reduce_eligible(
        module,
        idx,
        config,
        batch,
        rid,
        r_nid,
        &r_in,
        &inputs,
        (sp_r, sp_n),
    ) {
        return;
    }
    let Some(orig_flags) = const_i64(module, idx, inputs[1]) else {
        return;
    };
    if (orig_flags & 16) == 0 {
        return;
    }
    if !is_identity_lambda(module, idx, r_in[2]) && (orig_flags & SCAN_STRATEGY_MASK) != 0 {
        return;
    }
    let fused_step =
        emit_fused_step_lambda(module, batch, rid, nid, r_in[2], inputs[2], sp_r, sp_n);
    let raw_flags = orig_flags & !SCAN_FAST_OP_MASK;
    let (_, flags_v) = batch.emit_const(
        module,
        rid,
        Some(nid),
        ConstVal::Int(Int::from(raw_flags)),
        EdgeFact::typed(ZirType::Int),
        sp_n,
    );
    let mut new_args = vec![batch.resolve(r_in[0]), flags_v, fused_step];
    new_args.extend(inputs.get(3).map(|&v| batch.resolve(v)));
    let out_fact = module.edge_fact(outputs[0]).cloned().unwrap_or_default();
    let (_, fused_out) = batch.emit_prim(
        module,
        rid,
        Some(nid),
        PrimOp::PrefixScan,
        &new_args,
        out_fact,
        sp_n,
    );
    batch.substitute(outputs[0], fused_out);
    batch.mark_dead(nid);
    batch.add_matched(r_nid);
    if idx.is_single_use(inputs[0]) {
        batch.mark_dead(r_nid);
    }
    batch.record_fire(
        nid,
        AlgebraLawId::MapReduceFusion,
        LawWitnessDetail::Fuse {
            outer: nid.0,
            inner: r_nid.0,
        },
        None,
    );
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks Law 10 Reindex-into-PrefixScan eligibility guards"
)]
fn is_map_reduce_eligible(
    module: &ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &RewriteBatch,
    rid: RegionId,
    r_nid: NodeId,
    r_in: &[ValueId],
    inputs: &[ValueId],
    spans: (Span, Span),
) -> bool {
    !batch.is_dead(r_nid)
        && module
            .nodes
            .get(r_nid)
            .is_some_and(|n| n.region == rid && matches!(n.kind, NodeKind::Prim(PrimOp::Reindex)))
        && idx.remap_of(module, r_nid).is_some_and(|info| {
            !info.may_collide && r_in.len() == 3 && is_identity_lambda(module, idx, r_in[1])
        })
        && lambda_arity(module, idx, r_in[2]) == Some((1, 1))
        && lambda_body_of(module, idx, r_in[2]).is_some_and(|b| region_cannot_fail(module, idx, b))
        && is_pure_total_lambda_val(module, idx, inputs[2])
        && lambda_arity(module, idx, inputs[2]) == Some((2, 1))
        && debug_filter_allows(AlgebraLawId::MapReduceFusion, &[spans.0, spans.1], config)
}

#[expect(
    clippy::too_many_arguments,
    reason = "fused map-reduce step lambda builder takes val_fn, step_fn, and both spans"
)]
fn emit_fused_step_lambda(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    val_fn: ValueId,
    step_fn: ValueId,
    sp_r: Span,
    sp_n: Span,
) -> ValueId {
    let (v_cap, s_cap) = (batch.resolve(val_fn), batch.resolve(step_fn));
    let v_fact = module.edge_fact(v_cap).cloned().unwrap_or_default();
    let s_fact = module.edge_fact(s_cap).cloned().unwrap_or_default();
    let (body, params) = batch.create_region(
        module,
        RegionKind::Lambda,
        &[EdgeFact::default(), EdgeFact::default(), v_fact, s_fact],
    );
    let (_, mapped) = batch.emit_apply_indirect(
        module,
        body,
        None,
        &[params[2], params[1]],
        EdgeFact::default(),
        sp_r,
    );
    let (_, stepped) = batch.emit_apply_indirect(
        module,
        body,
        None,
        &[params[3], params[0], mapped],
        EdgeFact::default(),
        sp_n,
    );
    set_region_results(module, body, vec![stepped]);
    batch
        .emit_lambda(
            module,
            rid,
            Some(anchor),
            body,
            &[v_cap, s_cap],
            vec![ZirType::Unknown, ZirType::Unknown],
            vec![ZirType::Unknown],
            sp_n,
        )
        .1
}

/// Law 11 (`DeadPruning`): Demand-honest elimination of unused pure, total, non-guard nodes.
pub(crate) fn apply_dead_pruning(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    let mut live_uses = idx.use_counts.clone();
    for rid_raw in (0..module.regions.len()).rev() {
        let rid = RegionId(u32::try_from(rid_raw).unwrap_or(u32::MAX));
        let nodes = module
            .regions
            .get(rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        for &nid in nodes.iter().rev() {
            if !batch.can_visit(nid) {
                continue;
            }
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            if matches!(node.kind, NodeKind::Return | NodeKind::PortCall { .. }) {
                continue;
            }
            let outputs = module.node_outputs(nid).unwrap_or(&[]);
            if outputs.is_empty()
                || outputs
                    .iter()
                    .any(|&v| live_uses.get(v.index()).copied().unwrap_or(0) > 0)
                || !is_pure_total_node(module, idx, nid)
                || !debug_filter_allows(
                    AlgebraLawId::DeadPruning,
                    &[node_span(module, nid)],
                    config,
                )
            {
                continue;
            }
            let linear = match node.kind {
                NodeKind::Prim(PrimOp::Div | PrimOp::Mod) => module
                    .node_inputs(nid)
                    .and_then(|ins| ins.get(1).copied())
                    .and_then(|d| proved_nonzero_int(module, idx, d))
                    .and_then(|nz| prove_nonzero_int(&nz)),
                _ => None,
            };
            if let Some(ref lw) = linear
                && !batch.can_accept_linear(lw)
            {
                continue;
            }
            if let NodeKind::LoadParam { index } = node.kind
                && let Some(&param_vid) = module
                    .regions
                    .get(rid)
                    .and_then(|r| r.params.get(index as usize))
                && let Some(slot) = live_uses.get_mut(param_vid.index())
            {
                *slot = slot.saturating_sub(1);
            }
            for &inp in module.node_inputs(nid).unwrap_or(&[]) {
                if let Some(slot) = live_uses.get_mut(inp.index()) {
                    *slot = slot.saturating_sub(1);
                }
            }
            batch.mark_dead(nid);
            batch.record_fire(
                nid,
                AlgebraLawId::DeadPruning,
                LawWitnessDetail::Prune { node: nid.0 },
                linear,
            );
        }
    }
}

pub(crate) fn const_i64(module: &ZirModule, idx: &ModuleIndex, vid: ValueId) -> Option<i64> {
    match idx.const_of(module, vid)? {
        ConstVal::Int(n) => n.to_i64(),
        _ => None,
    }
}

pub(crate) fn is_collection_type(ty: &ZirType) -> bool {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        match cur {
            ZirType::Array(_) | ZirType::Map(_, _) | ZirType::Set(_) | ZirType::Range(_) => {
                return true;
            }
            ZirType::Union(arms) => stack.extend(arms.iter()),
            _ => {}
        }
    }
    false
}

/// Returns `true` iff `ty` is a concrete non-atom type (cannot carry a failure atom).
pub(crate) const fn is_concrete_non_atom_type(ty: &ZirType) -> bool {
    matches!(
        ty,
        ZirType::Unit
            | ZirType::Bool
            | ZirType::Int
            | ZirType::Rat
            | ZirType::F64
            | ZirType::F32
            | ZirType::Str
            | ZirType::Bytes
            | ZirType::Array(_)
            | ZirType::Map(_, _)
            | ZirType::Set(_)
            | ZirType::Range(_)
            | ZirType::Tuple(_)
            | ZirType::Record(_)
            | ZirType::Function { .. }
    )
}

/// Maps a packed `PrefixScan` `fast_op` code (`1..=15`) to its exact ZIR
/// `(PrimOp, carrier_ty, is_exact)` when representable as a single primitive op.
pub(crate) const fn fast_scan_prim(fast_op: i64) -> Option<(PrimOp, ZirType, bool)> {
    match fast_op {
        1 => Some((PrimOp::Add, ZirType::Int, true)),
        2 => Some((PrimOp::Mul, ZirType::Int, true)),
        5 => Some((PrimOp::BitAnd, ZirType::Int, true)),
        6 => Some((PrimOp::BitOr, ZirType::Int, true)),
        7 => Some((PrimOp::BitXor, ZirType::Int, true)),
        8 => Some((PrimOp::And, ZirType::Bool, true)),
        9 => Some((PrimOp::Or, ZirType::Bool, true)),
        10 => Some((PrimOp::Xor, ZirType::Bool, true)),
        11 => Some((PrimOp::Add, ZirType::F64, false)),
        12 => Some((PrimOp::Mul, ZirType::F64, false)),
        _ => None,
    }
}

pub(crate) fn is_fast_step_sentinel(
    module: &ZirModule,
    idx: &ModuleIndex,
    step_fn: ValueId,
) -> bool {
    matches!(idx.const_of(module, step_fn), Some(ConstVal::Unit))
        || idx
            .producer(step_fn)
            .and_then(|p| module.nodes.get(p))
            .is_some_and(|n| matches!(n.kind, NodeKind::Lambda { .. }))
}

pub(crate) fn is_callable_binary_fn(
    module: &ZirModule,
    idx: &ModuleIndex,
    step_fn: ValueId,
) -> bool {
    if idx.const_of(module, step_fn).is_some() {
        return false;
    }
    lambda_arity(module, idx, step_fn) == Some((2, 1))
        || matches!(
            module.edge_fact(step_fn).map(|f| &f.ty),
            Some(ZirType::Function { params, results }) if params.len() == 2 && results.len() == 1
        )
}

pub(crate) fn static_empty_collection(
    module: &ZirModule,
    idx: &ModuleIndex,
    vid: ValueId,
) -> Option<PrimOp> {
    let prod = idx.producer(vid)?;
    let NodeKind::Prim(op) = module.nodes.get(prod)?.kind else {
        return None;
    };
    let inputs = module.node_inputs(prod)?;
    match op {
        PrimOp::ArrayMake | PrimOp::SeqMake | PrimOp::MapMake | PrimOp::SetMake
            if inputs.is_empty() =>
        {
            Some(op)
        }
        PrimOp::RangeMake { inclusive } if inputs.len() == 2 => {
            let (ConstVal::Int(lo), ConstVal::Int(hi)) = (
                idx.const_of(module, inputs[0])?,
                idx.const_of(module, inputs[1])?,
            ) else {
                return None;
            };
            if lo.to_i64().is_none() || hi.to_i64().is_none() {
                return None;
            }
            let empty = if inclusive { lo > hi } else { lo >= hi };
            empty.then_some(op)
        }
        _ => None,
    }
}

pub(crate) fn collect_theta_nodes(module: &ZirModule) -> Vec<(RegionId, NodeId, RegionId)> {
    let mut out = Vec::new();
    for (rid, reg) in module.regions.iter_enumerated() {
        for &nid in &reg.nodes {
            if let Some(NodeKind::Theta { body }) = module.nodes.get(nid).map(|n| n.kind) {
                out.push((rid, nid, body));
            }
        }
    }
    out
}

fn finish_monoid(mop: MonoidOp, carrier: FoldCarrier) -> Option<(MonoidSpec, PrimOp)> {
    let spec = classify_monoid(mop, carrier).ok()?;
    prim_op_of(mop, carrier).map(|prim| (spec, prim))
}

pub(crate) fn classify_prim_monoid(op: PrimOp, out_ty: &ZirType) -> Option<(MonoidSpec, PrimOp)> {
    finish_monoid(monoid_op_of(op)?, carrier_of(out_ty)?)
}

pub(crate) fn classify_scan_monoid(
    module: &ZirModule,
    idx: &ModuleIndex,
    step_fn: ValueId,
    flags: i64,
    out_ty: &ZirType,
) -> Option<(MonoidSpec, PrimOp)> {
    let out_carrier = carrier_of(out_ty)?;
    let (mop, carrier) = match (flags >> 5) & 0x1F {
        1 => (MonoidOp::Add, FoldCarrier::Int),
        2 => (MonoidOp::Mul, FoldCarrier::Int),
        5 => (MonoidOp::BitAnd, FoldCarrier::Int),
        6 => (MonoidOp::BitOr, FoldCarrier::Int),
        7 => (MonoidOp::BitXor, FoldCarrier::Int),
        8 => (MonoidOp::And, FoldCarrier::Bool),
        9 => (MonoidOp::Or, FoldCarrier::Bool),
        _ => (
            monoid_op_of(binary_lambda_prim(module, idx, step_fn)?)?,
            out_carrier,
        ),
    };
    if carrier != out_carrier {
        return None;
    }
    finish_monoid(mop, carrier)
}

fn binary_lambda_prim(module: &ZirModule, idx: &ModuleIndex, val: ValueId) -> Option<PrimOp> {
    let NodeKind::Lambda { body, .. } = module.nodes.get(idx.producer(val)?)?.kind else {
        return None;
    };
    let reg = module.regions.get(body)?;
    let res_prod = (reg.params.len() == 2 && reg.results.len() == 1)
        .then(|| idx.producer(reg.results[0]))
        .flatten()?;
    match module.nodes.get(res_prod)?.kind {
        NodeKind::Prim(op) if module.node_inputs(res_prod)? == [reg.params[0], reg.params[1]] => {
            Some(op)
        }
        _ => None,
    }
}

pub(crate) fn prim_inputs(m: &ZirModule, nid: NodeId, op: PrimOp) -> Option<&[ValueId]> {
    (m.nodes.get(nid)?.kind == NodeKind::Prim(op))
        .then(|| m.node_inputs(nid))
        .flatten()
}

pub(crate) fn is_nonempty_array_cond(
    m: &ZirModule,
    idx: &ModuleIndex,
    cond: ValueId,
    src: ValueId,
) -> bool {
    let Some([c0, len_v]) = idx
        .producer(cond)
        .and_then(|n| prim_inputs(m, n, PrimOp::Lt))
        .and_then(|s| <[ValueId; 2]>::try_from(s).ok())
    else {
        return false;
    };
    const_i64(m, idx, c0) == Some(0)
        && idx
            .producer(len_v)
            .is_some_and(|ln| prim_inputs(m, ln, PrimOp::ArrayLen) == Some(&[src]))
}
