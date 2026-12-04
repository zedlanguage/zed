//! Group C1b laws (Laws 14–15): `GenUnfoldingPeel` and `GenKeyOnlySplit`.

use zed_num::Int;
use zed_span::Span;
use zed_verify::{AlgebraLawId, LinearWitness};
use zed_zir::{
    ConstVal, EdgeFact, NodeId, NodeKind, NodeRemapInfo, PrimOp, RegionId, ValueId, ZirModule,
    ZirRemapOp, ZirType,
};

use super::clone::node_span;
use super::group_a1::collect_prim_nodes;
use super::group_b2::{const_i64, is_collection_type, is_concrete_non_atom_type};
use super::guards::{debug_filter_allows, is_pure_total_lambda_val};
use super::index::{ModuleIndex, RewriteBatch};
use super::linear::prove_in_half_open_range;
use super::{LawConfig, LawWitnessDetail};

const SCAN_FLAG_HAS_INIT: i64 = 16;
const SCAN_FAST_OP_MASK: i64 = 0x1F << 5;

/// Law 14 (`GenUnfoldingPeel`): Peels the first element from `RangeMake` / literal seq in `PrefixScan`.
pub(crate) fn apply_gen_unfolding_peel(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, PrimOp::PrefixScan) {
        if !batch.can_visit(nid) {
            continue;
        }
        try_peel_gen_one(module, idx, config, batch, rid, nid);
    }
}

fn try_peel_gen_one(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
    rid: RegionId,
    nid: NodeId,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let sp = node_span(module, nid);
    let out_fact = outputs
        .first()
        .and_then(|&v| module.edge_fact(v))
        .cloned()
        .unwrap_or_default();
    let flags = inputs
        .get(1)
        .and_then(|&v| const_i64(module, idx, v))
        .unwrap_or(0);
    let Some(coll_nid) = (inputs.len() == 4
        && outputs.len() == 1
        && is_concrete_non_atom_type(&out_fact.ty)
        && !is_collection_type(&out_fact.ty)
        && (flags & SCAN_FLAG_HAS_INIT) != 0
        && idx.const_of(module, inputs[3]).is_some()
        && is_pure_total_lambda_val(module, idx, inputs[2]))
    .then(|| idx.producer(inputs[0]))
    .flatten()
    .filter(|&cid| {
        !batch.is_dead(cid)
            && debug_filter_allows(
                AlgebraLawId::GenUnfoldingPeel,
                &[node_span(module, cid), sp],
                config,
            )
    }) else {
        return;
    };
    let peeled = match module.nodes.get(coll_nid).map(|n| n.kind) {
        Some(NodeKind::Prim(PrimOp::RangeMake { inclusive })) => {
            peel_range_make(module, idx, batch, rid, nid, coll_nid, inclusive, sp)
        }
        Some(NodeKind::Prim(op @ (PrimOp::ArrayMake | PrimOp::SeqMake))) => {
            peel_literal_seq(module, batch, rid, nid, coll_nid, op, sp)
        }
        _ => None,
    };
    if let Some((first_elem, rest_coll, linear)) = peeled {
        emit_peeled_scan(
            module, batch, rid, nid, coll_nid, &inputs, outputs[0], flags, first_elem, rest_coll,
            out_fact, linear, sp,
        );
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "peeled scan emission links Apply(step, init, x0) into residual PrefixScan"
)]
fn emit_peeled_scan(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    rid: RegionId,
    nid: NodeId,
    coll_nid: NodeId,
    inputs: &[ValueId],
    out_v: ValueId,
    flags: i64,
    first_elem: ValueId,
    rest_coll: ValueId,
    out_fact: EdgeFact,
    linear: Option<LinearWitness>,
    sp: Span,
) {
    let (_, init1) = batch.emit_apply_indirect(
        module,
        rid,
        Some(nid),
        &[
            batch.resolve(inputs[2]),
            batch.resolve(inputs[3]),
            first_elem,
        ],
        out_fact.clone(),
        sp,
    );
    let (_, flags_v) = batch.emit_const(
        module,
        rid,
        Some(nid),
        ConstVal::Int(Int::from(flags & !SCAN_FAST_OP_MASK)),
        EdgeFact::typed(ZirType::Int),
        sp,
    );
    let (_, new_scan) = batch.emit_prim(
        module,
        rid,
        Some(nid),
        PrimOp::PrefixScan,
        &[rest_coll, flags_v, batch.resolve(inputs[2]), init1],
        out_fact,
        sp,
    );
    batch.substitute(out_v, new_scan);
    batch.mark_dead(nid);
    batch.add_matched(coll_nid);
    batch.record_fire(
        nid,
        AlgebraLawId::GenUnfoldingPeel,
        LawWitnessDetail::ControlRewrite {
            node: nid.0,
            partner: Some(coll_nid.0),
        },
        linear,
    );
}

/// Law 15 (`GenKeyOnlySplit`): Strips unused pure-total `val_fn` from `Reindex` under `*Len`.
pub(crate) fn apply_gen_key_only_split(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for op in [
        PrimOp::ArrayLen,
        PrimOp::MapLen,
        PrimOp::SetLen,
        PrimOp::RangeLen,
    ] {
        for (rid, nid) in collect_prim_nodes(module, op) {
            if !batch.can_visit(nid) {
                continue;
            }
            try_key_only_one(module, idx, config, batch, rid, nid, op);
        }
    }
}

fn try_key_only_one(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
    rid: RegionId,
    nid: NodeId,
    len_op: PrimOp,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let Some((r_nid, r_info, move_kind)) = (inputs.len() == 1 && outputs.len() == 1)
        .then(|| {
            let rn = idx.producer(inputs[0])?;
            let info = idx.remap_of(module, rn)?.clone();
            let ZirRemapOp::Reindex {
                move_kind,
                has_val_fn: true,
            } = info.op
            else {
                return None;
            };
            (!batch.is_dead(rn)
                && module.nodes.get(rn).is_some_and(|n| {
                    n.region == rid && matches!(n.kind, NodeKind::Prim(PrimOp::Reindex))
                }))
            .then_some((rn, info, move_kind))
        })
        .flatten()
    else {
        return;
    };
    let r_in = module.node_inputs(r_nid).unwrap_or(&[]).to_vec();
    let (sp_n, sp_r) = (node_span(module, nid), node_span(module, r_nid));
    if r_info.may_collide
        || r_in.len() != 3
        || !is_pure_total_lambda_val(module, idx, r_in[2])
        || !debug_filter_allows(AlgebraLawId::GenKeyOnlySplit, &[sp_r, sp_n], config)
    {
        return;
    }
    let r_fact = module.edge_fact(inputs[0]).cloned().unwrap_or_default();
    let (ko_nid, ko_val) = batch.emit_prim(
        module,
        rid,
        Some(nid),
        PrimOp::Reindex,
        &[batch.resolve(r_in[0]), batch.resolve(r_in[1])],
        r_fact,
        sp_r,
    );
    module.remaps.push(NodeRemapInfo {
        node: ko_nid,
        op: ZirRemapOp::Reindex {
            move_kind,
            has_val_fn: false,
        },
        ..r_info
    });
    let out_fact = module.edge_fact(outputs[0]).cloned().unwrap_or_default();
    let (_, new_len) = batch.emit_prim(module, rid, Some(nid), len_op, &[ko_val], out_fact, sp_n);
    batch.substitute(outputs[0], new_len);
    batch.mark_dead(nid);
    batch.add_matched(r_nid);
    if idx.is_single_use(inputs[0]) {
        batch.mark_dead(r_nid);
    }
    batch.record_fire(
        nid,
        AlgebraLawId::GenKeyOnlySplit,
        LawWitnessDetail::Fuse {
            outer: nid.0,
            inner: r_nid.0,
        },
        None,
    );
}

#[expect(
    clippy::too_many_arguments,
    reason = "range peeling builds residual range and Farkas half-open range witness"
)]
fn peel_range_make(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    coll_nid: NodeId,
    inclusive: bool,
    span: Span,
) -> Option<(ValueId, ValueId, Option<LinearWitness>)> {
    let r_in = module.node_inputs(coll_nid)?.to_vec();
    if r_in.len() != 2 {
        return None;
    }
    let (ConstVal::Int(lo), ConstVal::Int(hi)) = (
        idx.const_of(module, r_in[0])?.clone(),
        idx.const_of(module, r_in[1])?.clone(),
    ) else {
        return None;
    };
    let hi_excl = if inclusive { hi.add(&Int::one()) } else { hi };
    let linear = prove_in_half_open_range(&lo, &lo, &hi_excl)?;
    if !batch.can_accept_linear(&linear) {
        return None;
    }
    let (_, lo1) = batch.emit_const(
        module,
        rid,
        Some(anchor),
        ConstVal::Int(lo.add(&Int::one())),
        EdgeFact::typed(ZirType::Int),
        span,
    );
    let coll_fact = module
        .node_outputs(coll_nid)
        .and_then(|o| o.first())
        .and_then(|&v| module.edge_fact(v))
        .cloned()
        .unwrap_or_default();
    let (_, rest) = batch.emit_prim(
        module,
        rid,
        Some(anchor),
        PrimOp::RangeMake { inclusive },
        &[lo1, batch.resolve(r_in[1])],
        coll_fact,
        span,
    );
    Some((batch.resolve(r_in[0]), rest, Some(linear)))
}

fn peel_literal_seq(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    coll_nid: NodeId,
    op: PrimOp,
    span: Span,
) -> Option<(ValueId, ValueId, Option<LinearWitness>)> {
    let elems = module.node_inputs(coll_nid)?.to_vec();
    if elems.len() < 2 {
        return None;
    }
    let rest: Vec<ValueId> = elems[1..].iter().map(|&v| batch.resolve(v)).collect();
    let coll_fact = module
        .node_outputs(coll_nid)
        .and_then(|o| o.first())
        .and_then(|&v| module.edge_fact(v))
        .cloned()
        .unwrap_or_default();
    let (_, rest_coll) = batch.emit_prim(module, rid, Some(anchor), op, &rest, coll_fact, span);
    Some((batch.resolve(elems[0]), rest_coll, None))
}
