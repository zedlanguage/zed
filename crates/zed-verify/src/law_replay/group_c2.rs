//! Group C2 law replay (Laws 14–15): `GenUnfoldingPeel` and `GenKeyOnlySplit`.

use zed_num::Int;
use zed_zir::{
    ConstVal, EdgeFact, NodeId, NodeKind, NodeRemapInfo, PrimOp, RegionId, ValueId, ZirModule,
    ZirRemapOp, ZirType,
};

use crate::LinearProblem;

use super::group_b1::is_concrete_non_atom_type;
use super::guards::{
    is_pure_total_lambda_val, lambda_arity, lambda_body_of, region_cannot_fail, value_non_atom_pure,
};
use super::index::{EmitSite, ReplayBatch, ReplayIndex, collect_prim_nodes, node_span};
use super::monoid::{const_i64, in_half_open_range_problem};

const SCAN_FLAG_HAS_INIT: i64 = 16;
const SCAN_DIR_STRATEGY_MASK: i64 = 0x0F;
const SCAN_FAST_OP_MASK: i64 = 0x1F << 5;
const SCAN_FLAG_ALLOW_ATOM_ACC: i64 = 1024;

/// Law 14 (`GenUnfoldingPeel`): Peels the first element from `RangeMake` / literal seq in `PrefixScan`.
pub(crate) fn replay_gen_unfolding_peel(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, batch, PrimOp::PrefixScan) {
        if !batch.can_fire_one(nid) {
            continue;
        }
        try_peel_gen_one(module, idx, batch, rid, nid);
    }
}

fn try_peel_gen_one(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    rid: RegionId,
    nid: NodeId,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let out_fact = outputs
        .first()
        .and_then(|&v| module.edge_fact(v))
        .cloned()
        .unwrap_or_default();
    let ZirType::Array(ref inner_ty) = out_fact.ty else {
        return;
    };
    let flags = inputs
        .get(1)
        .and_then(|&v| const_i64(module, idx, v))
        .unwrap_or(0);
    let step_ok = inputs.get(2).is_some_and(|&sv| {
        lambda_arity(module, idx, sv) == Some((2, 1))
            && lambda_body_of(module, idx, sv).is_some_and(|b| region_cannot_fail(module, idx, b))
    });
    let Some(coll_nid) = (inputs.len() == 4
        && outputs.len() == 1
        && is_concrete_non_atom_type(inner_ty)
        && (flags & SCAN_DIR_STRATEGY_MASK) == 0
        && (flags & SCAN_FLAG_HAS_INIT) != 0
        && (flags & SCAN_FAST_OP_MASK) == 0
        && (flags & SCAN_FLAG_ALLOW_ATOM_ACC) == 0
        && idx.const_of(module, inputs[3]).is_some()
        && value_non_atom_pure(module, idx, inputs[3])
        && step_ok)
        .then(|| idx.producer(inputs[0]))
        .flatten()
        .filter(|&cid| batch.can_fire_pair(nid, cid))
    else {
        return;
    };
    let elem_fact = EdgeFact::typed((**inner_ty).clone());
    let site = EmitSite::before(rid, nid, node_span(module, nid));
    let peeled = match module.nodes.get(coll_nid).map(|n| n.kind) {
        Some(NodeKind::Prim(PrimOp::RangeMake { inclusive })) => {
            peel_range_make(module, idx, batch, site, coll_nid, inclusive)
        }
        Some(NodeKind::Prim(op @ (PrimOp::ArrayMake | PrimOp::SeqMake))) => {
            peel_literal_seq(module, idx, batch, site, coll_nid, op)
        }
        _ => None,
    };
    if let Some((first_elem, rest_coll, req_prob)) = peeled {
        emit_peeled_scan(
            module, batch, site, nid, coll_nid, &inputs, outputs[0], flags, first_elem, rest_coll,
            elem_fact, out_fact, req_prob,
        );
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "peeled inclusive scan replay prepends SeqMake([step(init, x0)]) before residual PrefixScan"
)]
fn emit_peeled_scan(
    module: &mut ZirModule,
    batch: &mut ReplayBatch,
    site: EmitSite,
    nid: NodeId,
    coll_nid: NodeId,
    inputs: &[ValueId],
    out_v: ValueId,
    flags: i64,
    first_elem: ValueId,
    rest_coll: ValueId,
    elem_fact: EdgeFact,
    out_fact: EdgeFact,
    req_prob: Option<LinearProblem>,
) {
    let step_v = batch.resolve(inputs[2]);
    batch.downgrade_unique(module, step_v);
    let (_, init1) = batch.emit_apply_indirect(
        module,
        site,
        &[step_v, batch.resolve(inputs[3]), first_elem],
        elem_fact,
    );
    let (_, head) = batch.emit_prim(module, site, PrimOp::SeqMake, &[init1], out_fact.clone());
    let (_, flags_v) = batch.emit_const(
        module,
        site,
        ConstVal::Int(Int::from(flags)),
        EdgeFact::typed(ZirType::Int),
    );
    let (_, tail) = batch.emit_prim(
        module,
        site,
        PrimOp::PrefixScan,
        &[rest_coll, flags_v, step_v, init1],
        out_fact.clone(),
    );
    let (_, joined) = batch.emit_prim(module, site, PrimOp::SeqConcat, &[head, tail], out_fact);
    batch.substitute(out_v, joined);
    batch.mark_dead(nid);
    if let Some(prob) = req_prob {
        batch.require_linear(prob);
    }
    batch.mark_covered_pair(nid, coll_nid);
}

fn peel_range_make(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    site: EmitSite,
    coll_nid: NodeId,
    inclusive: bool,
) -> Option<(ValueId, ValueId, Option<LinearProblem>)> {
    let r_in = module.node_inputs(coll_nid).unwrap_or(&[]).to_vec();
    if r_in.len() != 2 {
        return None;
    }
    let (ConstVal::Int(lo), ConstVal::Int(hi)) = (
        idx.const_of(module, r_in[0])?.clone(),
        idx.const_of(module, r_in[1])?.clone(),
    ) else {
        return None;
    };
    let lo_next = lo.add(&Int::one());
    if lo.to_i64().is_none() || hi.to_i64().is_none() || lo_next.to_i64().is_none() {
        return None;
    }
    let hi_excl = if inclusive { hi.add(&Int::one()) } else { hi };
    let prob = in_half_open_range_problem(&lo, &lo, &hi_excl)?;
    let (_, lo1) = batch.emit_const(
        module,
        site,
        ConstVal::Int(lo_next),
        EdgeFact::typed(ZirType::Int),
    );
    let coll_fact = module
        .node_outputs(coll_nid)
        .and_then(|o| o.first())
        .and_then(|&v| module.edge_fact(v))
        .cloned()
        .unwrap_or_default();
    let (_, rest) = batch.emit_prim(
        module,
        site,
        PrimOp::RangeMake { inclusive },
        &[lo1, batch.resolve(r_in[1])],
        coll_fact,
    );
    Some((batch.resolve(r_in[0]), rest, Some(prob)))
}

fn peel_literal_seq(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    site: EmitSite,
    coll_nid: NodeId,
    op: PrimOp,
) -> Option<(ValueId, ValueId, Option<LinearProblem>)> {
    let elems = module.node_inputs(coll_nid)?.to_vec();
    if elems.len() < 2 || !value_non_atom_pure(module, idx, elems[0]) {
        return None;
    }
    let rest: Vec<ValueId> = elems[1..].iter().map(|&v| batch.resolve(v)).collect();
    let coll_fact = module
        .node_outputs(coll_nid)
        .and_then(|o| o.first())
        .and_then(|&v| module.edge_fact(v))
        .cloned()
        .unwrap_or_default();
    let (_, rest_coll) = batch.emit_prim(module, site, op, &rest, coll_fact);
    Some((batch.resolve(elems[0]), rest_coll, None))
}

/// Law 15 (`GenKeyOnlySplit`): Strips unused pure-total `val_fn` from `Reindex` under `*Len`.
pub(crate) fn replay_gen_key_only_split(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
) {
    for op in [
        PrimOp::ArrayLen,
        PrimOp::MapLen,
        PrimOp::SetLen,
        PrimOp::RangeLen,
    ] {
        for (rid, nid) in collect_prim_nodes(module, batch, op) {
            if !batch.can_fire_one(nid) {
                continue;
            }
            try_key_only_one(module, idx, batch, rid, nid, op);
        }
    }
}

fn try_key_only_one(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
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
            (batch.can_fire_pair(nid, rn)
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
    if r_info.may_collide || r_in.len() != 3 || !is_pure_total_lambda_val(module, idx, r_in[2]) {
        return;
    }
    let r_fact = module.edge_fact(inputs[0]).cloned().unwrap_or_default();
    let site_r = EmitSite::before(rid, nid, node_span(module, r_nid));
    let (ko_nid, ko_val) = batch.emit_prim(
        module,
        site_r,
        PrimOp::Reindex,
        &[batch.resolve(r_in[0]), batch.resolve(r_in[1])],
        r_fact,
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
    let site_n = EmitSite::before(rid, nid, node_span(module, nid));
    let (_, new_len) = batch.emit_prim(module, site_n, len_op, &[ko_val], out_fact);
    batch.substitute(outputs[0], new_len);
    batch.mark_dead(nid);
    if idx.is_single_use(inputs[0]) {
        batch.mark_dead(r_nid);
    }
    batch.mark_covered_pair(nid, r_nid);
}
