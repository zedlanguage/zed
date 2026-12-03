//! Group D4 law replay (Laws 26–28): `OrderPreservingReindex`,
//! `RankPassBijection`, and `OrderReversalDualFold`.

use zed_num::Int;
use zed_zir::{
    NodeId, NodeKind, NodeRemapInfo, PrimOp, RegionId, ValueId, ZirModule, ZirRemapOp, ZirType,
    ZirWitnessDetail,
};

use super::LawReplayContext;
use super::guards::{is_float_type, is_pure_total_lambda_val, type_admits_atom};
use super::index::{EmitSite, ReplayBatch, ReplayIndex, collect_prim_nodes, node_span};
use super::monoid::{Carrier, MonoidKind, classify_scan_monoid, const_i64, is_collection_type};

const SORT_FLAG_DESC: i64 = 1;
const SORT_FLAG_REVERSE_ONLY: i64 = 2;
const SORT_FLAG_HAS_KEY_FN: i64 = 4;
const SORT_FLAG_ELIDE_NOOP: i64 = 8;

/// Law 26 (`OrderPreservingReindex`): Idempotent `SeqSort` and strictly
/// order-preserving (`slope > 0`) `Reindex` sort elimination/commutation.
pub(crate) fn replay_order_preserving_reindex(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, batch, PrimOp::SeqSort) {
        if !batch.can_fire_one(nid) {
            continue;
        }
        let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
        let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        let Some((flags, inner_nid)) = (inputs.len() >= 2 && outputs.len() == 1)
            .then(|| {
                let flags = const_i64(module, idx, inputs[1])?;
                let inner_nid = ((flags
                    & (SORT_FLAG_REVERSE_ONLY | SORT_FLAG_ELIDE_NOOP | SORT_FLAG_HAS_KEY_FN))
                    == 0)
                    .then(|| idx.producer(inputs[0]))
                    .flatten()?;
                batch
                    .can_fire_pair(nid, inner_nid)
                    .then_some((flags, inner_nid))
            })
            .flatten()
        else {
            continue;
        };
        match module.nodes.get(inner_nid).map(|n| n.kind) {
            Some(NodeKind::Prim(PrimOp::SeqSort)) => {
                if same_concrete_carrier(module, outputs[0], inputs[0])
                    && module
                        .node_inputs(inner_nid)
                        .and_then(|ins| ins.get(1))
                        .and_then(|&fv| const_i64(module, idx, fv))
                        == Some(flags)
                {
                    let repl = batch.resolve(inputs[0]);
                    batch.substitute(outputs[0], repl);
                    batch.mark_dead(nid);
                    batch.mark_covered_pair(nid, inner_nid);
                }
            }
            Some(NodeKind::Prim(PrimOp::Reindex)) => {
                commute_order_preserving(
                    module,
                    idx,
                    batch,
                    rid,
                    (nid, inner_nid),
                    (inputs[0], inputs[1], outputs[0], flags),
                );
            }
            _ => {}
        }
    }
}

fn commute_order_preserving(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    rid: RegionId,
    nodes: (NodeId, NodeId),
    args: (ValueId, ValueId, ValueId, i64),
) {
    let (n_sort, n_reidx) = nodes;
    let (reidx_val, flags_val, out_v, flags) = args;
    let Some((r_info, r_in)) = match_order_preserving_reindex(module, idx, n_reidx) else {
        return;
    };
    if !matches!(
        module.edge_fact(out_v).map(|f| &f.ty),
        Some(ZirType::Array(_))
    ) || !same_concrete_carrier(module, out_v, reidx_val)
        || !same_concrete_carrier(module, out_v, r_in[0])
    {
        return;
    }
    if inner_already_sorted(module, idx, r_in[0], flags) {
        let repl = batch.resolve(reidx_val);
        batch.substitute(out_v, repl);
        batch.mark_dead(n_sort);
        batch.mark_covered_pair(n_sort, n_reidx);
        return;
    }
    let f_fact = module.edge_fact(r_in[0]).cloned().unwrap_or_default();
    let (_, sorted_f) = batch.emit_prim(
        module,
        EmitSite::before(rid, n_sort, node_span(module, n_sort)),
        PrimOp::SeqSort,
        &[batch.resolve(r_in[0]), batch.resolve(flags_val)],
        f_fact,
    );
    let out_fact = module.edge_fact(out_v).cloned().unwrap_or_default();
    let (new_r_nid, new_r_val) = batch.emit_prim(
        module,
        EmitSite::before(rid, n_sort, node_span(module, n_reidx)),
        PrimOp::Reindex,
        &[sorted_f, batch.resolve(r_in[1])],
        out_fact,
    );
    module.remaps.push(NodeRemapInfo {
        node: new_r_nid,
        ..r_info
    });
    batch.substitute(out_v, new_r_val);
    batch.mark_dead(n_sort);
    if idx.is_single_use(reidx_val) {
        batch.mark_dead(n_reidx);
    }
    batch.mark_covered_pair(n_sort, n_reidx);
}

fn match_order_preserving_reindex(
    module: &ZirModule,
    idx: &ReplayIndex,
    n_reidx: NodeId,
) -> Option<(NodeRemapInfo, Vec<ValueId>)> {
    let r_info = idx.remap_of(module, n_reidx)?.clone();
    let r_in = module.node_inputs(n_reidx)?.to_vec();
    let is_dense_identity = r_info.cert.as_ref().is_some_and(|c| match &c.detail {
        ZirWitnessDetail::Identity => true,
        ZirWitnessDetail::MonotoneIntAffine { slope, offset } => {
            *slope == Int::one() && offset.is_zero()
        }
        _ => false,
    });
    let ok = !r_info.may_collide
        && is_dense_identity
        && matches!(
            r_info.op,
            ZirRemapOp::Reindex {
                has_val_fn: false,
                ..
            }
        )
        && r_in.len() == 2
        && is_pure_total_lambda_val(module, idx, r_in[1]);
    ok.then_some((r_info, r_in))
}

fn inner_already_sorted(module: &ZirModule, idx: &ReplayIndex, v: ValueId, flags: i64) -> bool {
    let Some(src_sort) = idx.producer(v) else {
        return false;
    };
    matches!(
        module.nodes.get(src_sort).map(|n| n.kind),
        Some(NodeKind::Prim(PrimOp::SeqSort))
    ) && module
        .node_inputs(src_sort)
        .and_then(|ins| ins.get(1))
        .and_then(|&fv| const_i64(module, idx, fv))
        .is_some_and(|sf| {
            (sf & (SORT_FLAG_REVERSE_ONLY | SORT_FLAG_HAS_KEY_FN)) == 0
                && (sf & SORT_FLAG_DESC) == (flags & SORT_FLAG_DESC)
        })
}

/// Law 27 (`RankPassBijection`): Rank-order bijection cancellation — `ELIDE_NOOP`
/// `SeqSort`, double-reverse involution `rev(rev(f)) ≡ f`, and exact inverse affine
/// `reindex(reindex(f, r), r⁻¹) ≡ f`.
pub(crate) fn replay_rank_pass_bijection(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
) {
    replay_sort_bijection_cancel(module, idx, batch);
    replay_inverse_reindex_cancel(module, idx, batch);
}

fn replay_sort_bijection_cancel(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
) {
    for (_, nid) in collect_prim_nodes(module, batch, PrimOp::SeqSort) {
        if !batch.can_fire_one(nid) {
            continue;
        }
        let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
        let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        let Some(flags) = (inputs.len() >= 2 && outputs.len() == 1)
            .then(|| const_i64(module, idx, inputs[1]))
            .flatten()
        else {
            continue;
        };
        if (flags & SORT_FLAG_ELIDE_NOOP) != 0
            && same_concrete_carrier(module, outputs[0], inputs[0])
        {
            let repl = batch.resolve(inputs[0]);
            batch.substitute(outputs[0], repl);
            batch.mark_dead(nid);
            batch.mark_covered(nid);
            continue;
        }
        let Some((inner, i_in)) = ((flags & SORT_FLAG_REVERSE_ONLY) != 0
            && (flags & SORT_FLAG_HAS_KEY_FN) == 0)
            .then(|| {
                let inner = idx.producer(inputs[0])?;
                let i_in = module.node_inputs(inner)?.to_vec();
                let i_flags = i_in.get(1).and_then(|&fv| const_i64(module, idx, fv))?;
                let ok = batch.can_fire_pair(nid, inner)
                    && matches!(
                        module.nodes.get(inner).map(|n| n.kind),
                        Some(NodeKind::Prim(PrimOp::SeqSort))
                    )
                    && (i_flags & SORT_FLAG_REVERSE_ONLY) != 0
                    && (i_flags & SORT_FLAG_HAS_KEY_FN) == 0
                    && same_concrete_carrier(module, outputs[0], i_in[0]);
                ok.then_some((inner, i_in))
            })
            .flatten()
        else {
            continue;
        };
        let repl = batch.resolve(i_in[0]);
        batch.substitute(outputs[0], repl);
        batch.mark_dead(nid);
        if idx.is_single_use(inputs[0]) {
            batch.mark_dead(inner);
        }
        batch.mark_covered_pair(nid, inner);
    }
}

fn replay_inverse_reindex_cancel(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
) {
    for (rid, n2) in collect_prim_nodes(module, batch, PrimOp::Reindex) {
        if !batch.can_fire_one(n2) {
            continue;
        }
        let in2 = module.node_inputs(n2).unwrap_or(&[]).to_vec();
        let out2 = module.node_outputs(n2).unwrap_or(&[]).to_vec();
        let Some((n1, in1)) = (in2.len() == 2 && out2.len() == 1)
            .then(|| {
                let (s2, o2) = affine_reindex_params(module, idx, n2)?;
                let n1 = idx.producer(in2[0])?;
                let (s1, o1) = affine_reindex_params(module, idx, n1)?;
                let in1 = module.node_inputs(n1)?.to_vec();
                let ok = batch.can_fire_pair(n2, n1)
                    && module.nodes.get(n1).is_some_and(|n| {
                        n.region == rid && matches!(n.kind, NodeKind::Prim(PrimOp::Reindex))
                    })
                    && in1.len() == 2
                    && s2.mul(&s1) == Int::one()
                    && s2.mul(&o1).add(&o2).is_zero()
                    && is_pure_total_lambda_val(module, idx, in1[1])
                    && is_pure_total_lambda_val(module, idx, in2[1])
                    && same_concrete_carrier(module, out2[0], in1[0]);
                ok.then_some((n1, in1))
            })
            .flatten()
        else {
            continue;
        };
        let repl = batch.resolve(in1[0]);
        batch.substitute(out2[0], repl);
        batch.mark_dead(n2);
        if idx.is_single_use(in2[0]) {
            batch.mark_dead(n1);
        }
        batch.mark_covered_pair(n2, n1);
    }
}

fn affine_reindex_params(module: &ZirModule, idx: &ReplayIndex, nid: NodeId) -> Option<(Int, Int)> {
    let info = idx.remap_of(module, nid)?;
    if info.may_collide
        || !matches!(
            info.op,
            ZirRemapOp::Reindex {
                has_val_fn: false,
                ..
            }
        )
    {
        return None;
    }
    match &info.cert.as_ref()?.detail {
        ZirWitnessDetail::MonotoneIntAffine { slope, offset } => {
            Some((slope.clone(), offset.clone()))
        }
        _ => None,
    }
}

fn same_concrete_carrier(module: &ZirModule, a: ValueId, b: ValueId) -> bool {
    match (
        module.edge_fact(a).map(|f| &f.ty),
        module.edge_fact(b).map(|f| &f.ty),
    ) {
        (Some(ta), Some(tb)) => ta == tb && !matches!(ta, ZirType::Unknown),
        _ => false,
    }
}

/// Law 28 (`OrderReversalDualFold`): Eliminates `SeqSort(REVERSE_ONLY)` feeding
/// a scalar fold over an exact commutative associative monoid.
pub(crate) fn replay_order_reversal_dual_fold(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    ctx: &LawReplayContext,
    batch: &mut ReplayBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, batch, PrimOp::PrefixScan) {
        if !batch.can_fire_one(nid) {
            continue;
        }
        try_dual_fold_one(module, idx, ctx, batch, rid, nid);
    }
}

fn try_dual_fold_one(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    ctx: &LawReplayContext,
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
    let Some((rev_nid, rev_in)) = match_dual_fold(
        module,
        idx,
        ctx,
        batch,
        nid,
        (&inputs, &outputs, &out_fact.ty),
    ) else {
        return;
    };
    let mut new_in = vec![
        batch.resolve(rev_in[0]),
        batch.resolve(inputs[1]),
        batch.resolve(inputs[2]),
    ];
    new_in.extend(inputs.get(3).map(|&v| batch.resolve(v)));
    let site = EmitSite::before(rid, nid, node_span(module, nid));
    let (_, new_scan) = batch.emit_prim(module, site, PrimOp::PrefixScan, &new_in, out_fact);
    batch.substitute(outputs[0], new_scan);
    batch.mark_dead(nid);
    if idx.is_single_use(inputs[0]) {
        batch.mark_dead(rev_nid);
    }
    batch.mark_covered_pair(nid, rev_nid);
}

fn match_dual_fold(
    module: &ZirModule,
    idx: &ReplayIndex,
    ctx: &LawReplayContext,
    batch: &ReplayBatch,
    nid: NodeId,
    io: (&[ValueId], &[ValueId], &ZirType),
) -> Option<(NodeId, Vec<ValueId>)> {
    let (inputs, outputs, out_ty) = io;
    if inputs.len() < 3 || outputs.len() != 1 || is_collection_type(out_ty) {
        return None;
    }
    let flags = const_i64(module, idx, inputs[1]).unwrap_or(0);
    let (spec, _) = classify_scan_monoid(module, idx, inputs[2], flags, out_ty)?;
    let exact_ok = !is_float_type(out_ty)
        && spec.props.exact
        && spec.props.associative
        && spec.props.commutative;
    let relaxed_float_ok = ctx.determinism_relaxed
        && matches!(spec.carrier, Carrier::F64 | Carrier::F32)
        && matches!(spec.op, MonoidKind::Add | MonoidKind::Mul);
    let elem_safe = !type_admits_atom(out_ty)
        && module.edge_fact(inputs[0]).is_some_and(|f| match &f.ty {
            ZirType::Array(t) | ZirType::Set(t) | ZirType::Range(t) => !type_admits_atom(t),
            _ => false,
        });
    let rev_nid = ((exact_ok || relaxed_float_ok) && elem_safe)
        .then(|| idx.producer(inputs[0]))
        .flatten()?;
    let rev_in = module.node_inputs(rev_nid)?.to_vec();
    let rev_flags = rev_in.get(1).and_then(|&fv| const_i64(module, idx, fv))?;
    let ok = batch.can_fire_pair(nid, rev_nid)
        && matches!(
            module.nodes.get(rev_nid).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::SeqSort))
        )
        && (rev_flags & SORT_FLAG_REVERSE_ONLY) != 0
        && (rev_flags & (SORT_FLAG_HAS_KEY_FN | SORT_FLAG_ELIDE_NOOP)) == 0;
    ok.then_some((rev_nid, rev_in))
}
