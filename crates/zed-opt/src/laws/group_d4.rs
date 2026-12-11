//! Group D4 laws (Laws 26–28): `OrderPreservingReindex`, `RankPassBijection`,
//! and `OrderReversalDualFold` (strictly guarded against IEEE-754 float reassociation).

use zed_num::Int;
use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{
    NodeId, NodeKind, NodeRemapInfo, PrimOp, RegionId, ValueId, ZirModule, ZirRemapOp, ZirType,
    ZirWitnessDetail,
};

use super::clone::node_span;
use super::group_a1::collect_prim_nodes;
use super::group_b2::const_i64;
use super::guards::{debug_filter_allows, is_pure_total_lambda_val};
use super::index::{ModuleIndex, RewriteBatch};
use super::{LawConfig, LawWitnessDetail};

const SORT_FLAG_DESC: i64 = 1;
pub(crate) const SORT_FLAG_REVERSE_ONLY: i64 = 2;
pub(crate) const SORT_FLAG_HAS_KEY_FN: i64 = 4;
pub(crate) const SORT_FLAG_ELIDE_NOOP: i64 = 8;

/// Law 26 (`OrderPreservingReindex`): Idempotent `SeqSort` and strictly
/// order-preserving (`slope > 0`) `Reindex` sort elimination/commutation.
pub(crate) fn apply_order_preserving_reindex(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, PrimOp::SeqSort) {
        if !batch.can_visit(nid) {
            continue;
        }
        let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
        let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        let sp_n = node_span(module, nid);
        let Some((flags, inner_nid, sp_i)) = (inputs.len() >= 2 && outputs.len() == 1)
            .then(|| {
                let flags = const_i64(module, idx, inputs[1])?;
                let inner_nid = ((flags
                    & (SORT_FLAG_REVERSE_ONLY | SORT_FLAG_ELIDE_NOOP | SORT_FLAG_HAS_KEY_FN))
                    == 0)
                    .then(|| idx.producer(inputs[0]))
                    .flatten()?;
                let sp_i = node_span(module, inner_nid);
                (!batch.is_dead(inner_nid)
                    && debug_filter_allows(
                        AlgebraLawId::OrderPreservingReindex,
                        &[sp_i, sp_n],
                        config,
                    ))
                .then_some((flags, inner_nid, sp_i))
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
                    batch.add_matched(inner_nid);
                    batch.record_fire(
                        nid,
                        AlgebraLawId::OrderPreservingReindex,
                        LawWitnessDetail::Substitute {
                            node: nid.0,
                            replacement: repl.0,
                        },
                        None,
                    );
                }
            }
            Some(NodeKind::Prim(PrimOp::Reindex)) => {
                commute_order_preserving(
                    module, idx, batch, rid, nid, inner_nid, inputs[0], inputs[1], flags,
                    outputs[0], sp_n, sp_i,
                );
            }
            _ => {}
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "order-preserving reindex verifies slope > 0 and either elides or commutes SeqSort"
)]
fn commute_order_preserving(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    rid: RegionId,
    n_sort: NodeId,
    n_reidx: NodeId,
    reidx_val: ValueId,
    flags_val: ValueId,
    flags: i64,
    out_v: ValueId,
    sp_s: Span,
    sp_r: Span,
) {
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
        batch.add_matched(n_reidx);
        batch.record_fire(
            n_sort,
            AlgebraLawId::OrderPreservingReindex,
            LawWitnessDetail::Substitute {
                node: n_sort.0,
                replacement: repl.0,
            },
            None,
        );
        return;
    }
    emit_commuted_sort_reindex(
        module, idx, batch, rid, n_sort, n_reidx, reidx_val, &r_in, r_info, flags_val, out_v, sp_s,
        sp_r,
    );
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits commuted SeqSort(f) followed by dense-identity Reindex"
)]
fn emit_commuted_sort_reindex(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    rid: RegionId,
    n_sort: NodeId,
    n_reidx: NodeId,
    reidx_val: ValueId,
    r_in: &[ValueId],
    r_info: NodeRemapInfo,
    flags_val: ValueId,
    out_v: ValueId,
    sp_s: Span,
    sp_r: Span,
) {
    let f_fact = module.edge_fact(r_in[0]).cloned().unwrap_or_default();
    let (_, sorted_f) = batch.emit_prim(
        module,
        rid,
        Some(n_sort),
        PrimOp::SeqSort,
        &[batch.resolve(r_in[0]), batch.resolve(flags_val)],
        f_fact,
        sp_s,
    );
    let out_fact = module.edge_fact(out_v).cloned().unwrap_or_default();
    let (new_r_nid, new_r_val) = batch.emit_prim(
        module,
        rid,
        Some(n_sort),
        PrimOp::Reindex,
        &[sorted_f, batch.resolve(r_in[1])],
        out_fact,
        sp_r,
    );
    module.remaps.push(NodeRemapInfo {
        node: new_r_nid,
        ..r_info
    });
    batch.substitute(out_v, new_r_val);
    batch.mark_dead(n_sort);
    batch.add_matched(n_reidx);
    if idx.is_single_use(reidx_val) {
        batch.mark_dead(n_reidx);
    }
    batch.record_fire(
        n_sort,
        AlgebraLawId::OrderPreservingReindex,
        LawWitnessDetail::Distribute {
            root: n_sort.0,
            child: n_reidx.0,
        },
        None,
    );
}

fn match_order_preserving_reindex(
    module: &ZirModule,
    idx: &ModuleIndex,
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

fn inner_already_sorted(module: &ZirModule, idx: &ModuleIndex, v: ValueId, flags: i64) -> bool {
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
            (sf & (SORT_FLAG_REVERSE_ONLY | SORT_FLAG_HAS_KEY_FN | SORT_FLAG_ELIDE_NOOP)) == 0
                && (sf & SORT_FLAG_DESC) == (flags & SORT_FLAG_DESC)
        })
}

/// Law 27 (`RankPassBijection`): Rank-order bijection cancellation — `ELIDE_NOOP`
/// `SeqSort`, double-reverse involution `rev(rev(f)) ≡ f`, and exact inverse affine
/// `reindex(reindex(f, r), r⁻¹) ≡ f`.
pub(crate) fn apply_rank_pass_bijection(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    apply_sort_bijection_cancel(module, idx, config, batch);
    apply_inverse_reindex_cancel(module, idx, config, batch);
}

fn apply_sort_bijection_cancel(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for (_, nid) in collect_prim_nodes(module, PrimOp::SeqSort) {
        if !batch.can_visit(nid) {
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
        let sp = node_span(module, nid);
        if (flags & SORT_FLAG_ELIDE_NOOP) != 0
            && same_concrete_carrier(module, outputs[0], inputs[0])
            && debug_filter_allows(AlgebraLawId::RankPassBijection, &[sp], config)
        {
            let repl = batch.resolve(inputs[0]);
            batch.substitute(outputs[0], repl);
            batch.mark_dead(nid);
            batch.record_fire(
                nid,
                AlgebraLawId::RankPassBijection,
                LawWitnessDetail::Substitute {
                    node: nid.0,
                    replacement: repl.0,
                },
                None,
            );
            continue;
        }
        let Some((inner, i_in)) =
            match_reverse_sort_pair(module, idx, config, batch, &inputs, outputs[0], flags, sp)
        else {
            continue;
        };
        let repl = batch.resolve(i_in[0]);
        batch.substitute(outputs[0], repl);
        batch.mark_dead(nid);
        batch.add_matched(inner);
        if idx.is_single_use(inputs[0]) {
            batch.mark_dead(inner);
        }
        batch.record_fire(
            nid,
            AlgebraLawId::RankPassBijection,
            LawWitnessDetail::Substitute {
                node: nid.0,
                replacement: repl.0,
            },
            None,
        );
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "matches double REVERSE_ONLY SeqSort involution with carrier preservation"
)]
fn match_reverse_sort_pair(
    module: &ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &RewriteBatch,
    inputs: &[ValueId],
    out_v: ValueId,
    flags: i64,
    sp: Span,
) -> Option<(NodeId, Vec<ValueId>)> {
    if (flags & SORT_FLAG_REVERSE_ONLY) == 0
        || (flags & (SORT_FLAG_HAS_KEY_FN | SORT_FLAG_ELIDE_NOOP)) != 0
    {
        return None;
    }
    let inner = idx.producer(inputs[0])?;
    let i_in = module.node_inputs(inner)?.to_vec();
    let i_flags = i_in.get(1).and_then(|&fv| const_i64(module, idx, fv))?;
    let ok = !batch.is_dead(inner)
        && matches!(
            module.nodes.get(inner).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::SeqSort))
        )
        && (i_flags & SORT_FLAG_REVERSE_ONLY) != 0
        && (i_flags & (SORT_FLAG_HAS_KEY_FN | SORT_FLAG_ELIDE_NOOP)) == 0
        && same_concrete_carrier(module, out_v, i_in[0])
        && debug_filter_allows(
            AlgebraLawId::RankPassBijection,
            &[node_span(module, inner), sp],
            config,
        );
    ok.then_some((inner, i_in))
}

fn apply_inverse_reindex_cancel(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for (rid, n2) in collect_prim_nodes(module, PrimOp::Reindex) {
        if !batch.can_visit(n2) {
            continue;
        }
        try_inverse_reindex_one(module, idx, config, batch, rid, n2);
    }
}

fn try_inverse_reindex_one(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
    rid: RegionId,
    n2: NodeId,
) {
    let in2 = module.node_inputs(n2).unwrap_or(&[]).to_vec();
    let out2 = module.node_outputs(n2).unwrap_or(&[]).to_vec();
    let Some((n1, in1)) = (in2.len() == 2 && out2.len() == 1)
        .then(|| {
            let (s2, o2) = affine_reindex_params(module, idx, n2)?;
            let n1 = idx.producer(in2[0])?;
            let (s1, o1) = affine_reindex_params(module, idx, n1)?;
            let in1 = module.node_inputs(n1)?.to_vec();
            let ok = !batch.is_dead(n1)
                && module.nodes.get(n1).is_some_and(|n| {
                    n.region == rid && matches!(n.kind, NodeKind::Prim(PrimOp::Reindex))
                })
                && in1.len() == 2
                && s2.mul(&s1) == Int::one()
                && s2.mul(&o1).add(&o2).is_zero()
                && is_pure_total_lambda_val(module, idx, in1[1])
                && is_pure_total_lambda_val(module, idx, in2[1])
                && same_concrete_carrier(module, out2[0], in1[0])
                && debug_filter_allows(
                    AlgebraLawId::RankPassBijection,
                    &[node_span(module, n1), node_span(module, n2)],
                    config,
                );
            ok.then_some((n1, in1))
        })
        .flatten()
    else {
        return;
    };
    let repl = batch.resolve(in1[0]);
    batch.substitute(out2[0], repl);
    batch.mark_dead(n2);
    batch.add_matched(n1);
    if idx.is_single_use(in2[0]) {
        batch.mark_dead(n1);
    }
    batch.record_fire(
        n2,
        AlgebraLawId::RankPassBijection,
        LawWitnessDetail::Substitute {
            node: n2.0,
            replacement: repl.0,
        },
        None,
    );
}

fn affine_reindex_params(module: &ZirModule, idx: &ModuleIndex, nid: NodeId) -> Option<(Int, Int)> {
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
