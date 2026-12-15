//! Group A1 laws (Laws 1–3): `IdentityReindex`, `ReindexFusion`, `FamReindexFusion`.

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{
    ConstVal, EdgeFact, NodeId, NodeKind, NodeRemapInfo, PrimOp, RegionId, RegionKind, ValueId,
    ZirEdgeInvertibility, ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail,
};

use super::clone::{node_span, set_region_results};
use super::group_a3::emit_composed_unary_lambda;
use super::guards::{
    debug_filter_allows, is_float_type, is_pure_total_lambda_val, is_pure_total_region,
    lambda_arity,
};
use super::index::{ModuleIndex, RewriteBatch};
use super::linear::compose_certs;
use super::{LawConfig, LawWitnessDetail};

/// Law 1 (`IdentityReindex`): `reindex(f, id) ≡ f`.
pub(crate) fn apply_identity_reindex(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for (_, nid) in collect_prim_nodes(module, PrimOp::Reindex) {
        if !batch.can_visit(nid) {
            continue;
        }
        let inputs = module.node_inputs(nid).unwrap_or(&[]);
        let outputs = module.node_outputs(nid).unwrap_or(&[]);
        let ok = idx.remap_of(module, nid).is_some_and(|info| {
            is_plain_reindex(info)
                && inputs.len() == 2
                && outputs.len() == 1
                && is_identity_lambda(module, idx, inputs[1])
                && reindex_identity_preserves_repr(module, idx, inputs[0], outputs[0])
        });
        if !ok
            || !debug_filter_allows(
                AlgebraLawId::IdentityReindex,
                &[node_span(module, nid)],
                config,
            )
        {
            continue;
        }
        let repl = batch.resolve(inputs[0]);
        batch.substitute(outputs[0], repl);
        batch.mark_dead(nid);
        batch.record_fire(
            nid,
            AlgebraLawId::IdentityReindex,
            LawWitnessDetail::Substitute {
                node: nid.0,
                replacement: repl.0,
            },
            None,
        );
    }
}

/// Law 2 (`ReindexFusion`): `reindex(reindex(f, r1), r2) ≡ reindex(f, r2 ∘ r1)`.
pub(crate) fn apply_reindex_fusion(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    interner: &Interner,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for (rid, n2) in collect_prim_nodes(module, PrimOp::Reindex) {
        if !batch.can_visit(n2) {
            continue;
        }
        let Some(m) = match_reindex_chain(module, idx, rid, n2, batch) else {
            continue;
        };
        let sp2 = node_span(module, n2);
        if !debug_filter_allows(
            AlgebraLawId::ReindexFusion,
            &[node_span(module, m.n1), sp2],
            config,
        ) {
            continue;
        }
        let Some(cert) = compose_certs(m.info1.cert.as_ref(), m.info2.cert.as_ref(), interner)
        else {
            continue;
        };
        let r_comp = emit_composed_unary_lambda(module, batch, rid, n2, m.r1, m.r2, sp2);
        let (fused_nid, fused_out) = batch.emit_prim(
            module,
            rid,
            Some(n2),
            PrimOp::Reindex,
            &[batch.resolve(m.f_val), r_comp],
            m.out_fact,
            sp2,
        );
        module.remaps.push(NodeRemapInfo {
            node: fused_nid,
            cert: Some(cert),
            may_collide: false,
            ..m.info2
        });
        batch.substitute(m.out_v, fused_out);
        batch.mark_dead(n2);
        batch.add_matched(m.n1);
        if idx.is_single_use(m.inner_val) {
            batch.mark_dead(m.n1);
        }
        batch.record_fire(
            n2,
            AlgebraLawId::ReindexFusion,
            LawWitnessDetail::Fuse {
                outer: n2.0,
                inner: m.n1.0,
            },
            None,
        );
    }
}

/// Law 3 (`FamReindexFusion`): `reindex(fam(D, g), r) ≡ fam(r(D), g ∘ r⁻¹)`.
pub(crate) fn apply_fam_reindex_fusion(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, PrimOp::Reindex) {
        if !batch.can_visit(nid) {
            continue;
        }
        try_fam_reindex_one(module, idx, config, batch, rid, nid);
    }
}

fn try_fam_reindex_one(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
    rid: RegionId,
    nid: NodeId,
) {
    let Some((slope, offset, fam_val, out_v, fam_nid, out_fact, sp_r)) =
        match_fam_reindex(module, idx, config, batch, nid)
    else {
        return;
    };
    let (fused, consume_fam) = match module.nodes.get(fam_nid).map(|n| n.kind) {
        Some(NodeKind::Prim(PrimOp::MapMake)) => (
            fuse_map_make_affine(
                module, idx, batch, rid, nid, fam_nid, &slope, &offset, out_fact, sp_r,
            ),
            true,
        ),
        Some(NodeKind::Lambda { .. }) => (
            fuse_lambda_affine(module, idx, batch, rid, nid, fam_val, &slope, &offset, sp_r),
            false,
        ),
        _ => (None, false),
    };
    let Some(new_val) = fused else {
        return;
    };
    batch.substitute(out_v, new_val);
    batch.mark_dead(nid);
    batch.add_matched(fam_nid);
    if consume_fam && idx.is_single_use(fam_val) {
        batch.mark_dead(fam_nid);
    }
    batch.record_fire(
        nid,
        AlgebraLawId::FamReindexFusion,
        LawWitnessDetail::Fuse {
            outer: nid.0,
            inner: fam_nid.0,
        },
        None,
    );
}

fn match_fam_reindex(
    module: &ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &RewriteBatch,
    nid: NodeId,
) -> Option<(Int, Int, ValueId, ValueId, NodeId, EdgeFact, Span)> {
    let info = idx.remap_of(module, nid)?;
    let cert = info.cert.as_ref()?;
    let ZirWitnessDetail::MonotoneIntAffine { slope, offset } = &cert.detail else {
        return None;
    };
    let inputs = module.node_inputs(nid)?;
    let outputs = module.node_outputs(nid)?;
    let fam_nid = (is_plain_reindex(info)
        && cert.invertibility == ZirEdgeInvertibility::Bijective
        && inputs.len() == 2
        && outputs.len() == 1
        && is_pure_total_lambda_val(module, idx, inputs[1]))
    .then(|| idx.producer(inputs[0]))
    .flatten()?;
    let sp_r = node_span(module, nid);
    let out_fact = module.edge_fact(outputs[0]).cloned().unwrap_or_default();
    (!batch.is_dead(fam_nid)
        && !is_float_type(&out_fact.ty)
        && debug_filter_allows(
            AlgebraLawId::FamReindexFusion,
            &[node_span(module, fam_nid), sp_r],
            config,
        ))
    .then(|| {
        (
            slope.clone(),
            offset.clone(),
            inputs[0],
            outputs[0],
            fam_nid,
            out_fact,
            sp_r,
        )
    })
}

pub(crate) fn collect_prim_nodes(module: &ZirModule, op: PrimOp) -> Vec<(RegionId, NodeId)> {
    let mut out = Vec::new();
    for (rid, reg) in module.regions.iter_enumerated() {
        for &nid in &reg.nodes {
            if matches!(module.nodes.get(nid).map(|n| n.kind), Some(NodeKind::Prim(p)) if p == op) {
                out.push((rid, nid));
            }
        }
    }
    out
}

pub(crate) fn is_identity_lambda(module: &ZirModule, idx: &ModuleIndex, val: ValueId) -> bool {
    idx.producer(val)
        .and_then(|p| module.nodes.get(p))
        .is_some_and(|n| {
            matches!(
                n.kind,
                NodeKind::Lambda {
                    body,
                    param_count: 1,
                    result_count: 1,
                } if module.regions.get(body).is_some_and(|reg| {
                    !reg.params.is_empty()
                        && reg.results.len() == 1
                        && reg.results[0] == reg.params[0]
                        && is_pure_total_region(module, idx, body)
                })
            )
        })
}

struct ReindexChain {
    n1: NodeId,
    inner_val: ValueId,
    f_val: ValueId,
    r1: ValueId,
    r2: ValueId,
    info1: NodeRemapInfo,
    info2: NodeRemapInfo,
    out_fact: EdgeFact,
    out_v: ValueId,
}

fn is_plain_reindex(info: &NodeRemapInfo) -> bool {
    !info.may_collide
        && matches!(
            info.op,
            ZirRemapOp::Reindex {
                has_val_fn: false,
                ..
            }
        )
}

fn match_reindex_chain(
    module: &ZirModule,
    idx: &ModuleIndex,
    rid: RegionId,
    n2: NodeId,
    batch: &RewriteBatch,
) -> Option<ReindexChain> {
    let info2 = idx.remap_of(module, n2)?.clone();
    let (in2, out2) = (module.node_inputs(n2)?, module.node_outputs(n2)?);
    let n1 = (is_plain_reindex(&info2) && in2.len() == 2 && out2.len() == 1)
        .then(|| idx.producer(in2[0]))
        .flatten()?;
    let info1 = idx.remap_of(module, n1)?.clone();
    let in1 = module.node_inputs(n1)?;
    let ok = !batch.is_dead(n1)
        && module.nodes.get(n1)?.region == rid
        && matches!(module.nodes.get(n1)?.kind, NodeKind::Prim(PrimOp::Reindex))
        && is_plain_reindex(&info1)
        && in1.len() == 2
        && is_pure_total_lambda_val(module, idx, in1[1])
        && is_pure_total_lambda_val(module, idx, in2[1])
        && lambda_arity(module, idx, in1[1]) == Some((1, 1))
        && lambda_arity(module, idx, in2[1]) == Some((1, 1));
    ok.then(|| ReindexChain {
        n1,
        inner_val: in2[0],
        f_val: in1[0],
        r1: in1[1],
        r2: in2[1],
        info1,
        info2,
        out_fact: module.edge_fact(out2[0]).cloned().unwrap_or_default(),
        out_v: out2[0],
    })
}

#[expect(
    clippy::too_many_arguments,
    reason = "affine MapMake fusion requires module, index, batch, anchors, and affine parameters"
)]
fn fuse_map_make_affine(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    fam_nid: NodeId,
    slope: &Int,
    offset: &Int,
    out_fact: EdgeFact,
    span: Span,
) -> Option<ValueId> {
    let fam_in = module.node_inputs(fam_nid)?.to_vec();
    if fam_in.len() % 2 != 0 {
        return None;
    }
    let mut mapped_pairs = Vec::with_capacity(fam_in.len() / 2);
    for &[k_vid, v_vid] in fam_in.as_chunks::<2>().0 {
        let ConstVal::Int(k) = idx.const_of(module, k_vid)? else {
            return None;
        };
        mapped_pairs.push((slope.mul(k).add(offset), batch.resolve(v_vid)));
    }
    let mut pairs = Vec::with_capacity(fam_in.len());
    for (new_k, v_val) in mapped_pairs {
        let (_, k_val) = batch.emit_const(
            module,
            rid,
            Some(anchor),
            ConstVal::Int(new_k),
            EdgeFact::typed(ZirType::Int),
            span,
        );
        pairs.push(k_val);
        pairs.push(v_val);
    }
    Some(
        batch
            .emit_prim(
                module,
                rid,
                Some(anchor),
                PrimOp::MapMake,
                &pairs,
                out_fact,
                span,
            )
            .1,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "affine Lambda fusion requires module, index, batch, anchors, and affine parameters"
)]
fn fuse_lambda_affine(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    fam_val: ValueId,
    slope: &Int,
    offset: &Int,
    span: Span,
) -> Option<ValueId> {
    if !is_pure_total_lambda_val(module, idx, fam_val)
        || lambda_arity(module, idx, fam_val) != Some((1, 1))
        || (*slope != Int::one() && *slope != Int::from(-1))
    {
        return None;
    }
    let cap_fam = batch.resolve(fam_val);
    let fam_fact = module.edge_fact(cap_fam).cloned().unwrap_or_default();
    let (body, params) = batch.create_region(
        module,
        RegionKind::Lambda,
        &[EdgeFact::typed(ZirType::Int), fam_fact],
    );
    let (_, off_v) = batch.emit_const(
        module,
        body,
        None,
        ConstVal::Int(offset.clone()),
        EdgeFact::typed(ZirType::Int),
        span,
    );
    let (_, shifted) = batch.emit_prim(
        module,
        body,
        None,
        PrimOp::Sub,
        &[params[0], off_v],
        EdgeFact::typed(ZirType::Int),
        span,
    );
    let inv_k = if *slope == Int::from(-1) {
        batch
            .emit_prim(
                module,
                body,
                None,
                PrimOp::Neg,
                &[shifted],
                EdgeFact::typed(ZirType::Int),
                span,
            )
            .1
    } else {
        shifted
    };
    let (_, res) = batch.emit_apply_indirect(
        module,
        body,
        None,
        &[params[1], inv_k],
        EdgeFact::default(),
        span,
    );
    set_region_results(module, body, vec![res]);
    let (_, lam) = batch.emit_lambda(
        module,
        rid,
        Some(anchor),
        body,
        &[cap_fam],
        vec![ZirType::Int],
        vec![ZirType::Unknown],
        span,
    );
    Some(lam)
}

/// Eliding `reindex(src, id)` requires `src` to already carry a matching `Map` carrier.
fn reindex_identity_preserves_repr(
    module: &ZirModule,
    idx: &ModuleIndex,
    src: ValueId,
    out: ValueId,
) -> bool {
    let prod_kind = idx
        .producer(src)
        .and_then(|p| module.nodes.get(p))
        .map(|n| n.kind);
    matches!(
        (module.edge_fact(src).map(|f| &f.ty), module.edge_fact(out).map(|f| &f.ty)),
        (Some(ZirType::Map(k1, v1)), Some(ZirType::Map(k2, v2))) if k1 == k2 && v1 == v2
    ) && !matches!(
        prod_kind,
        Some(NodeKind::Prim(
            PrimOp::ArrayMake
                | PrimOp::ArrayPush
                | PrimOp::ArraySet
                | PrimOp::ArrayConcat
                | PrimOp::ArraySlice
                | PrimOp::SeqMake
                | PrimOp::SeqConcat
                | PrimOp::SeqSlice
                | PrimOp::SeqSliceByKey
                | PrimOp::SeqSort
                | PrimOp::SeqChunkBy
                | PrimOp::SeqOrderedValues
                | PrimOp::SetMake
                | PrimOp::SetInsert
                | PrimOp::SetRemove
                | PrimOp::SetUnion
                | PrimOp::SetInter
                | PrimOp::SetDiff
                | PrimOp::RangeMake { .. }
                | PrimOp::RangeMakeOpen
                | PrimOp::RangeSlice
        ))
    )
}
