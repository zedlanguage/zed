//! Group A1 law replay (Laws 1–3): `IdentityReindex`, `ReindexFusion`, `FamReindexFusion`.

use zed_intern::Interner;
use zed_num::Int;
use zed_zir::{
    ConstVal, EdgeFact, NodeId, NodeKind, NodeRemapInfo, PrimOp, RegionId, RegionKind, ValueId,
    ZirEdgeInvertibility, ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail,
};

use super::guards::{
    compose_certs, is_float_type, is_identity_lambda, is_pure_total_lambda_val, lambda_arity,
    reindex_identity_preserves_repr,
};
use super::index::{
    EmitSite, ReplayBatch, ReplayIndex, collect_prim_nodes, node_span, set_region_results,
};

/// Law 1 (`IdentityReindex`): `reindex(f, id) ≡ f`.
pub(crate) fn replay_identity_reindex(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
) {
    for (_, nid) in collect_prim_nodes(module, batch, PrimOp::Reindex) {
        if !batch.can_fire_one(nid) {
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
        if !ok {
            continue;
        }
        let repl = batch.resolve(inputs[0]);
        batch.substitute(outputs[0], repl);
        batch.mark_dead(nid);
        batch.mark_covered(nid);
    }
}

/// Law 2 (`ReindexFusion`): `reindex(reindex(f, r1), r2) ≡ reindex(f, r2 ∘ r1)`.
pub(crate) fn replay_reindex_fusion(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    interner: &Interner,
    batch: &mut ReplayBatch,
) {
    for (rid, n2) in collect_prim_nodes(module, batch, PrimOp::Reindex) {
        if !batch.can_fire_one(n2) {
            continue;
        }
        let Some(m) = match_reindex_chain(module, idx, rid, n2, batch) else {
            continue;
        };
        let Some(cert) = compose_certs(m.info1.cert.as_ref(), m.info2.cert.as_ref(), interner)
        else {
            continue;
        };
        let site = EmitSite::before(rid, n2, node_span(module, n2));
        let r_comp = emit_composed_unary_lambda(module, batch, site, m.r1, m.r2);
        let (fused_nid, fused_out) = batch.emit_prim(
            module,
            site,
            PrimOp::Reindex,
            &[batch.resolve(m.f_val), r_comp],
            m.out_fact,
        );
        module.remaps.push(NodeRemapInfo {
            node: fused_nid,
            cert: Some(cert),
            may_collide: false,
            ..m.info2
        });
        batch.substitute(m.out_v, fused_out);
        batch.mark_dead(n2);
        if idx.is_single_use(m.inner_val) {
            batch.mark_dead(m.n1);
        }
        batch.mark_covered_pair(n2, m.n1);
    }
}

/// Law 3 (`FamReindexFusion`): `reindex(fam(D, g), r) ≡ fam(r(D), g ∘ r⁻¹)`.
pub(crate) fn replay_fam_reindex_fusion(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, batch, PrimOp::Reindex) {
        if !batch.can_fire_one(nid) {
            continue;
        }
        try_fam_reindex_one(module, idx, batch, rid, nid);
    }
}

struct FamReindexMatch {
    slope: Int,
    offset: Int,
    fam_val: ValueId,
    out_v: ValueId,
    fam_nid: NodeId,
    out_fact: EdgeFact,
    site: EmitSite,
}

fn try_fam_reindex_one(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    rid: RegionId,
    nid: NodeId,
) {
    let Some(m) = match_fam_reindex(module, idx, batch, rid, nid) else {
        return;
    };
    let (fused, consume_fam) = match module.nodes.get(m.fam_nid).map(|n| n.kind) {
        Some(NodeKind::Prim(PrimOp::MapMake)) => {
            (fuse_map_make_affine(module, idx, batch, &m), true)
        }
        Some(NodeKind::Lambda { .. }) => (fuse_lambda_affine(module, idx, batch, &m), false),
        _ => (None, false),
    };
    let Some(new_val) = fused else {
        return;
    };
    batch.substitute(m.out_v, new_val);
    batch.mark_dead(nid);
    if consume_fam && idx.is_single_use(m.fam_val) {
        batch.mark_dead(m.fam_nid);
    }
    batch.mark_covered_pair(nid, m.fam_nid);
}

fn match_fam_reindex(
    module: &ZirModule,
    idx: &ReplayIndex,
    batch: &ReplayBatch,
    rid: RegionId,
    nid: NodeId,
) -> Option<FamReindexMatch> {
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
    let out_fact = module.edge_fact(outputs[0]).cloned().unwrap_or_default();
    (batch.can_fire_pair(nid, fam_nid) && !is_float_type(&out_fact.ty)).then(|| FamReindexMatch {
        slope: slope.clone(),
        offset: offset.clone(),
        fam_val: inputs[0],
        out_v: outputs[0],
        fam_nid,
        out_fact,
        site: EmitSite::before(rid, nid, node_span(module, nid)),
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
    idx: &ReplayIndex,
    rid: RegionId,
    n2: NodeId,
    batch: &ReplayBatch,
) -> Option<ReindexChain> {
    let info2 = idx.remap_of(module, n2)?.clone();
    let (in2, out2) = (module.node_inputs(n2)?, module.node_outputs(n2)?);
    let n1 = (is_plain_reindex(&info2) && in2.len() == 2 && out2.len() == 1)
        .then(|| idx.producer(in2[0]))
        .flatten()?;
    let info1 = idx.remap_of(module, n1)?.clone();
    let in1 = module.node_inputs(n1)?;
    let ok = batch.can_fire_pair(n2, n1)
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

fn fuse_map_make_affine(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    m: &FamReindexMatch,
) -> Option<ValueId> {
    let fam_in = module.node_inputs(m.fam_nid)?.to_vec();
    if fam_in.len() % 2 != 0 {
        return None;
    }
    let mut mapped_pairs = Vec::with_capacity(fam_in.len() / 2);
    for &[k_vid, v_vid] in fam_in.as_chunks::<2>().0 {
        let ConstVal::Int(k) = idx.const_of(module, k_vid)? else {
            return None;
        };
        mapped_pairs.push((m.slope.mul(k).add(&m.offset), batch.resolve(v_vid)));
    }
    let mut pairs = Vec::with_capacity(fam_in.len());
    for (new_k, v_val) in mapped_pairs {
        let (_, k_val) = batch.emit_const(
            module,
            m.site,
            ConstVal::Int(new_k),
            EdgeFact::typed(ZirType::Int),
        );
        pairs.push(k_val);
        pairs.push(v_val);
    }
    Some(
        batch
            .emit_prim(module, m.site, PrimOp::MapMake, &pairs, m.out_fact.clone())
            .1,
    )
}

fn fuse_lambda_affine(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    m: &FamReindexMatch,
) -> Option<ValueId> {
    if !is_pure_total_lambda_val(module, idx, m.fam_val)
        || lambda_arity(module, idx, m.fam_val) != Some((1, 1))
        || (m.slope != Int::one() && m.slope != Int::from(-1))
    {
        return None;
    }
    let cap_fam = batch.resolve(m.fam_val);
    let fam_fact = module.edge_fact(cap_fam).cloned().unwrap_or_default();
    let (body, params) = batch.create_region(
        module,
        RegionKind::Lambda,
        &[EdgeFact::typed(ZirType::Int), fam_fact],
    );
    let body_site = EmitSite::append(body, m.site.span);
    let (_, off_v) = batch.emit_const(
        module,
        body_site,
        ConstVal::Int(m.offset.clone()),
        EdgeFact::typed(ZirType::Int),
    );
    let (_, shifted) = batch.emit_prim(
        module,
        body_site,
        PrimOp::Sub,
        &[params[0], off_v],
        EdgeFact::typed(ZirType::Int),
    );
    let inv_k = if m.slope == Int::from(-1) {
        batch
            .emit_prim(
                module,
                body_site,
                PrimOp::Neg,
                &[shifted],
                EdgeFact::typed(ZirType::Int),
            )
            .1
    } else {
        shifted
    };
    let (_, res) =
        batch.emit_apply_indirect(module, body_site, &[params[1], inv_k], EdgeFact::default());
    set_region_results(module, body, vec![res]);
    Some(
        batch
            .emit_lambda(
                module,
                m.site,
                body,
                &[cap_fam],
                (vec![ZirType::Int], vec![ZirType::Unknown]),
            )
            .1,
    )
}

/// Emits closed-over composition `λx. second_fn(first_fn(x))`.
pub(crate) fn emit_composed_unary_lambda(
    module: &mut ZirModule,
    batch: &mut ReplayBatch,
    site: EmitSite,
    first_fn: ValueId,
    second_fn: ValueId,
) -> ValueId {
    let (f1, f2) = (batch.resolve(first_fn), batch.resolve(second_fn));
    let f1_fact = module.edge_fact(f1).cloned().unwrap_or_default();
    let f2_fact = module.edge_fact(f2).cloned().unwrap_or_default();
    let (body, params) = batch.create_region(
        module,
        RegionKind::Lambda,
        &[EdgeFact::default(), f1_fact, f2_fact],
    );
    let body_site = EmitSite::append(body, site.span);
    let (_, mid) = batch.emit_apply_indirect(
        module,
        body_site,
        &[params[1], params[0]],
        EdgeFact::default(),
    );
    let (_, res) =
        batch.emit_apply_indirect(module, body_site, &[params[2], mid], EdgeFact::default());
    set_region_results(module, body, vec![res]);
    batch
        .emit_lambda(
            module,
            site,
            body,
            &[f1, f2],
            (vec![ZirType::Unknown], vec![ZirType::Unknown]),
        )
        .1
}

pub(crate) fn emit_composed_key_only_pred(
    module: &mut ZirModule,
    batch: &mut ReplayBatch,
    site: EmitSite,
    key_fn: ValueId,
    pred_fn: ValueId,
) -> ValueId {
    let (k_cap, p_cap) = (batch.resolve(key_fn), batch.resolve(pred_fn));
    let k_fact = module.edge_fact(k_cap).cloned().unwrap_or_default();
    let p_fact = module.edge_fact(p_cap).cloned().unwrap_or_default();
    let (body, params) = batch.create_region(
        module,
        RegionKind::Lambda,
        &[EdgeFact::default(), EdgeFact::default(), k_fact, p_fact],
    );
    let body_site = EmitSite::append(body, site.span);
    let (_, rk) = batch.emit_apply_indirect(
        module,
        body_site,
        &[params[2], params[0]],
        EdgeFact::default(),
    );
    let (_, res) = batch.emit_apply_indirect(
        module,
        body_site,
        &[params[3], rk, params[1]],
        EdgeFact::typed(ZirType::Bool),
    );
    set_region_results(module, body, vec![res]);
    batch
        .emit_lambda(
            module,
            site,
            body,
            &[k_cap, p_cap],
            (
                vec![ZirType::Unknown, ZirType::Unknown],
                vec![ZirType::Bool],
            ),
        )
        .1
}
