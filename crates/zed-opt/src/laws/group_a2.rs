//! Group A2 laws (Laws 4–6): `DiscardIdentityFusion`, `DiscardReindexCommutation`,
//! and `DisjointUnionDistribution`.

use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{
    ConstVal, EdgeFact, NodeId, NodeKind, NodeRemapInfo, PrimOp, RegionId, RegionKind, ValueId,
    ZirModule, ZirType,
};

use super::clone::{is_key_only_binary_pred, node_span, set_region_results};
use super::group_a1::collect_prim_nodes;
use super::group_a3::emit_composed_unary_lambda;
use super::guards::{
    debug_filter_allows, is_bool_selector_lambda, is_pure_total_lambda_val, is_pure_total_region,
    lambda_arity, lambda_body_of, region_cannot_fail,
};
use super::index::{ModuleIndex, RewriteBatch};
use super::{LawConfig, LawWitnessDetail};

/// Law 4 (`DiscardIdentityFusion`): `discard(f, true) ≡ f` and
/// `discard(discard(f, p), q) ≡ discard(f, p ∧ q)`.
pub(crate) fn apply_discard_identity_fusion(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, PrimOp::Discard) {
        if !batch.can_visit(nid) {
            continue;
        }
        let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
        let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        if inputs.len() != 2 || outputs.len() != 1 {
            continue;
        }
        let sp = node_span(module, nid);
        if lambda_returns_const_bool(module, idx, inputs[1]) == Some(true)
            && discard_identity_preserves_repr(module, idx, inputs[0], outputs[0])
        {
            if !debug_filter_allows(AlgebraLawId::DiscardIdentityFusion, &[sp], config) {
                continue;
            }
            let repl = batch.resolve(inputs[0]);
            batch.substitute(outputs[0], repl);
            batch.mark_dead(nid);
            batch.record_fire(
                nid,
                AlgebraLawId::DiscardIdentityFusion,
                LawWitnessDetail::Substitute {
                    node: nid.0,
                    replacement: repl.0,
                },
                None,
            );
            continue;
        }
        try_fuse_discard_pair(
            module, idx, config, batch, rid, nid, inputs[0], inputs[1], outputs[0], sp,
        );
    }
}

/// Law 5 (`DiscardReindexCommutation`):
/// `discard(reindex(f, r, v'), p) ≡ reindex(discard(f, p ∘ r), r, v')`
/// (STRICTLY requires pure total `v'` so failing `v'` on discarded keys is never dropped).
pub(crate) fn apply_discard_reindex_commutation(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for (rid, n_disc) in collect_prim_nodes(module, PrimOp::Discard) {
        if !batch.can_visit(n_disc) {
            continue;
        }
        try_commute_discard_reindex(module, idx, config, batch, rid, n_disc);
    }
}

fn try_commute_discard_reindex(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
    rid: RegionId,
    n_disc: NodeId,
) {
    let d_in = module.node_inputs(n_disc).unwrap_or(&[]).to_vec();
    let d_out = module.node_outputs(n_disc).unwrap_or(&[]).to_vec();
    let Some((n_reidx, r_info, d_info)) =
        (d_in.len() == 2 && d_out.len() == 1 && is_bool_selector_lambda(module, idx, d_in[1]))
            .then(|| {
                let nr = idx.producer(d_in[0])?;
                Some((
                    nr,
                    idx.remap_of(module, nr)?.clone(),
                    idx.remap_of(module, n_disc)?.clone(),
                ))
            })
            .flatten()
    else {
        return;
    };
    let r_in = module.node_inputs(n_reidx).unwrap_or(&[]).to_vec();
    let (sp_d, sp_r) = (node_span(module, n_disc), node_span(module, n_reidx));
    let pred_arity = lambda_arity(module, idx, d_in[1]);
    let key_only_2 = pred_arity == Some((2, 1)) && is_key_only_binary_pred(module, idx, d_in[1]);
    let val_only_1 = pred_arity == Some((1, 1));
    let val_fn_safe = r_in.get(2).is_none_or(|&vf| {
        lambda_arity(module, idx, vf) == Some((1, 1))
            && lambda_body_of(module, idx, vf).is_some_and(|b| region_cannot_fail(module, idx, b))
    });
    let eligible = !batch.is_dead(n_reidx)
        && module
            .nodes
            .get(n_reidx)
            .is_some_and(|n| n.region == rid && matches!(n.kind, NodeKind::Prim(PrimOp::Reindex)))
        && !r_info.may_collide
        && !d_info.may_collide
        && r_in.len() >= 2
        && (key_only_2 || val_only_1)
        && is_pure_total_lambda_val(module, idx, r_in[1])
        && lambda_arity(module, idx, r_in[1]) == Some((1, 1))
        && val_fn_safe
        && debug_filter_allows(
            AlgebraLawId::DiscardReindexCommutation,
            &[sp_r, sp_d],
            config,
        );
    if !eligible {
        return;
    }
    emit_commuted_discard_reindex(
        module, idx, batch, rid, n_disc, n_reidx, &d_in, d_out[0], &r_in, d_info, r_info,
        key_only_2, sp_d, sp_r,
    );
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits commuted Discard-before-Reindex nodes and updates remap metadata"
)]
fn emit_commuted_discard_reindex(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    rid: RegionId,
    n_disc: NodeId,
    n_reidx: NodeId,
    d_in: &[ValueId],
    d_out: ValueId,
    r_in: &[ValueId],
    d_info: NodeRemapInfo,
    r_info: NodeRemapInfo,
    key_only_2: bool,
    sp_d: Span,
    sp_r: Span,
) {
    let f_val = batch.resolve(r_in[0]);
    let new_pred = if key_only_2 {
        emit_composed_key_only_pred(module, batch, rid, n_disc, r_in[1], d_in[1], sp_d)
    } else if let Some(&v_fn) = r_in.get(2) {
        emit_composed_unary_lambda(module, batch, rid, n_disc, v_fn, d_in[1], sp_d)
    } else {
        batch.resolve(d_in[1])
    };
    let f_fact = module.edge_fact(f_val).cloned().unwrap_or_default();
    let (new_d_nid, new_d_out) = batch.emit_prim(
        module,
        rid,
        Some(n_disc),
        PrimOp::Discard,
        &[f_val, new_pred],
        f_fact,
        sp_d,
    );
    module.remaps.push(NodeRemapInfo {
        node: new_d_nid,
        ..d_info
    });
    let mut new_r_in = vec![new_d_out, batch.resolve(r_in[1])];
    new_r_in.extend(r_in.get(2).map(|&v| batch.resolve(v)));
    let out_fact = module.edge_fact(d_out).cloned().unwrap_or_default();
    let (new_r_nid, new_r_out) = batch.emit_prim(
        module,
        rid,
        Some(n_disc),
        PrimOp::Reindex,
        &new_r_in,
        out_fact,
        sp_r,
    );
    module.remaps.push(NodeRemapInfo {
        node: new_r_nid,
        ..r_info
    });
    batch.substitute(d_out, new_r_out);
    batch.mark_dead(n_disc);
    batch.add_matched(n_reidx);
    if idx.is_single_use(d_in[0]) {
        batch.mark_dead(n_reidx);
    }
    batch.record_fire(
        n_disc,
        AlgebraLawId::DiscardReindexCommutation,
        LawWitnessDetail::Distribute {
            root: n_disc.0,
            child: n_reidx.0,
        },
        None,
    );
}

fn discard_identity_preserves_repr(
    module: &ZirModule,
    idx: &ModuleIndex,
    src: ValueId,
    out: ValueId,
) -> bool {
    let prod_kind = idx
        .producer(src)
        .and_then(|p| module.nodes.get(p))
        .map(|n| n.kind);
    let tys = (
        module.edge_fact(src).map(|f| &f.ty),
        module.edge_fact(out).map(|f| &f.ty),
    );
    // A top-down discard rebuilds nested collections (a nested `Range` or
    // `Set` becomes a `Map`), so dropping it needs identical types.
    if tys.0 != tys.1 {
        return false;
    }
    match tys {
        (Some(ZirType::Map(_, _)), Some(ZirType::Map(_, _))) => !matches!(
            prod_kind,
            Some(NodeKind::Prim(
                PrimOp::ArrayMake | PrimOp::SeqMake | PrimOp::SetMake | PrimOp::RangeMake { .. }
            ))
        ),
        (Some(ZirType::Set(_)), Some(ZirType::Set(_))) => !matches!(
            prod_kind,
            Some(NodeKind::Prim(
                PrimOp::ArrayMake | PrimOp::SeqMake | PrimOp::MapMake | PrimOp::RangeMake { .. }
            ))
        ),
        _ => false,
    }
}

fn lambda_returns_const_bool(module: &ZirModule, idx: &ModuleIndex, val: ValueId) -> Option<bool> {
    let prod = idx.producer(val)?;
    let NodeKind::Lambda { body, .. } = module.nodes.get(prod)?.kind else {
        return None;
    };
    if !is_pure_total_region(module, idx, body) {
        return None;
    }
    let reg = module.regions.get(body)?;
    if reg.results.len() != 1 {
        return None;
    }
    match idx.const_of(module, reg.results[0])? {
        ConstVal::Bool(b) => Some(*b),
        _ => None,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "discard-pair matcher validates region, remap metadata, and predicate arity"
)]
fn match_discard_pair(
    module: &ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &RewriteBatch,
    rid: RegionId,
    n2: NodeId,
    src: ValueId,
    q_fn: ValueId,
    sp2: Span,
) -> Option<(NodeId, Vec<ValueId>, NodeRemapInfo, usize, Span)> {
    let n1 = idx.producer(src)?;
    if batch.is_dead(n1)
        || module.nodes.get(n1).is_none_or(|n| n.region != rid)
        || !matches!(
            module.nodes.get(n1).map(|n| n.kind),
            Some(NodeKind::Prim(PrimOp::Discard))
        )
    {
        return None;
    }
    let in1 = module.node_inputs(n1)?.to_vec();
    let info1 = idx.remap_of(module, n1)?.clone();
    let info2 = idx.remap_of(module, n2)?.clone();
    let sp1 = node_span(module, n1);
    let arity = match (
        lambda_arity(module, idx, in1.get(1).copied()?),
        lambda_arity(module, idx, q_fn),
    ) {
        (Some((a, 1)), Some((b, 1))) if a == b && (a == 1 || a == 2) => a,
        _ => return None,
    };
    let ok = in1.len() == 2
        && !info1.may_collide
        && !info2.may_collide
        && info1.op == info2.op
        && info1.empty_level_policy == info2.empty_level_policy
        && is_bool_selector_lambda(module, idx, in1[1])
        && is_bool_selector_lambda(module, idx, q_fn)
        && debug_filter_allows(AlgebraLawId::DiscardIdentityFusion, &[sp1, sp2], config);
    ok.then_some((n1, in1, info2, arity, sp1))
}

#[expect(
    clippy::too_many_arguments,
    reason = "discard-pair fusion helper receives decoded outer discard fields"
)]
fn try_fuse_discard_pair(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
    rid: RegionId,
    n2: NodeId,
    src: ValueId,
    q_fn: ValueId,
    out_v: ValueId,
    sp2: Span,
) {
    let Some((n1, in1, info2, arity, sp1)) =
        match_discard_pair(module, idx, config, batch, rid, n2, src, q_fn, sp2)
    else {
        return;
    };
    let pq_lam = emit_conj_pred_lambda(module, batch, rid, n2, in1[1], q_fn, arity, sp1, sp2);
    let out_fact = module.edge_fact(out_v).cloned().unwrap_or_default();
    let (fused_nid, fused_out) = batch.emit_prim(
        module,
        rid,
        Some(n2),
        PrimOp::Discard,
        &[batch.resolve(in1[0]), pq_lam],
        out_fact,
        sp2,
    );
    module.remaps.push(NodeRemapInfo {
        node: fused_nid,
        ..info2
    });
    batch.substitute(out_v, fused_out);
    batch.mark_dead(n2);
    batch.add_matched(n1);
    if idx.is_single_use(src) {
        batch.mark_dead(n1);
    }
    batch.record_fire(
        n2,
        AlgebraLawId::DiscardIdentityFusion,
        LawWitnessDetail::Fuse {
            outer: n2.0,
            inner: n1.0,
        },
        None,
    );
}

#[expect(
    clippy::too_many_arguments,
    reason = "predicate conjunction lambda builder preserves 1-arg or 2-arg predicate arity"
)]
fn emit_conj_pred_lambda(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    p_fn: ValueId,
    q_fn: ValueId,
    arity: usize,
    sp1: Span,
    sp2: Span,
) -> ValueId {
    let (p_cap, q_cap) = (batch.resolve(p_fn), batch.resolve(q_fn));
    let mut p_facts = vec![EdgeFact::default(); arity];
    p_facts.push(module.edge_fact(p_cap).cloned().unwrap_or_default());
    p_facts.push(module.edge_fact(q_cap).cloned().unwrap_or_default());
    let (body, params) = batch.create_region(module, RegionKind::Lambda, &p_facts);
    let mut p_args = vec![params[arity]];
    p_args.extend_from_slice(&params[..arity]);
    let (_, p_res) = batch.emit_apply_indirect(
        module,
        body,
        None,
        &p_args,
        EdgeFact::typed(ZirType::Bool),
        sp1,
    );
    let mut q_args = vec![params[arity + 1]];
    q_args.extend_from_slice(&params[..arity]);
    let (_, q_res) = batch.emit_apply_indirect(
        module,
        body,
        None,
        &q_args,
        EdgeFact::typed(ZirType::Bool),
        sp2,
    );
    let (_, conj) = batch.emit_prim(
        module,
        body,
        None,
        PrimOp::And,
        &[p_res, q_res],
        EdgeFact::typed(ZirType::Bool),
        sp2,
    );
    set_region_results(module, body, vec![conj]);
    batch
        .emit_lambda(
            module,
            rid,
            Some(anchor),
            body,
            &[p_cap, q_cap],
            vec![ZirType::Unknown; arity],
            vec![ZirType::Bool],
            sp2,
        )
        .1
}

fn emit_composed_key_only_pred(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    key_fn: ValueId,
    pred_fn: ValueId,
    span: Span,
) -> ValueId {
    let (k_cap, p_cap) = (batch.resolve(key_fn), batch.resolve(pred_fn));
    let k_fact = module.edge_fact(k_cap).cloned().unwrap_or_default();
    let p_fact = module.edge_fact(p_cap).cloned().unwrap_or_default();
    let (body, params) = batch.create_region(
        module,
        RegionKind::Lambda,
        &[EdgeFact::default(), EdgeFact::default(), k_fact, p_fact],
    );
    let (_, rk) = batch.emit_apply_indirect(
        module,
        body,
        None,
        &[params[2], params[0]],
        EdgeFact::default(),
        span,
    );
    let (_, res) = batch.emit_apply_indirect(
        module,
        body,
        None,
        &[params[3], rk, params[1]],
        EdgeFact::typed(ZirType::Bool),
        span,
    );
    set_region_results(module, body, vec![res]);
    batch
        .emit_lambda(
            module,
            rid,
            Some(anchor),
            body,
            &[k_cap, p_cap],
            vec![ZirType::Unknown, ZirType::Unknown],
            vec![ZirType::Bool],
            span,
        )
        .1
}
