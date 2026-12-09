//! Group A2 law replay (Laws 4–6): `DiscardIdentityFusion`,
//! `DiscardReindexCommutation`, and `DisjointUnionDistribution`.

use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, NodeId, NodeKind, NodeRemapInfo, PrimOp, RegionId, RegionKind, ValueId,
    ZirModule, ZirType,
};

use super::clone::is_key_only_binary_pred;
use super::group_a1::{emit_composed_key_only_pred, emit_composed_unary_lambda};
use super::guards::{
    is_bool_selector_lambda, is_pure_total_lambda_val, is_pure_total_node, is_pure_total_region,
    lambda_arity, lambda_body_of, region_cannot_fail,
};
use super::index::{
    EmitSite, ReplayBatch, ReplayIndex, collect_prim_nodes, node_span, set_region_results,
};

/// Law 4 (`DiscardIdentityFusion`): `discard(f, true) ≡ f` and
/// `discard(discard(f, p), q) ≡ discard(f, p ∧ q)`.
pub(crate) fn replay_discard_identity_fusion(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, batch, PrimOp::Discard) {
        if !batch.can_fire_one(nid) {
            continue;
        }
        let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
        let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
        if inputs.len() != 2 || outputs.len() != 1 {
            continue;
        }
        if lambda_returns_const_bool(module, idx, inputs[1]) == Some(true)
            && discard_identity_preserves_repr(module, idx, inputs[0], outputs[0])
        {
            let repl = batch.resolve(inputs[0]);
            batch.substitute(outputs[0], repl);
            batch.mark_dead(nid);
            batch.mark_covered(nid);
            continue;
        }
        try_fuse_discard_pair(
            module,
            idx,
            batch,
            rid,
            nid,
            (inputs[0], inputs[1], outputs[0]),
        );
    }
}

/// Law 5 (`DiscardReindexCommutation`):
/// `discard(reindex(f, r, v'), p) ≡ reindex(discard(f, p ∘ r), r, v')`.
pub(crate) fn replay_discard_reindex_commutation(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
) {
    for (rid, n_disc) in collect_prim_nodes(module, batch, PrimOp::Discard) {
        if !batch.can_fire_one(n_disc) {
            continue;
        }
        try_commute_discard_reindex(module, idx, batch, rid, n_disc);
    }
}

/// Law 6 (`DisjointUnionDistribution`): `op(A ⊔ B) ≡ op(A) ⊔ op(B)` for linear
/// `Reindex` and `Discard` over `ArrayConcat` / `SeqConcat` / `SetUnion`.
pub(crate) fn replay_disjoint_union_distribution(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
) {
    let mut candidates = collect_prim_nodes(module, batch, PrimOp::Reindex);
    candidates.extend(collect_prim_nodes(module, batch, PrimOp::Discard));
    for (rid, nid) in candidates {
        if !batch.can_fire_one(nid) {
            continue;
        }
        try_distribute_over_union(module, idx, batch, rid, nid);
    }
}

struct CommuteMatch {
    n_reidx: NodeId,
    d_in: Vec<ValueId>,
    d_out: ValueId,
    r_in: Vec<ValueId>,
    d_info: NodeRemapInfo,
    r_info: NodeRemapInfo,
    key_only_2: bool,
    sp_d: Span,
    sp_r: Span,
}

fn try_commute_discard_reindex(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    rid: RegionId,
    n_disc: NodeId,
) {
    let Some(m) = match_discard_reindex(module, idx, batch, rid, n_disc) else {
        return;
    };
    let f_val = batch.resolve(m.r_in[0]);
    let site_d = EmitSite::before(rid, n_disc, m.sp_d);
    let new_pred = if m.key_only_2 {
        emit_composed_key_only_pred(module, batch, site_d, m.r_in[1], m.d_in[1])
    } else if let Some(&v_fn) = m.r_in.get(2) {
        emit_composed_unary_lambda(module, batch, site_d, v_fn, m.d_in[1])
    } else {
        batch.resolve(m.d_in[1])
    };
    let f_fact = module.edge_fact(f_val).cloned().unwrap_or_default();
    let (new_d_nid, new_d_out) =
        batch.emit_prim(module, site_d, PrimOp::Discard, &[f_val, new_pred], f_fact);
    module.remaps.push(NodeRemapInfo {
        node: new_d_nid,
        ..m.d_info
    });
    let mut new_r_in = vec![new_d_out, batch.resolve(m.r_in[1])];
    new_r_in.extend(m.r_in.get(2).map(|&v| batch.resolve(v)));
    let out_fact = module.edge_fact(m.d_out).cloned().unwrap_or_default();
    let site_r = EmitSite::before(rid, n_disc, m.sp_r);
    let (new_r_nid, new_r_out) =
        batch.emit_prim(module, site_r, PrimOp::Reindex, &new_r_in, out_fact);
    module.remaps.push(NodeRemapInfo {
        node: new_r_nid,
        ..m.r_info
    });
    batch.substitute(m.d_out, new_r_out);
    batch.mark_dead(n_disc);
    if idx.is_single_use(m.d_in[0]) {
        batch.mark_dead(m.n_reidx);
    }
    batch.mark_covered_pair(n_disc, m.n_reidx);
}

fn match_discard_reindex(
    module: &ZirModule,
    idx: &ReplayIndex,
    batch: &ReplayBatch,
    rid: RegionId,
    n_disc: NodeId,
) -> Option<CommuteMatch> {
    let d_in = module.node_inputs(n_disc).unwrap_or(&[]).to_vec();
    let d_out = module.node_outputs(n_disc).unwrap_or(&[]).to_vec();
    if d_in.len() != 2 || d_out.len() != 1 || !is_bool_selector_lambda(module, idx, d_in[1]) {
        return None;
    }
    let n_reidx = idx.producer(d_in[0])?;
    let r_info = idx.remap_of(module, n_reidx)?.clone();
    let d_info = idx.remap_of(module, n_disc)?.clone();
    let r_in = module.node_inputs(n_reidx)?.to_vec();
    let pred_arity = lambda_arity(module, idx, d_in[1]);
    let key_only_2 = pred_arity == Some((2, 1)) && is_key_only_binary_pred(module, idx, d_in[1]);
    let val_only_1 = pred_arity == Some((1, 1));
    let val_fn_safe = r_in.get(2).is_none_or(|&vf| {
        lambda_arity(module, idx, vf) == Some((1, 1))
            && lambda_body_of(module, idx, vf).is_some_and(|b| region_cannot_fail(module, idx, b))
    });
    let eligible = batch.can_fire_pair(n_disc, n_reidx)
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
        && val_fn_safe;
    eligible.then(|| CommuteMatch {
        n_reidx,
        d_in,
        d_out: d_out[0],
        r_in,
        d_info,
        r_info,
        key_only_2,
        sp_d: node_span(module, n_disc),
        sp_r: node_span(module, n_reidx),
    })
}

fn discard_identity_preserves_repr(
    module: &ZirModule,
    idx: &ReplayIndex,
    src: ValueId,
    out: ValueId,
) -> bool {
    let prod = idx
        .producer(src)
        .and_then(|p| module.nodes.get(p))
        .map(|n| n.kind);
    let non_coll = |bad_set: bool| {
        !matches!(
            prod,
            Some(NodeKind::Prim(
                PrimOp::ArrayMake | PrimOp::SeqMake | PrimOp::RangeMake { .. }
            ))
        ) && !matches!(
            (bad_set, prod),
            (true, Some(NodeKind::Prim(PrimOp::SetMake)))
                | (false, Some(NodeKind::Prim(PrimOp::MapMake)))
        )
    };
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
        (Some(ZirType::Map(_, _)), Some(ZirType::Map(_, _))) => non_coll(true),
        (Some(ZirType::Set(_)), Some(ZirType::Set(_))) => non_coll(false),
        _ => false,
    }
}

fn lambda_returns_const_bool(module: &ZirModule, idx: &ReplayIndex, val: ValueId) -> Option<bool> {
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

struct DiscardPairMatch {
    n1: NodeId,
    in1: Vec<ValueId>,
    info2: NodeRemapInfo,
    arity: usize,
    sp1: Span,
    sp2: Span,
}

fn try_fuse_discard_pair(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    rid: RegionId,
    n2: NodeId,
    io: (ValueId, ValueId, ValueId),
) {
    let (src, q_fn, out_v) = io;
    let Some(m) = match_discard_pair(module, idx, batch, rid, n2, (src, q_fn)) else {
        return;
    };
    let pq_lam = emit_conj_pred_lambda(
        module,
        batch,
        EmitSite::before(rid, n2, m.sp2),
        (m.in1[1], q_fn),
        m.arity,
        m.sp1,
    );
    let out_fact = module.edge_fact(out_v).cloned().unwrap_or_default();
    let (fused_nid, fused_out) = batch.emit_prim(
        module,
        EmitSite::before(rid, n2, m.sp2),
        PrimOp::Discard,
        &[batch.resolve(m.in1[0]), pq_lam],
        out_fact,
    );
    module.remaps.push(NodeRemapInfo {
        node: fused_nid,
        ..m.info2
    });
    batch.substitute(out_v, fused_out);
    batch.mark_dead(n2);
    if idx.is_single_use(src) {
        batch.mark_dead(m.n1);
    }
    batch.mark_covered_pair(n2, m.n1);
}

fn match_discard_pair(
    module: &ZirModule,
    idx: &ReplayIndex,
    batch: &ReplayBatch,
    rid: RegionId,
    n2: NodeId,
    pair_in: (ValueId, ValueId),
) -> Option<DiscardPairMatch> {
    let (src, q_fn) = pair_in;
    let n1 = idx.producer(src)?;
    if !batch.can_fire_pair(n2, n1)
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
        && is_bool_selector_lambda(module, idx, q_fn);
    ok.then(|| DiscardPairMatch {
        n1,
        in1,
        info2,
        arity,
        sp1: node_span(module, n1),
        sp2: node_span(module, n2),
    })
}

fn emit_conj_pred_lambda(
    module: &mut ZirModule,
    batch: &mut ReplayBatch,
    site: EmitSite,
    preds: (ValueId, ValueId),
    arity: usize,
    sp1: Span,
) -> ValueId {
    let (p_cap, q_cap) = (batch.resolve(preds.0), batch.resolve(preds.1));
    let mut p_facts = vec![EdgeFact::default(); arity];
    p_facts.push(module.edge_fact(p_cap).cloned().unwrap_or_default());
    p_facts.push(module.edge_fact(q_cap).cloned().unwrap_or_default());
    let (body, params) = batch.create_region(module, RegionKind::Lambda, &p_facts);
    let mut p_args = vec![params[arity]];
    p_args.extend_from_slice(&params[..arity]);
    let (_, p_res) = batch.emit_apply_indirect(
        module,
        EmitSite::append(body, sp1),
        &p_args,
        EdgeFact::typed(ZirType::Bool),
    );
    let mut q_args = vec![params[arity + 1]];
    q_args.extend_from_slice(&params[..arity]);
    let body_site = EmitSite::append(body, site.span);
    let (_, q_res) =
        batch.emit_apply_indirect(module, body_site, &q_args, EdgeFact::typed(ZirType::Bool));
    let (_, conj) = batch.emit_prim(
        module,
        body_site,
        PrimOp::And,
        &[p_res, q_res],
        EdgeFact::typed(ZirType::Bool),
    );
    set_region_results(module, body, vec![conj]);
    batch
        .emit_lambda(
            module,
            site,
            body,
            &[p_cap, q_cap],
            (vec![ZirType::Unknown; arity], vec![ZirType::Bool]),
        )
        .1
}

fn try_distribute_over_union(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    rid: RegionId,
    nid: NodeId,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let Some((op, info, u_nid, u_op)) =
        match_union_dist(module, idx, batch, rid, nid, (&inputs, &outputs))
    else {
        return;
    };
    let u_in = module.node_inputs(u_nid).unwrap_or(&[]).to_vec();
    if u_in.len() != 2 {
        return;
    }
    let out_fact = module.edge_fact(outputs[0]).cloned().unwrap_or_default();
    let mut a_args = vec![batch.resolve(u_in[0])];
    let mut b_args = vec![batch.resolve(u_in[1])];
    for &fn_v in inputs.iter().skip(1) {
        let rv = batch.resolve(fn_v);
        batch.downgrade_unique(module, rv);
        a_args.push(rv);
        b_args.push(rv);
    }
    if !idx.is_single_use(inputs[0]) {
        batch.downgrade_unique(module, a_args[0]);
        batch.downgrade_unique(module, b_args[0]);
    }
    let site_n = EmitSite::before(rid, nid, node_span(module, nid));
    let site_u = EmitSite::before(rid, nid, node_span(module, u_nid));
    let (na, va) = batch.emit_prim(module, site_n, op, &a_args, out_fact.clone());
    let (nb, vb) = batch.emit_prim(module, site_n, op, &b_args, out_fact.clone());
    module.remaps.push(NodeRemapInfo {
        node: na,
        ..info.clone()
    });
    module.remaps.push(NodeRemapInfo { node: nb, ..info });
    let (_, merged) = batch.emit_prim(module, site_u, u_op, &[va, vb], out_fact);
    batch.substitute(outputs[0], merged);
    batch.mark_dead(nid);
    if idx.is_single_use(inputs[0]) {
        batch.mark_dead(u_nid);
    }
    batch.mark_covered_pair(nid, u_nid);
}

fn match_union_dist(
    module: &ZirModule,
    idx: &ReplayIndex,
    batch: &ReplayBatch,
    rid: RegionId,
    nid: NodeId,
    io: (&[ValueId], &[ValueId]),
) -> Option<(PrimOp, NodeRemapInfo, NodeId, PrimOp)> {
    let (inputs, outputs) = io;
    let NodeKind::Prim(op) = module.nodes.get(nid)?.kind else {
        return None;
    };
    let info = idx.remap_of(module, nid)?.clone();
    let u_nid = (inputs.len() >= 2
        && outputs.len() == 1
        && !info.may_collide
        && inputs
            .iter()
            .skip(1)
            .all(|&f| is_pure_total_lambda_val(module, idx, f)))
    .then(|| idx.producer(inputs[0]))
    .flatten()?;
    let NodeKind::Prim(u_op @ (PrimOp::ArrayConcat | PrimOp::SeqConcat | PrimOp::SetUnion)) =
        module.nodes.get(u_nid)?.kind
    else {
        return None;
    };
    (batch.can_fire_pair(nid, u_nid)
        && module.nodes.get(u_nid)?.region == rid
        && is_pure_total_node(module, idx, u_nid)
        && position_free(module, idx, op, u_op, inputs))
    .then_some((op, info, u_nid, u_op))
}

/// Concatenation shifts every right-operand position by the left length, so
/// over `ArrayConcat` / `SeqConcat` only a value-only `Discard` predicate
/// distributes; `SetUnion` keys are the elements themselves.
fn position_free(
    module: &ZirModule,
    idx: &ReplayIndex,
    op: PrimOp,
    u_op: PrimOp,
    inputs: &[ValueId],
) -> bool {
    u_op == PrimOp::SetUnion
        || (op == PrimOp::Discard
            && inputs.len() == 2
            && lambda_arity(module, idx, inputs[1]) == Some((1, 1)))
}
