//! Law 22 (`PredicatePushdown`): outer-join-safe predicate pushdown into inner
//! `Join3` inputs with side-typed 2-arg wrapper predicates.

use zed_ds::Id;
use zed_hash::FxHashMap;
use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{
    AliasClass, EdgeFact, NodeId, NodeKind, NodeRemapInfo, PrimOp, RegionId, RegionKind, ValueId,
    ZirModule, ZirType,
};

use super::clone::{clone_region_tree, is_key_only_binary_pred, node_span};
use super::group_a1::collect_prim_nodes;
use super::group_b2::const_i64;
use super::guards::{debug_filter_allows, is_pure_total_lambda_val, lambda_arity};
use super::index::{ModuleIndex, RewriteBatch};
use super::linear::{POLICY_DROP, POLICY_KEEP, decode_join3_flags};
use super::{LawConfig, LawWitnessDetail};

/// Law 22 (`PredicatePushdown`): `discard(join3(L, R, inner), p) ≡ join3(discard(L, p), discard(R, p), inner)`.
///
/// STRICTLY refuses pushdown across any outer `#keep` join (`lp == Keep || rp == Keep`),
/// `#assertEmpty`, or handler-bearing `Join3`.
pub(crate) fn apply_predicate_pushdown(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for (rid, n_disc) in collect_prim_nodes(module, PrimOp::Discard) {
        if !batch.can_visit(n_disc) {
            continue;
        }
        try_pushdown_one(module, idx, config, batch, rid, n_disc);
    }
}

fn try_pushdown_one(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
    rid: RegionId,
    n_disc: NodeId,
) {
    let d_in = module.node_inputs(n_disc).unwrap_or(&[]).to_vec();
    let d_out = module.node_outputs(n_disc).unwrap_or(&[]).to_vec();
    let Some((d_info, n_join, j_in, left_semi, sp_d, sp_j)) =
        (d_in.len() == 2 && d_out.len() == 1 && is_pure_total_lambda_val(module, idx, d_in[1]))
            .then(|| {
                let d_info = idx.remap_of(module, n_disc)?.clone();
                let n_join = idx.producer(d_in[0])?;
                let j_in = module.node_inputs(n_join)?.to_vec();
                let raw = (j_in.len() == 3)
                    .then(|| const_i64(module, idx, j_in[2]))
                    .flatten()?;
                let f = decode_join3_flags(raw);
                let pred_ok = if f.left_semi {
                    matches!(lambda_arity(module, idx, d_in[1]), Some((1 | 2, 1)))
                } else {
                    is_key_only_binary_pred(module, idx, d_in[1])
                };
                let (sp_d, sp_j) = (node_span(module, n_disc), node_span(module, n_join));
                let ok = !d_info.may_collide
                    && !batch.is_dead(n_join)
                    && module.nodes.get(n_join).is_some_and(|n| {
                        n.region == rid && matches!(n.kind, NodeKind::Prim(PrimOp::Join3))
                    })
                    && f.lp == POLICY_DROP
                    && f.rp == POLICY_DROP
                    && f.bp == POLICY_KEEP
                    && !f.has_handlers
                    && pred_ok
                    && debug_filter_allows(AlgebraLawId::PredicatePushdown, &[sp_j, sp_d], config);
                ok.then_some((d_info, n_join, j_in, f.left_semi, sp_d, sp_j))
            })
            .flatten()
    else {
        return;
    };
    emit_pushed_join3(
        module, idx, batch, rid, n_disc, n_join, &d_in, &j_in, d_out[0], d_info, left_semi, sp_d,
        sp_j,
    );
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits pushed Discard filters on join side(s) and rebuilt inner Join3"
)]
fn emit_pushed_join3(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    rid: RegionId,
    n_disc: NodeId,
    n_join: NodeId,
    d_in: &[ValueId],
    j_in: &[ValueId],
    out_v: ValueId,
    d_info: NodeRemapInfo,
    left_semi: bool,
    sp_d: Span,
    sp_j: Span,
) {
    let l_fact = discard_side_fact(module.edge_fact(j_in[0]).cloned().unwrap_or_default());
    let Some((pl_val, pr_val)) = resolve_pushdown_preds(
        module, idx, batch, rid, n_disc, d_in[1], j_in[1], &l_fact.ty, left_semi, sp_d,
    ) else {
        return;
    };
    let (dl_nid, dl_val) = batch.emit_prim(
        module,
        rid,
        Some(n_disc),
        PrimOp::Discard,
        &[batch.resolve(j_in[0]), pl_val],
        l_fact,
        sp_d,
    );
    module.remaps.push(NodeRemapInfo {
        node: dl_nid,
        ..d_info.clone()
    });
    let rhs_val = if left_semi {
        batch.resolve(j_in[1])
    } else {
        let r_fact = discard_side_fact(module.edge_fact(j_in[1]).cloned().unwrap_or_default());
        let (dr_nid, dr_val) = batch.emit_prim(
            module,
            rid,
            Some(n_disc),
            PrimOp::Discard,
            &[batch.resolve(j_in[1]), pr_val],
            r_fact,
            sp_d,
        );
        module.remaps.push(NodeRemapInfo {
            node: dr_nid,
            ..d_info
        });
        dr_val
    };
    let out_fact = module.edge_fact(out_v).cloned().unwrap_or_default();
    let (_, new_j) = batch.emit_prim(
        module,
        rid,
        Some(n_disc),
        PrimOp::Join3,
        &[dl_val, rhs_val, batch.resolve(j_in[2])],
        out_fact,
        sp_j,
    );
    batch.substitute(out_v, new_j);
    batch.mark_dead(n_disc);
    batch.add_matched(n_join);
    if idx.is_single_use(d_in[0]) {
        batch.mark_dead(n_join);
    }
    batch.record_fire(
        n_disc,
        AlgebraLawId::PredicatePushdown,
        LawWitnessDetail::Distribute {
            root: n_disc.0,
            child: n_join.0,
        },
        None,
    );
}

#[expect(
    clippy::too_many_arguments,
    reason = "resolves or synthesizes side-typed predicates for Law 22 pushdown"
)]
fn resolve_pushdown_preds(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    pred_val: ValueId,
    rhs_in: ValueId,
    l_ty: &ZirType,
    left_semi: bool,
    span: Span,
) -> Option<(ValueId, ValueId)> {
    if left_semi {
        let p = batch.resolve(pred_val);
        return Some((p, p));
    }
    let r_ty = module.edge_fact(rhs_in).cloned().unwrap_or_default().ty;
    let pl = synth_key_only_pred(module, idx, batch, rid, anchor, pred_val, l_ty, span)?;
    let pr = synth_key_only_pred(module, idx, batch, rid, anchor, pred_val, &r_ty, span)?;
    Some((pl, pr))
}

fn discard_side_fact(mut fact: EdgeFact) -> EdgeFact {
    if let ZirType::Array(v) | ZirType::Range(v) = &fact.ty {
        fact.ty = ZirType::Map(Box::new(ZirType::Int), v.clone());
    }
    if matches!(fact.alias, AliasClass::Unique) {
        fact.alias = AliasClass::Shared;
    }
    fact
}

#[expect(
    clippy::too_many_arguments,
    reason = "synthesizes side-typed 2-arg key-only predicate lambda for Law 22 pushdown"
)]
fn synth_key_only_pred(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    pred_val: ValueId,
    side_ty: &ZirType,
    span: Span,
) -> Option<ValueId> {
    let p_nid = idx.producer(pred_val)?;
    let NodeKind::Lambda { body, .. } = module.nodes.get(p_nid)?.kind else {
        return None;
    };
    let p_caps: Vec<ValueId> = module
        .node_inputs(p_nid)?
        .iter()
        .map(|&v| batch.resolve(v))
        .collect();
    for &c in &p_caps {
        if let Some(f) = module.edge_facts.get_mut(c.index())
            && matches!(f.alias, AliasClass::Unique)
        {
            f.alias = AliasClass::Shared;
        }
    }
    let (side_k, side_v) = match side_ty {
        ZirType::Map(k, v) => ((**k).clone(), (**v).clone()),
        ZirType::Array(v) | ZirType::Range(v) => (ZirType::Int, (**v).clone()),
        ZirType::Set(k) => ((**k).clone(), ZirType::Unit),
        _ => (ZirType::Unknown, ZirType::Unknown),
    };
    let new_body = clone_region_tree(
        batch,
        module,
        idx,
        body,
        RegionKind::Lambda,
        &FxHashMap::default(),
    );
    let params = module.regions.get(new_body)?.params.clone();
    let k_ty = module
        .edge_fact(*params.first()?)
        .map(|f| f.ty.clone())
        .filter(|t| !matches!(t, ZirType::Unknown))
        .unwrap_or(side_k);
    if let Some(&v_param) = params.get(1)
        && let Some(slot) = module.edge_facts.get_mut(v_param.index())
    {
        *slot = EdgeFact::typed(side_v.clone());
    }
    for &cap_p in params.iter().skip(2) {
        if let Some(slot) = module.edge_facts.get_mut(cap_p.index())
            && matches!(slot.alias, AliasClass::Unique)
        {
            slot.alias = AliasClass::Shared;
        }
    }
    Some(
        batch
            .emit_lambda(
                module,
                rid,
                Some(anchor),
                new_body,
                &p_caps,
                vec![k_ty, side_v],
                vec![ZirType::Bool],
                span,
            )
            .1,
    )
}
