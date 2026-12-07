//! Group D3 law replay (Laws 24–25): `LookupThroughFam` and `LookupThroughGroup`.

use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, EmptyLevelPolicy, IdSpan, LineageTransform, NodeId, NodeKind,
    NodeRemapInfo, PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirRemapOp, ZirType,
};

use crate::LinearProblem;

use super::LawReplayContext;
use super::guards::{
    is_identity_lambda, is_pure_total_lambda_val, lambda_arity, lambda_body_of, type_admits_atom,
    value_non_atom_pure,
};
use super::index::{
    EmitSite, ReplayBatch, ReplayIndex, collect_prim_nodes, node_span, set_region_results,
};
use super::monoid::in_half_open_range_problem;

/// Law 24 (`LookupThroughFam`): `fam(D, g)[k] ≡ g(k)` when `k ∈ D` (requiring
/// Farkas bounds witnesses for `RangeGet` and `ArrayGet`).
pub(crate) fn replay_lookup_through_fam(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
) {
    for op in [PrimOp::RangeGet, PrimOp::ArrayGet, PrimOp::MapGet] {
        for (rid, nid) in collect_prim_nodes(module, batch, op) {
            if !batch.can_fire_one(nid) {
                continue;
            }
            let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
            let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
            let out_fact = outputs
                .first()
                .and_then(|&v| module.edge_fact(v))
                .cloned()
                .unwrap_or_default();
            let site = EmitSite::before(rid, nid, node_span(module, nid));
            let Some((repl, req_prob)) = (inputs.len() == 2 && outputs.len() == 1)
                .then(|| {
                    resolve_fam_lookup(
                        module,
                        idx,
                        batch,
                        site,
                        op,
                        (inputs[0], inputs[1]),
                        out_fact,
                    )
                })
                .flatten()
            else {
                continue;
            };
            batch.substitute(outputs[0], repl);
            batch.mark_dead(nid);
            if let Some(prob) = req_prob {
                batch.require_linear(prob);
            }
            batch.mark_covered(nid);
        }
    }
}

fn resolve_fam_lookup(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    site: EmitSite,
    op: PrimOp,
    args: (ValueId, ValueId),
    out_fact: EdgeFact,
) -> Option<(ValueId, Option<LinearProblem>)> {
    let (fam, key) = args;
    let prod = idx.producer(fam)?;
    match (op, module.nodes.get(prod)?.kind) {
        (PrimOp::RangeGet, NodeKind::Prim(PrimOp::RangeMake { inclusive })) => {
            lookup_range_make(module, idx, batch, site, prod, key, inclusive)
        }
        (PrimOp::ArrayGet, NodeKind::Prim(PrimOp::ArrayMake)) => {
            lookup_array_make(module, idx, batch, prod, key)
        }
        (PrimOp::MapGet, NodeKind::Prim(PrimOp::MapMake)) => {
            lookup_map_make(module, idx, batch, prod, key)
        }
        (PrimOp::MapGet, NodeKind::Lambda { .. }) => (is_pure_total_lambda_val(module, idx, fam)
            && value_non_atom_pure(module, idx, key))
        .then(|| {
            let (_, res) = batch.emit_apply_indirect(
                module,
                site,
                &[batch.resolve(fam), batch.resolve(key)],
                out_fact,
            );
            (res, None)
        }),
        (PrimOp::MapGet, NodeKind::Prim(PrimOp::Reindex)) => {
            lookup_reindex_val(module, idx, batch, site, prod, key, out_fact)
        }
        _ => None,
    }
}

fn lookup_range_make(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    site: EmitSite,
    prod: NodeId,
    key: ValueId,
    inclusive: bool,
) -> Option<(ValueId, Option<LinearProblem>)> {
    let r_in = module.node_inputs(prod)?;
    let (ConstVal::Int(lo), ConstVal::Int(hi), ConstVal::Int(k)) = (r_in.len() == 2)
        .then(|| {
            Some((
                idx.const_of(module, r_in[0])?.clone(),
                idx.const_of(module, r_in[1])?.clone(),
                idx.const_of(module, key)?.clone(),
            ))
        })
        .flatten()?
    else {
        return None;
    };
    lo.to_i64()?;
    hi.to_i64()?;
    let hi_excl = if inclusive {
        hi.add(&Int::one())
    } else {
        hi.clone()
    };
    let len = hi_excl.sub(&lo);
    if !len.is_positive() {
        return None;
    }
    let prob = in_half_open_range_problem(&k, &Int::zero(), &len)?;
    let (_, val) = batch.emit_const(
        module,
        site,
        ConstVal::Int(lo.add(&k)),
        EdgeFact::typed(ZirType::Int),
    );
    Some((val, Some(prob)))
}

fn lookup_array_make(
    module: &ZirModule,
    idx: &ReplayIndex,
    batch: &ReplayBatch,
    prod: NodeId,
    key: ValueId,
) -> Option<(ValueId, Option<LinearProblem>)> {
    let elems = module.node_inputs(prod)?;
    let ConstVal::Int(k) = idx.const_of(module, key)? else {
        return None;
    };
    let prob = in_half_open_range_problem(k, &Int::zero(), &Int::from(elems.len() as i64))?;
    let k_usize = usize::try_from(k.to_i64()?).ok()?;
    elems
        .iter()
        .enumerate()
        .all(|(i, &e)| i == k_usize || value_non_atom_pure(module, idx, e))
        .then(|| (batch.resolve(elems[k_usize]), Some(prob)))
}

fn lookup_map_make(
    module: &ZirModule,
    idx: &ReplayIndex,
    batch: &ReplayBatch,
    prod: NodeId,
    key: ValueId,
) -> Option<(ValueId, Option<LinearProblem>)> {
    let pairs = module.node_inputs(prod)?;
    if pairs.len() % 2 != 0 || pairs.len() < 4 || !value_non_atom_pure(module, idx, key) {
        return None;
    }
    let k_const = idx.const_of(module, key)?;
    let mut matched_val = None;
    for &[k_vid, v_vid] in pairs.as_chunks::<2>().0 {
        let pk = idx.const_of(module, k_vid)?;
        if pk == k_const {
            if matched_val.is_some() {
                return None;
            }
            matched_val = Some(v_vid);
        } else if !value_non_atom_pure(module, idx, v_vid) {
            return None;
        }
    }
    matched_val.map(|v| (batch.resolve(v), None))
}

fn lookup_reindex_val(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    batch: &mut ReplayBatch,
    site: EmitSite,
    prod: NodeId,
    key: ValueId,
    out_fact: EdgeFact,
) -> Option<(ValueId, Option<LinearProblem>)> {
    let info = idx.remap_of(module, prod)?;
    let r_in = module.node_inputs(prod)?.to_vec();
    let strict_val_fn = r_in.get(2).is_some_and(|&vf| {
        is_pure_total_lambda_val(module, idx, vf)
            && lambda_body_of(module, idx, vf)
                .and_then(|b| module.regions.get(b))
                .is_some_and(|reg| {
                    reg.params.len() == 1
                        && reg.results.len() == 1
                        && module
                            .edge_fact(reg.params[0])
                            .is_some_and(|f| !type_admits_atom(&f.ty))
                })
    });
    let src_non_atom_map = r_in.first().is_some_and(|&src| {
        matches!(
            module.edge_fact(src).map(|f| &f.ty),
            Some(ZirType::Map(_, v)) if !type_admits_atom(v)
        )
    });
    let ok = !info.may_collide
        && r_in.len() == 3
        && src_non_atom_map
        && is_identity_lambda(module, idx, r_in[1])
        && strict_val_fn
        && value_non_atom_pure(module, idx, key);
    ok.then(|| {
        let (_, raw_get) = batch.emit_prim(
            module,
            site,
            PrimOp::MapGet,
            &[batch.resolve(r_in[0]), batch.resolve(key)],
            EdgeFact::default(),
        );
        let (_, is_atom) = batch.emit_prim(
            module,
            site,
            PrimOp::IsAnyAtom,
            &[raw_get],
            EdgeFact::typed(ZirType::Bool),
        );
        let (false_br, _) = batch.create_region(module, RegionKind::GammaBranch, &[]);
        let (_, applied) = batch.emit_apply_indirect(
            module,
            EmitSite::append(false_br, site.span),
            &[batch.resolve(r_in[2]), raw_get],
            out_fact.clone(),
        );
        set_region_results(module, false_br, vec![applied]);
        let (true_br, _) = batch.create_region(module, RegionKind::GammaBranch, &[]);
        set_region_results(module, true_br, vec![raw_get]);
        let br_start = u32::try_from(module.region_pool.len()).unwrap_or(u32::MAX);
        module.region_pool.push(false_br);
        module.region_pool.push(true_br);
        let (_, g_outs) = batch.emit_node(
            module,
            site,
            NodeKind::Gamma {
                branches: IdSpan::new(br_start, 2),
            },
            &[is_atom],
            &[out_fact],
        );
        (g_outs[0], None)
    })
}

/// Law 25 (`LookupThroughGroup`): `group(f, g)[k] ≡ empty-guarded discard(f, λx. g(x) == k)`.
pub(crate) fn replay_lookup_through_group(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    ctx: &LawReplayContext,
    batch: &mut ReplayBatch,
) {
    for (rid, nid) in collect_prim_nodes(module, batch, PrimOp::MapGet) {
        if !batch.can_fire_one(nid) {
            continue;
        }
        try_lookup_group_one(module, idx, ctx, batch, rid, nid);
    }
}

fn try_lookup_group_one(
    module: &mut ZirModule,
    idx: &ReplayIndex,
    ctx: &LawReplayContext,
    batch: &mut ReplayBatch,
    rid: RegionId,
    nid: NodeId,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let Some(nf_sym) = ctx.not_found_atom else {
        return;
    };
    let Some(grp_nid) = (inputs.len() == 2 && outputs.len() == 1 && idx.is_single_use(inputs[0]))
        .then(|| idx.producer(inputs[0]))
        .flatten()
    else {
        return;
    };
    let g_in = module.node_inputs(grp_nid).unwrap_or(&[]).to_vec();
    let out_fact = module.edge_fact(outputs[0]).cloned().unwrap_or_default();
    let Some(src_bucket_ty) = (g_in.len() == 2)
        .then(|| group_source_bucket_type(module.edge_fact(g_in[0])))
        .flatten()
    else {
        return;
    };
    let eligible = batch.can_fire_pair(nid, grp_nid)
        && module
            .nodes
            .get(grp_nid)
            .is_some_and(|n| n.region == rid && matches!(n.kind, NodeKind::Prim(PrimOp::Group)))
        && !idx.remap_of(module, grp_nid).is_some_and(|i| i.may_collide)
        && is_pure_total_lambda_val(module, idx, g_in[1])
        && lambda_arity(module, idx, g_in[1]) == Some((1, 1))
        && value_non_atom_pure(module, idx, inputs[1]);
    if !eligible {
        return;
    }
    let disc_fact = group_bucket_fact(&out_fact, src_bucket_ty);
    let site = EmitSite::before(rid, nid, node_span(module, nid));
    let pred_lam = emit_group_eq_pred(
        module,
        batch,
        site,
        (g_in[1], inputs[1]),
        node_span(module, grp_nid),
    );
    let (d_nid, d_val) = batch.emit_prim(
        module,
        site,
        PrimOp::Discard,
        &[batch.resolve(g_in[0]), pred_lam],
        disc_fact,
    );
    module.remaps.push(NodeRemapInfo {
        node: d_nid,
        op: ZirRemapOp::Discard { top_down: false },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    let guarded = emit_empty_guarded_discard(module, batch, site, d_val, out_fact, nf_sym);
    batch.substitute(outputs[0], guarded);
    batch.mark_dead(nid);
    batch.mark_dead(grp_nid);
    batch.mark_covered_pair(nid, grp_nid);
}

fn emit_empty_guarded_discard(
    module: &mut ZirModule,
    batch: &mut ReplayBatch,
    site: EmitSite,
    d_val: ValueId,
    out_fact: EdgeFact,
    nf_sym: zed_intern::SymId,
) -> ValueId {
    let (_, d_len) = batch.emit_prim(
        module,
        site,
        PrimOp::MapLen,
        &[d_val],
        EdgeFact::typed(ZirType::Int),
    );
    let (_, zero) = batch.emit_const(
        module,
        site,
        ConstVal::Int(Int::zero()),
        EdgeFact::typed(ZirType::Int),
    );
    let (_, is_empty) = batch.emit_prim(
        module,
        site,
        PrimOp::Eq,
        &[d_len, zero],
        EdgeFact::typed(ZirType::Bool),
    );
    let (false_br, _) = batch.create_region(module, RegionKind::GammaBranch, &[]);
    set_region_results(module, false_br, vec![d_val]);
    let (true_br, _) = batch.create_region(module, RegionKind::GammaBranch, &[]);
    let (_, nf_val) = batch.emit_const(
        module,
        EmitSite::append(true_br, site.span),
        ConstVal::Atom(nf_sym),
        EdgeFact::typed(ZirType::Atom(Some(nf_sym))),
    );
    set_region_results(module, true_br, vec![nf_val]);
    let br_start = u32::try_from(module.region_pool.len()).unwrap_or(u32::MAX);
    module.region_pool.push(false_br);
    module.region_pool.push(true_br);
    let gamma_fact = if out_fact.value_repr() == zed_zir::ValueRepr::Mixed {
        out_fact
    } else {
        EdgeFact::unknown()
    };
    batch
        .emit_node(
            module,
            site,
            NodeKind::Gamma {
                branches: IdSpan::new(br_start, 2),
            },
            &[is_empty],
            &[gamma_fact],
        )
        .1[0]
}

fn group_source_bucket_type(src_fact: Option<&EdgeFact>) -> Option<ZirType> {
    match src_fact.map(|f| &f.ty) {
        Some(ZirType::Map(k, v)) => Some(ZirType::Map(k.clone(), v.clone())),
        Some(ZirType::Array(v) | ZirType::Range(v)) => {
            Some(ZirType::Map(Box::new(ZirType::Int), v.clone()))
        }
        _ => None,
    }
}

fn group_bucket_fact(out_fact: &EdgeFact, src_bucket_ty: ZirType) -> EdgeFact {
    if let ZirType::Union(arms) = &out_fact.ty {
        let non_atoms: Vec<&ZirType> = arms.iter().filter(|t| !type_admits_atom(t)).collect();
        if non_atoms.len() == 1 {
            return EdgeFact::typed(non_atoms[0].clone());
        }
    }
    if !type_admits_atom(&out_fact.ty) {
        let mut fact = out_fact.clone();
        if matches!(fact.alias, AliasClass::Unique) {
            fact.alias = AliasClass::Shared;
        }
        return fact;
    }
    EdgeFact::typed(src_bucket_ty)
}

fn emit_group_eq_pred(
    module: &mut ZirModule,
    batch: &mut ReplayBatch,
    site: EmitSite,
    kv: (ValueId, ValueId),
    sp_grp: Span,
) -> ValueId {
    let (g_cap, k_cap) = (batch.resolve(kv.0), batch.resolve(kv.1));
    let g_fact = module.edge_fact(g_cap).cloned().unwrap_or_default();
    let k_fact = module.edge_fact(k_cap).cloned().unwrap_or_default();
    let (body, params) = batch.create_region(
        module,
        RegionKind::Lambda,
        &[EdgeFact::default(), g_fact, k_fact],
    );
    let (_, gk) = batch.emit_apply_indirect(
        module,
        EmitSite::append(body, sp_grp),
        &[params[1], params[0]],
        EdgeFact::default(),
    );
    let (_, eq) = batch.emit_prim(
        module,
        EmitSite::append(body, site.span),
        PrimOp::Eq,
        &[gk, params[2]],
        EdgeFact::typed(ZirType::Bool),
    );
    set_region_results(module, body, vec![eq]);
    batch
        .emit_lambda(
            module,
            site,
            body,
            &[g_cap, k_cap],
            (vec![ZirType::Unknown], vec![ZirType::Bool]),
        )
        .1
}
