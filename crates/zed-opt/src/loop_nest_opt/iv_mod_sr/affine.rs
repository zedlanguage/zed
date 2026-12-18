//! Affine induction-variable strength reduction (`k * stride` and
//! `k * stride + base` -> loop-carried `aff' = aff + stride`, `O(|V| + |E|)`).
//!
//! Replaces loop-varying affine row/column stride multiplications inside any
//! non-`@cryptosafe` `Theta` loop carrying unit-stride `k' = k + 1` with a
//! pre-header initial value (`0` or `base` when `k_0 == 0`, else `k_0 * stride`
//! or `k_0 * stride + base`) and a single loop-carried addition `aff' = aff + stride`,
//! deduplicating identical `(iv, stride, base)` triples across direct body and
//! `ElseHandle.body` sites.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_span::Span;
use zed_zir::{
    EdgeFact, NodeId, NodeKind, PrimOp, Purity, RegionId, ValueId, ValueOrigin, ZirError,
    ZirModule, ZirType, validate_module,
};

use crate::laws::compact::compact_module;
use crate::laws::index::RewriteBatch;
use crate::wave_o8_util::compute_region_preorder_and_crypto;

use super::super::signs::{
    ValueSignFacts, const_int_i64, int_interval_fact, is_exact_int_carrier, is_unit_increment_of,
    peel_load_param, prove_value_signs, value_bounds_i128,
};
use super::super::{LoopEmit, LoopNestOptReport, append_theta_slot, set_node_io};
use super::resolve_to_outer;

#[derive(Clone, Copy)]
struct AffineSite {
    target_nid: NodeId,
    target_out: ValueId,
    iv_param: ValueId,
    iv_init: ValueId,
    stride_outer: ValueId,
    stride_body: ValueId,
    base_outer: Option<ValueId>,
    non_neg: bool,
}

/// Applies affine IV strength reduction (`k * stride [+ base]` -> `aff' = aff + stride`)
/// across `module` in place.
///
/// # Errors
/// Returns [`ZirError`] if the input module fails structural validation.
pub fn strength_reduce_affine_ivs(module: &mut ZirModule) -> Result<usize, ZirError> {
    validate_module(module)?;
    let mut rep = LoopNestOptReport::default();
    strength_reduce_affine_in_place(module, &mut rep);
    if rep.iv_affine_strength_reduced > 0 {
        validate_module(module)?;
    }
    Ok(rep.iv_affine_strength_reduced)
}

pub(crate) fn strength_reduce_affine_in_place(
    module: &mut ZirModule,
    report: &mut LoopNestOptReport,
) {
    let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
    let signs = prove_value_signs(module);
    let mut batch = RewriteBatch::new(module, usize::MAX);

    for parent_rid in preorder {
        let nodes = module
            .regions
            .get(parent_rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        for theta_nid in nodes {
            let Some(NodeKind::Theta { body: body_rid }) =
                module.nodes.get(theta_nid).map(|n| n.kind)
            else {
                continue;
            };
            if in_crypto.get(parent_rid.index()).copied().unwrap_or(false)
                || in_crypto.get(body_rid.index()).copied().unwrap_or(false)
            {
                continue;
            }
            let ctx = (parent_rid, theta_nid, body_rid);
            let sites = collect_affine_sites(module, ctx, &signs);
            if !sites.is_empty() {
                rewrite_affine_sites(module, &mut batch, ctx, &sites);
                report.iv_affine_strength_reduced += sites.len();
            }
        }
    }
    if report.iv_affine_strength_reduced > 0
        && let Ok(compacted) = compact_module(module, &mut batch)
    {
        *module = compacted;
    }
}

fn collect_affine_sites(
    module: &mut ZirModule,
    ctx: (RegionId, NodeId, RegionId),
    signs: &ValueSignFacts,
) -> Vec<AffineSite> {
    let (_, theta_nid, body_rid) = ctx;
    let t_ins = module.node_inputs(theta_nid).unwrap_or(&[]).to_vec();
    let Some((params, results, body_nodes)) = module
        .regions
        .get(body_rid)
        .map(|r| (r.params.clone(), r.results.clone(), r.nodes.clone()))
    else {
        return Vec::new();
    };
    let (mut inv_map, mut iv_map) = (FastHashMap::default(), FastHashMap::default());
    for ((&bp, &init_v), &next_v) in params.iter().zip(&t_ins).zip(results.iter().skip(1)) {
        if peel_load_param(module, next_v) == bp {
            inv_map.insert(bp, init_v);
        } else if module
            .edge_fact(bp)
            .is_some_and(|f| is_exact_int_carrier(&f.ty))
            && is_unit_increment_of(module, body_rid, bp, next_v)
        {
            iv_map.insert(bp, init_v);
        }
    }
    if iv_map.is_empty() {
        return Vec::new();
    }
    let mut sites = Vec::new();
    scan_region_affine(
        module,
        ctx,
        &body_nodes,
        None,
        (&inv_map, &iv_map),
        signs,
        &mut sites,
    );
    for nid in body_nodes {
        if let Some(NodeKind::ElseHandle { body: eh_body, .. }) =
            module.nodes.get(nid).map(|n| n.kind)
        {
            let eh_ins = module.node_inputs(nid).unwrap_or(&[]).to_vec();
            if let Some((eh_params, eh_nodes)) = module
                .regions
                .get(eh_body)
                .map(|r| (r.params.clone(), r.nodes.clone()))
            {
                let eh_map: FastHashMap<ValueId, ValueId> =
                    eh_params.into_iter().zip(eh_ins).collect();
                scan_region_affine(
                    module,
                    ctx,
                    &eh_nodes,
                    Some(&eh_map),
                    (&inv_map, &iv_map),
                    signs,
                    &mut sites,
                );
            }
        }
    }
    sites
}

fn map_eh(
    module: &ZirModule,
    eh_map: Option<&FastHashMap<ValueId, ValueId>>,
    v: ValueId,
) -> ValueId {
    let pv = peel_load_param(module, v);
    eh_map
        .and_then(|m| m.get(&pv).copied())
        .map_or(pv, |mv| peel_load_param(module, mv))
}

fn scan_region_affine(
    module: &mut ZirModule,
    ctx: (RegionId, NodeId, RegionId),
    nodes: &[NodeId],
    eh_map: Option<&FastHashMap<ValueId, ValueId>>,
    maps: (
        &FastHashMap<ValueId, ValueId>,
        &FastHashMap<ValueId, ValueId>,
    ),
    signs: &ValueSignFacts,
    out: &mut Vec<AffineSite>,
) {
    let mut mul_use_count: FastHashMap<ValueId, usize> = FastHashMap::default();
    for &nid in nodes {
        for &iv in module.node_inputs(nid).unwrap_or(&[]) {
            *mul_use_count.entry(iv).or_insert(0) += 1;
        }
    }
    let mut fused_muls: FastHashMap<ValueId, (ValueId, ValueId, ValueId, ValueId, bool)> =
        FastHashMap::default();
    for &nid in nodes {
        if module.nodes.get(nid).map(|n| n.kind) != Some(NodeKind::Prim(PrimOp::Mul)) {
            continue;
        }
        if let Some(m) = match_affine_mul(module, ctx, nid, eh_map, maps, signs) {
            fused_muls.insert(
                m.target_out,
                (
                    m.iv_param,
                    m.iv_init,
                    m.stride_outer,
                    m.stride_body,
                    m.non_neg,
                ),
            );
            if mul_use_count.get(&m.target_out).copied().unwrap_or(0) != 1 {
                out.push(m);
            }
        }
    }
    let mut consumed = FastHashMap::default();
    for &nid in nodes {
        if module.nodes.get(nid).map(|n| n.kind) != Some(NodeKind::Prim(PrimOp::Add)) {
            continue;
        }
        let Some((&[a, b], &[add_out], fact)) = module
            .node_inputs(nid)
            .zip(module.node_outputs(nid))
            .and_then(|(ins, outs)| {
                let &[o] = outs else { return None };
                Some((ins, outs, module.edge_fact(o)?))
            })
        else {
            continue;
        };
        if fact.purity == Purity::Impure || !is_exact_int_carrier(&fact.ty) {
            continue;
        }
        for (mc, bc) in [(a, b), (b, a)] {
            if mul_use_count.get(&mc).copied().unwrap_or(0) == 1
                && let Some(&(iv_p, iv_init, s_out, s_body, m_nn)) = fused_muls.get(&mc)
                && let Some(b_outer) = resolve_eh_outer(module, ctx, eh_map, bc, maps.0)
            {
                let b_nn = signs.is_non_neg(bc) || signs.is_non_neg(b_outer);
                out.push(AffineSite {
                    target_nid: nid,
                    target_out: add_out,
                    iv_param: iv_p,
                    iv_init,
                    stride_outer: s_out,
                    stride_body: s_body,
                    base_outer: Some(b_outer),
                    non_neg: m_nn && b_nn,
                });
                consumed.insert(mc, ());
                break;
            }
        }
    }
    for &nid in nodes {
        if module.nodes.get(nid).map(|n| n.kind) == Some(NodeKind::Prim(PrimOp::Mul))
            && let Some(&[mo]) = module.node_outputs(nid)
            && mul_use_count.get(&mo).copied().unwrap_or(0) == 1
            && !consumed.contains_key(&mo)
            && let Some(m) = match_affine_mul(module, ctx, nid, eh_map, maps, signs)
        {
            out.push(m);
        }
    }
}

fn resolve_eh_outer(
    module: &mut ZirModule,
    ctx: (RegionId, NodeId, RegionId),
    eh_map: Option<&FastHashMap<ValueId, ValueId>>,
    v: ValueId,
    inv_map: &FastHashMap<ValueId, ValueId>,
) -> Option<ValueId> {
    let mapped = map_eh(module, eh_map, v);
    if !module
        .edge_fact(mapped)
        .is_some_and(|f| is_exact_int_carrier(&f.ty))
    {
        return None;
    }
    resolve_to_outer(module, ctx, mapped, inv_map)
}

fn match_affine_mul(
    module: &mut ZirModule,
    ctx: (RegionId, NodeId, RegionId),
    nid: NodeId,
    eh_map: Option<&FastHashMap<ValueId, ValueId>>,
    (inv_map, iv_map): (
        &FastHashMap<ValueId, ValueId>,
        &FastHashMap<ValueId, ValueId>,
    ),
    signs: &ValueSignFacts,
) -> Option<AffineSite> {
    let &[a, b] = module.node_inputs(nid)? else {
        return None;
    };
    let &out_v = module.node_outputs(nid)?.first()?;
    let fact = module.edge_fact(out_v)?;
    if fact.purity == Purity::Impure || !is_exact_int_carrier(&fact.ty) {
        return None;
    }
    for (ic, sc) in [(a, b), (b, a)] {
        let iv_p = map_eh(module, eh_map, ic);
        let Some(&iv_init) = iv_map.get(&iv_p) else {
            continue;
        };
        let s_mapped = map_eh(module, eh_map, sc);
        if matches!(const_int_i64(module, s_mapped), Some(0 | 1)) {
            continue;
        }
        let Some(stride_outer) = resolve_eh_outer(module, ctx, eh_map, sc, inv_map) else {
            continue;
        };
        if matches!(const_int_i64(module, stride_outer), Some(0 | 1)) {
            continue;
        }
        let non_neg = (signs.is_non_neg(iv_init) || signs.is_non_neg(iv_p))
            && (signs.is_non_neg(stride_outer) || signs.is_non_neg(s_mapped));
        return Some(AffineSite {
            target_nid: nid,
            target_out: out_v,
            iv_param: iv_p,
            iv_init,
            stride_outer,
            stride_body: s_mapped,
            base_outer: None,
            non_neg,
        });
    }
    None
}

fn rewrite_affine_sites(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    ctx: (RegionId, NodeId, RegionId),
    sites: &[AffineSite],
) {
    let (parent_rid, theta_nid, body_rid) = ctx;
    let sp = module.node_span(theta_nid).unwrap_or_else(Span::synthetic);
    let mut t_ins = module.node_inputs(theta_nid).unwrap_or(&[]).to_vec();
    let mut t_outs = module.node_outputs(theta_nid).unwrap_or(&[]).to_vec();
    let anc = module.regions.get(body_rid).and_then(|r| {
        r.nodes
            .iter()
            .copied()
            .find(|&n| module.nodes.get(n).map(|nd| nd.kind) == Some(NodeKind::Return))
    });
    let mut dedup: FastHashMap<(ValueId, ValueId, Option<ValueId>), ValueId> =
        FastHashMap::default();
    let mut stride_slots: FastHashMap<ValueId, ValueId> = FastHashMap::default();

    for &site in sites {
        let key = (site.iv_param, site.stride_outer, site.base_outer);
        let aff_p = if let Some(&existing) = dedup.get(&key) {
            existing
        } else {
            let (aff_f, next_f) = affine_slot_facts(module, site);
            let aff_0 = emit_affine_init(module, batch, parent_rid, theta_nid, site, &aff_f, sp);
            let s_in_body = ensure_stride_in_body(
                module,
                ctx,
                site,
                &mut stride_slots,
                (&mut t_ins, &mut t_outs),
            );
            let p = append_theta_slot(module, ctx, aff_0, &aff_f, (&mut t_ins, &mut t_outs));
            if batch.subst.len() < module.values.len() {
                batch.subst.resize(module.values.len(), None);
            }
            let next_v = LoopEmit::new(module, batch, sp).prim(
                body_rid,
                anc,
                PrimOp::Add,
                &[p, s_in_body],
                next_f,
            );
            if let Some(breg) = module.regions.get_mut(body_rid) {
                breg.results.push(next_v);
            }
            dedup.insert(key, p);
            p
        };
        batch.substitute(site.target_out, aff_p);
        batch.mark_dead(site.target_nid);
    }
    set_node_io(module, theta_nid, &t_ins, &t_outs);
}

fn affine_slot_facts(module: &ZirModule, site: AffineSite) -> (EdgeFact, EdgeFact) {
    let fallback = if site.non_neg {
        int_interval_fact(0, None)
    } else {
        EdgeFact::typed(ZirType::Int)
    };
    let Some((lo, hi)) = value_bounds_i128(module, site.target_out) else {
        return (fallback.clone(), fallback);
    };
    let (Ok(l64), Ok(h64)) = (i64::try_from(lo), i64::try_from(hi)) else {
        return (fallback.clone(), fallback);
    };
    let aff_f = int_interval_fact(l64, Some(h64));
    let next_f = value_bounds_i128(module, site.stride_outer)
        .and_then(|(sl, sh)| lo.checked_add(sl).zip(hi.checked_add(sh)))
        .and_then(|(nl, nh)| i64::try_from(nl).ok().zip(i64::try_from(nh).ok()))
        .map_or(fallback, |(nl, nh)| int_interval_fact(nl, Some(nh)));
    (aff_f, next_f)
}

fn emit_affine_init(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    parent_rid: RegionId,
    theta_nid: NodeId,
    site: AffineSite,
    aff_f: &EdgeFact,
    sp: Span,
) -> ValueId {
    let prod_f = value_bounds_i128(module, site.iv_init)
        .zip(value_bounds_i128(module, site.stride_outer))
        .and_then(|((al, ah), (bl, bh))| {
            let cs = [
                al.checked_mul(bl)?,
                al.checked_mul(bh)?,
                ah.checked_mul(bl)?,
                ah.checked_mul(bh)?,
            ];
            let (pl, ph) = (*cs.iter().min()?, *cs.iter().max()?);
            i64::try_from(pl).ok().zip(i64::try_from(ph).ok())
        })
        .map_or_else(
            || {
                if site.non_neg {
                    int_interval_fact(0, None)
                } else {
                    EdgeFact::typed(ZirType::Int)
                }
            },
            |(pl, ph)| int_interval_fact(pl, Some(ph)),
        );
    let mut em = LoopEmit::new(module, batch, sp);
    if const_int_i64(em.m, site.iv_init) == Some(0) {
        return match site.base_outer {
            Some(b) => b,
            None => em.c_int(parent_rid, Some(theta_nid), 0),
        };
    }
    let prod = em.prim(
        parent_rid,
        Some(theta_nid),
        PrimOp::Mul,
        &[site.iv_init, site.stride_outer],
        prod_f,
    );
    match site.base_outer {
        Some(b) => em.prim(
            parent_rid,
            Some(theta_nid),
            PrimOp::Add,
            &[prod, b],
            aff_f.clone(),
        ),
        None => prod,
    }
}

fn ensure_stride_in_body(
    module: &mut ZirModule,
    ctx: (RegionId, NodeId, RegionId),
    site: AffineSite,
    stride_slots: &mut FastHashMap<ValueId, ValueId>,
    io: (&mut Vec<ValueId>, &mut Vec<ValueId>),
) -> ValueId {
    if module.values.get(site.stride_body).map(|d| d.region) == Some(ctx.2)
        && !matches!(
            module.values.get(site.stride_body).map(|d| d.origin),
            Some(ValueOrigin::NodeOutput { node, .. })
                if module.nodes.get(node).is_some_and(|n| n.region != ctx.2)
        )
    {
        return site.stride_body;
    }
    if let Some(&s) = stride_slots.get(&site.stride_outer) {
        return s;
    }
    let sf = module
        .edge_fact(site.stride_outer)
        .cloned()
        .unwrap_or_else(|| EdgeFact::typed(ZirType::Int));
    let sp_v = append_theta_slot(module, ctx, site.stride_outer, &sf, io);
    if let Some(breg) = module.regions.get_mut(ctx.2) {
        breg.results.push(sp_v);
    }
    stride_slots.insert(site.stride_outer, sp_v);
    sp_v
}
