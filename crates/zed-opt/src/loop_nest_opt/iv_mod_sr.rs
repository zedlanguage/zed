//! General unit-stride induction modulo strength reduction (`Wave O23`, `O(|V| + |E|)`).
//!
//! Replaces `PrimOp::Mod(j, u)` and `PrimOp::Mod(base + j, u)` inside any non-`@cryptosafe`
//! `Theta` loop carrying unit-stride `j' = j + 1` (`j_0 >= 0`, `base >= 0`, loop-invariant
//! `u`) with pre-header `rem_0 = (base + j_0) mod u` and carried wraparound `rem`
//! (`next_r = rem + 1; rem' = if next_r == u { 0 } else { next_r }`), unswitching under
//! `if u > 0` whenever `u >= 1` is not statically proven so `#divByZero` is preserved.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashMap;
use zed_span::Span;
use zed_zir::{
    EdgeFact, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ValueOrigin, ValueRepr,
    ZirError, ZirModule, ZirType, validate_module,
};

use crate::laws::clone::{inline_region_filtered, set_region_results};
use crate::laws::compact::compact_module;
use crate::laws::index::{ModuleIndex, RewriteBatch};
use crate::wave_o8_util::compute_region_preorder_and_crypto;

use super::signs::{
    ValueSignFacts, int_interval_fact, is_exact_int_carrier, is_unit_increment_of, peel_load_param,
    prove_value_signs, value_bounds_i128,
};
use super::{
    LoopEmit, LoopNestOptReport, append_theta_slot, emit_const_before, emit_wraparound_step,
    node_output_facts, set_node_io,
};

#[derive(Clone, Copy)]
struct ModSite {
    mod_nid: NodeId,
    mod_out: ValueId,
    in_direct_body: bool,
    j_init: ValueId,
    base_outer: Option<ValueId>,
    u_outer: ValueId,
    u_body: ValueId,
    u_proved_pos: bool,
}

/// Applies unit-stride induction modulo strength reduction across `module` in place.
///
/// # Errors
/// Returns [`ZirError`] if the input module fails structural validation.
pub fn strength_reduce_unit_stride_mods(module: &mut ZirModule) -> Result<usize, ZirError> {
    validate_module(module)?;
    let mut rep = LoopNestOptReport::default();
    strength_reduce_in_place(module, &mut rep);
    if rep.iv_mod_strength_reduced > 0 {
        validate_module(module)?;
    }
    Ok(rep.iv_mod_strength_reduced)
}

pub(crate) fn strength_reduce_in_place(module: &mut ZirModule, report: &mut LoopNestOptReport) {
    let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
    let signs = prove_value_signs(module);
    let idx = ModuleIndex::build(module);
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
            let sites = collect_theta_mod_sites(module, theta_nid, body_rid, &signs);
            if sites.is_empty() {
                continue;
            }
            let ctx = (parent_rid, theta_nid, body_rid);
            if sites.iter().all(|s| s.u_proved_pos) {
                rewrite_proved_pos(module, &mut batch, ctx, &sites);
                report.iv_mod_strength_reduced += sites.len();
            } else if let Some(&site) = sites.iter().find(|s| s.in_direct_body) {
                rewrite_unswitched(module, &idx, &mut batch, ctx, site);
                report.iv_mod_strength_reduced += 1;
                report.iv_mod_guarded_unswitched += 1;
            }
        }
    }
    if report.iv_mod_strength_reduced > 0
        && let Ok(compacted) = compact_module(module, &mut batch)
    {
        *module = compacted;
    }
}

fn collect_theta_mod_sites(
    module: &mut ZirModule,
    theta_nid: NodeId,
    body_rid: RegionId,
    signs: &ValueSignFacts,
) -> Vec<ModSite> {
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
            && (signs.is_non_neg(init_v) || signs.is_non_neg(bp))
            && is_unit_increment_of(module, body_rid, bp, next_v)
        {
            iv_map.insert(bp, init_v);
        }
    }
    if iv_map.is_empty() {
        return Vec::new();
    }
    let parent_rid = module.nodes.get(theta_nid).map_or(body_rid, |n| n.region);
    let mut cands: Vec<(NodeId, bool)> = Vec::new();
    for nid in body_nodes {
        match module.nodes.get(nid).map(|n| n.kind) {
            Some(NodeKind::Prim(PrimOp::Mod)) => cands.push((nid, true)),
            Some(NodeKind::ElseHandle { body: eh_body, .. }) => {
                let non_heap = module.node_outputs(nid).unwrap_or(&[]).iter().all(|&ov| {
                    module
                        .edge_fact(ov)
                        .is_none_or(|f| f.value_repr() != ValueRepr::HeapRc)
                });
                if non_heap && let Some(eh_reg) = module.regions.get(eh_body) {
                    for &enid in &eh_reg.nodes {
                        if module.nodes.get(enid).map(|n| n.kind)
                            == Some(NodeKind::Prim(PrimOp::Mod))
                        {
                            cands.push((enid, false));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    let ctx = (parent_rid, theta_nid, body_rid);
    cands
        .into_iter()
        .filter_map(|c| match_mod_site(module, ctx, c, (&inv_map, &iv_map), signs))
        .collect()
}

fn match_mod_site(
    module: &mut ZirModule,
    ctx: (RegionId, NodeId, RegionId),
    (mod_nid, in_direct_body): (NodeId, bool),
    (inv_map, iv_map): (
        &FastHashMap<ValueId, ValueId>,
        &FastHashMap<ValueId, ValueId>,
    ),
    signs: &ValueSignFacts,
) -> Option<ModSite> {
    let &[lhs, rhs] = module.node_inputs(mod_nid)? else {
        return None;
    };
    let mod_out = *module.node_outputs(mod_nid)?.first()?;
    if !module
        .edge_fact(rhs)
        .is_some_and(|f| is_exact_int_carrier(&f.ty))
    {
        return None;
    }
    let u_proved_pos = signs.is_pos_ge_one(rhs)
        || inv_map
            .get(&peel_load_param(module, rhs))
            .is_some_and(|&ov| signs.is_pos_ge_one(ov));
    if !in_direct_body && !u_proved_pos {
        return None;
    }
    let u_outer = resolve_to_outer(module, ctx, rhs, inv_map)?;
    let (j_init, base_outer) = match_dividend(module, ctx, lhs, (inv_map, iv_map), signs)?;
    Some(ModSite {
        mod_nid,
        mod_out,
        in_direct_body,
        j_init,
        base_outer,
        u_outer,
        u_body: peel_load_param(module, rhs),
        u_proved_pos,
    })
}

fn match_dividend(
    module: &mut ZirModule,
    ctx: (RegionId, NodeId, RegionId),
    lhs: ValueId,
    (inv_map, iv_map): (
        &FastHashMap<ValueId, ValueId>,
        &FastHashMap<ValueId, ValueId>,
    ),
    signs: &ValueSignFacts,
) -> Option<(ValueId, Option<ValueId>)> {
    if let Some(&j_init) = iv_map.get(&peel_load_param(module, lhs)) {
        return Some((j_init, None));
    }
    let ValueOrigin::NodeOutput { node: add_nid, .. } = module.values.get(lhs)?.origin else {
        return None;
    };
    if module.nodes.get(add_nid).map(|n| (n.region, n.kind))
        != Some((ctx.2, NodeKind::Prim(PrimOp::Add)))
    {
        return None;
    }
    let &[a, b] = module.node_inputs(add_nid)? else {
        return None;
    };
    for (iv_c, base_c) in [(b, a), (a, b)] {
        if let Some(&j_init) = iv_map.get(&peel_load_param(module, iv_c))
            && module
                .edge_fact(base_c)
                .is_some_and(|f| is_exact_int_carrier(&f.ty))
        {
            let pb = peel_load_param(module, base_c);
            if signs.is_non_neg(base_c) || inv_map.get(&pb).is_some_and(|&ov| signs.is_non_neg(ov))
            {
                return Some((
                    j_init,
                    Some(resolve_to_outer(module, ctx, base_c, inv_map)?),
                ));
            }
        }
    }
    None
}

fn resolve_to_outer(
    module: &mut ZirModule,
    (parent_rid, theta_nid, body_rid): (RegionId, NodeId, RegionId),
    vid: ValueId,
    inv_map: &FastHashMap<ValueId, ValueId>,
) -> Option<ValueId> {
    let pv = peel_load_param(module, vid);
    if let Some(&ov) = inv_map.get(&pv) {
        return Some(ov);
    }
    let def = *module.values.get(pv)?;
    if let ValueOrigin::NodeOutput { node, .. } = def.origin
        && let Some(NodeKind::Const(cid)) = module.nodes.get(node).map(|n| n.kind)
    {
        let cv = module.const_val(cid)?.clone();
        let fact = module.edge_fact(pv).cloned().unwrap_or_default();
        return Some(emit_const_before(module, parent_rid, theta_nid, cv, fact));
    }
    if def.region == body_rid {
        return None;
    }
    let in_eh = module.regions.get(body_rid).is_some_and(|r| {
        r.nodes.iter().any(|&n| {
            matches!(
                module.nodes.get(n).map(|nd| nd.kind),
                Some(NodeKind::ElseHandle { body, .. }) if body == def.region
            )
        })
    });
    (!in_eh).then_some(pv)
}

fn rem_facts(
    module: &ZirModule,
    u_outer: ValueId,
    u_body: ValueId,
) -> (EdgeFact, EdgeFact, EdgeFact) {
    let u_hi = value_bounds_i128(module, u_outer)
        .or_else(|| value_bounds_i128(module, u_body))
        .and_then(|(_, hi)| (1 <= hi && hi <= i128::from(i64::MAX)).then_some(hi as i64));
    (
        int_interval_fact(1, u_hi),
        int_interval_fact(0, u_hi.map(|h| h - 1)),
        int_interval_fact(1, u_hi),
    )
}

fn emit_init_div(em: &mut LoopEmit<'_>, r: RegionId, anc: Option<NodeId>, s: ModSite) -> ValueId {
    match s.base_outer {
        None => s.j_init,
        Some(b0) => em.prim(
            r,
            anc,
            PrimOp::Add,
            &[b0, s.j_init],
            int_interval_fact(0, None),
        ),
    }
}

fn rewrite_proved_pos(
    module: &mut ZirModule,
    batch: &mut RewriteBatch,
    ctx: (RegionId, NodeId, RegionId),
    sites: &[ModSite],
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

    for &site in sites {
        let (u_pos_f, rem_f, next_f) = rem_facts(module, site.u_outer, site.u_body);
        let rem_0 = {
            let mut em = LoopEmit::new(module, batch, sp);
            let init_d = emit_init_div(&mut em, parent_rid, Some(theta_nid), site);
            em.prim(
                parent_rid,
                Some(theta_nid),
                PrimOp::Mod,
                &[init_d, site.u_outer],
                rem_f.clone(),
            )
        };
        let u_in_body = if module.values.get(site.u_body).map(|d| d.region) == Some(body_rid) {
            site.u_body
        } else {
            let u_p = append_theta_slot(
                module,
                ctx,
                site.u_outer,
                &u_pos_f,
                (&mut t_ins, &mut t_outs),
            );
            if let Some(breg) = module.regions.get_mut(body_rid) {
                breg.results.push(u_p);
            }
            u_p
        };
        let rem_p = append_theta_slot(module, ctx, rem_0, &rem_f, (&mut t_ins, &mut t_outs));
        if batch.subst.len() < module.values.len() {
            batch.subst.resize(module.values.len(), None);
        }
        let rem_next = {
            let mut em = LoopEmit::new(module, batch, sp);
            emit_wraparound_step(
                &mut em,
                body_rid,
                anc,
                (rem_p, u_in_body),
                (&rem_f, &next_f),
            )
        };
        if let Some(breg) = module.regions.get_mut(body_rid) {
            breg.results.push(rem_next);
        }
        batch.substitute(site.mod_out, rem_p);
        batch.mark_dead(site.mod_nid);
    }
    set_node_io(module, theta_nid, &t_ins, &t_outs);
}

type ThetaSig<'a> = (&'a [ValueId], &'a [EdgeFact], &'a [EdgeFact], &'a [ValueId]);

fn rewrite_unswitched(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    (parent_rid, theta_nid, body_rid): (RegionId, NodeId, RegionId),
    site: ModSite,
) {
    let sp = module.node_span(theta_nid).unwrap_or_else(Span::synthetic);
    let orig_ins = module.node_inputs(theta_nid).unwrap_or(&[]).to_vec();
    let orig_outs = module.node_outputs(theta_nid).unwrap_or(&[]).to_vec();
    let orig_ofacts = node_output_facts(module, theta_nid);
    let Some((src_params, src_res)) = module
        .regions
        .get(body_rid)
        .map(|r| (r.params.clone(), r.results.clone()))
    else {
        return;
    };
    let src_pfacts: Vec<EdgeFact> = src_params
        .iter()
        .map(|&p| module.edge_fact(p).cloned().unwrap_or_default())
        .collect();
    let sig: ThetaSig<'_> = (&orig_ins, &orig_ofacts, &src_pfacts, &src_res);
    let br_np = build_unswitched_arm(module, idx, batch, body_rid, sig, site, false);
    let br_pos = build_unswitched_arm(module, idx, batch, body_rid, sig, site, true);
    let (mut em, anc) = (LoopEmit::new(module, batch, sp), Some(theta_nid));
    let z0 = em.c_int(parent_rid, anc, 0);
    let bf = EdgeFact::typed(ZirType::Bool);
    let u_gt_0 = em.prim(parent_rid, anc, PrimOp::Gt, &[site.u_outer, z0], bf);
    let g_ins = [u_gt_0, site.u_outer];
    let g_outs = em.gamma2(parent_rid, anc, (br_np, br_pos), &g_ins, &orig_ofacts);
    for (&old_o, &new_o) in orig_outs.iter().zip(g_outs.iter()) {
        em.b.substitute(old_o, new_o);
    }
    em.b.mark_dead(theta_nid);
}

fn build_unswitched_arm(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    body_rid: RegionId,
    (orig_ins, orig_ofacts, src_pfacts, src_res): ThetaSig<'_>,
    site: ModSite,
    is_pos: bool,
) -> RegionId {
    let sp = Span::synthetic();
    let (u_pos_f, rem_f, next_f) = rem_facts(module, site.u_outer, site.u_body);
    let arm_u_f = if is_pos {
        u_pos_f
    } else {
        module.edge_fact(site.u_outer).cloned().unwrap_or_default()
    };
    let (br, p_br) = batch.create_region(
        module,
        RegionKind::GammaBranch,
        std::slice::from_ref(&arm_u_f),
    );
    let u_arm = p_br[0];
    let mut ins: Vec<ValueId> = orig_ins
        .iter()
        .map(|&v| if v == site.u_outer { u_arm } else { v })
        .collect();
    if !is_pos {
        let (arm_body, arm_params) = batch.create_region(module, RegionKind::ThetaBody, src_pfacts);
        let res = inline_region_filtered(
            batch,
            module,
            idx,
            body_rid,
            arm_body,
            None,
            &arm_params,
            &[(site.u_outer, u_arm)],
            &[],
            src_res,
        );
        set_region_results(module, arm_body, res);
        let mut em = LoopEmit::new(module, batch, sp);
        let outs = em.theta(br, None, arm_body, &ins, orig_ofacts);
        set_region_results(em.m, br, outs);
        return br;
    }
    let init_slot = {
        let mut em = LoopEmit::new(module, batch, sp);
        let d0 = emit_init_div(&mut em, br, None, site);
        em.prim(br, None, PrimOp::Mod, &[d0, u_arm], rem_f.clone())
    };
    let mut pfacts = src_pfacts.to_vec();
    pfacts.extend_from_slice(&[arm_u_f.clone(), rem_f.clone()]);
    let (arm_body, arm_params) = batch.create_region(module, RegionKind::ThetaBody, &pfacts);
    let n_orig = src_pfacts.len();
    let (u_p, slot_p) = (arm_params[n_orig], arm_params[n_orig + 1]);
    let mut res = inline_region_filtered(
        batch,
        module,
        idx,
        body_rid,
        arm_body,
        None,
        &arm_params[..n_orig],
        &[(site.u_outer, u_p), (site.mod_out, slot_p)],
        &[site.mod_nid],
        src_res,
    );
    let mut em = LoopEmit::new(module, batch, sp);
    let next_slot = emit_wraparound_step(&mut em, arm_body, None, (slot_p, u_p), (&rem_f, &next_f));
    res.extend_from_slice(&[u_p, next_slot]);
    set_region_results(em.m, arm_body, res);
    ins.extend_from_slice(&[u_arm, init_slot]);
    let mut ofacts = orig_ofacts.to_vec();
    ofacts.extend_from_slice(&[arm_u_f, rem_f]);
    let outs = em.theta(br, None, arm_body, &ins, &ofacts);
    set_region_results(em.m, br, outs[..orig_ofacts.len()].to_vec());
    br
}
