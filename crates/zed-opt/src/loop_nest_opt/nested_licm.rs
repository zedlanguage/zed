//! General nested-`Theta` loop-invariant exact-integer reduction hoisting (`Wave O23`,
//! strictly `O(|V| + |E|)`).
//!
//! Recognizes inner `Theta` reductions (`Shape A` direct `Theta`, `Shape B` pre-guarded
//! `Gamma(enter_pred, [br_zero, br_run { Theta }])`, and `Shape C` outer-trip guarded
//! `Gamma(i < n, [br_exit, br_step { Theta }])`) computing `acc' = acc + step` whose bounds
//! and `step` do not depend on any non-invariant outer `Theta` variable. Splits
//! `init_i + sum_j step(j)` (exact `int` or `@approx` float; refuses IEEE floats otherwise)
//! and guards possibly-trapping inner loops against 0-trip outer execution.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet, FxHashMap};
use zed_span::Span;
use zed_zir::{
    IdSpan, NodeId, NodeKind, RegionId, RegionKind, ValueId, ZirError, ZirModule, validate_module,
};

use crate::laws::clone::clone_region_tree;
use crate::laws::compact::compact_module;
use crate::laws::index::{ModuleIndex, RewriteBatch};
use crate::wave_o8_util::compute_region_preorder_and_crypto;

use super::signs::{outer_guard_is_zero_trip_sound, peel_load_param};
use super::util::{
    MatScope, can_materialize_outer, check_inner_reduction, collect_external_values,
    collect_subtree_regions, emit_guarded_hoisted_theta, emit_zero_const, materialize_outer_val,
    region_subtree_is_pure, region_subtree_may_trap, sole_used_slot,
};
use super::{
    LoopEmit, LoopNestOptConfig, LoopNestOptReport, finish_reassociated_slot, node_output_facts,
    set_node_io,
};

struct DirectHoist {
    site_region: RegionId,
    theta_nid: NodeId,
    inner_body: RegionId,
    acc_slot: usize,
    init_i: ValueId,
    acc_out: ValueId,
    fwd_map: FastHashMap<ValueId, ValueId>,
    outer_guard: Option<(ValueId, bool)>,
}

struct WhileHoist {
    gamma_nid: NodeId,
    enter_pred: ValueId,
    fwd: Vec<ValueId>,
    fwd_acc_idx: usize,
    br_zero: RegionId,
    br_run: RegionId,
    g_slot: usize,
    init_i: ValueId,
    acc_out: ValueId,
}

enum HoistKind {
    Direct(DirectHoist),
    While(WhileHoist),
}

struct OuterScope<'a> {
    ctx: (RegionId, NodeId, RegionId),
    subtree: &'a FastHashSet<RegionId>,
    inv_map: &'a FastHashMap<ValueId, ValueId>,
    init_map: &'a FastHashMap<ValueId, ValueId>,
    empty_fwd: FastHashMap<ValueId, ValueId>,
}

impl OuterScope<'_> {
    fn inv_mat<'s>(
        &'s self,
        site_region: RegionId,
        fwd_map: &'s FastHashMap<ValueId, ValueId>,
    ) -> MatScope<'s> {
        MatScope {
            ctx: self.ctx,
            site_region,
            subtree: self.subtree,
            fwd_map,
            map: self.inv_map,
        }
    }

    fn init_mat(&self) -> MatScope<'_> {
        MatScope {
            ctx: self.ctx,
            site_region: self.ctx.2,
            subtree: self.subtree,
            fwd_map: &self.empty_fwd,
            map: self.init_map,
        }
    }
}

/// Hoists loop-invariant nested `Theta` reductions across `module` in place.
///
/// # Errors
/// Returns [`ZirError`] if `module` fails structural validation.
pub fn hoist_nested_invariant_reductions(
    module: &mut ZirModule,
    approx_float: bool,
) -> Result<usize, ZirError> {
    validate_module(module)?;
    let cfg = LoopNestOptConfig {
        approx_float,
        ..LoopNestOptConfig::default()
    };
    let mut rep = LoopNestOptReport::default();
    hoist_nested_in_place(module, &cfg, &mut rep);
    if rep.nested_reductions_hoisted > 0 {
        validate_module(module)?;
    }
    Ok(rep.nested_reductions_hoisted)
}

pub(crate) fn hoist_nested_in_place(
    module: &mut ZirModule,
    cfg: &LoopNestOptConfig,
    report: &mut LoopNestOptReport,
) {
    let (preorder, in_crypto) = compute_region_preorder_and_crypto(module);
    let idx = ModuleIndex::build(module);
    let mut batch = RewriteBatch::new(module, usize::MAX);
    for parent_rid in preorder {
        let nodes = module
            .regions
            .get(parent_rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        for outer_nid in nodes {
            let Some(NodeKind::Theta { body: outer_body }) =
                module.nodes.get(outer_nid).map(|n| n.kind)
            else {
                continue;
            };
            if !in_crypto.get(parent_rid.index()).copied().unwrap_or(false)
                && !in_crypto.get(outer_body.index()).copied().unwrap_or(false)
            {
                let ctx = (parent_rid, outer_nid, outer_body);
                hoist_in_outer(module, &idx, &mut batch, ctx, cfg.approx_float, report);
            }
        }
    }
    if report.nested_reductions_hoisted > 0
        && let Ok(compacted) = compact_module(module, &mut batch)
    {
        *module = compacted;
    }
}

fn hoist_in_outer(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    ctx: (RegionId, NodeId, RegionId),
    approx_float: bool,
    report: &mut LoopNestOptReport,
) {
    let (_, outer_nid, outer_body) = ctx;
    let outer_ins = module.node_inputs(outer_nid).unwrap_or(&[]).to_vec();
    let Some((params, results, body_nodes)) = module
        .regions
        .get(outer_body)
        .map(|r| (r.params.clone(), r.results.clone(), r.nodes.clone()))
    else {
        return;
    };
    let (mut inv_map, mut init_map) = (FastHashMap::default(), FastHashMap::default());
    for (slot, (&bp, &iv)) in params.iter().zip(&outer_ins).enumerate() {
        init_map.insert(bp, iv);
        if results
            .get(1 + slot)
            .is_some_and(|&nv| peel_load_param(module, nv) == bp)
        {
            inv_map.insert(bp, iv);
        }
    }
    let subtree = collect_subtree_regions(module, outer_body);
    let sc = OuterScope {
        ctx,
        subtree: &subtree,
        inv_map: &inv_map,
        init_map: &init_map,
        empty_fwd: FastHashMap::default(),
    };
    let cands: Vec<HoistKind> = body_nodes
        .into_iter()
        .filter_map(|nid| match_candidate(module, idx, &sc, nid, approx_float))
        .collect();
    if cands.is_empty() {
        return;
    }
    let mut cur_ins = outer_ins;
    let mut cur_outs = module.node_outputs(outer_nid).unwrap_or(&[]).to_vec();
    let mut memo = FastHashMap::default();
    for cand in cands {
        let site = match cand {
            HoistKind::Direct(d) => {
                emit_direct_hoist(module, idx, batch, &sc, &mut memo, d, report)
            }
            HoistKind::While(w) => emit_while_hoist(module, idx, batch, &sc, &mut memo, w),
        };
        finish_reassociated_slot(module, batch, ctx, (&mut cur_ins, &mut cur_outs), site);
        report.nested_reductions_hoisted += 1;
    }
    set_node_io(module, outer_nid, &cur_ins, &cur_outs);
}

fn match_candidate(
    module: &ZirModule,
    idx: &ModuleIndex,
    sc: &OuterScope<'_>,
    nid: NodeId,
    approx: bool,
) -> Option<HoistKind> {
    match module.nodes.get(nid)?.kind {
        NodeKind::Theta { body } => match_direct(
            module,
            idx,
            sc,
            (sc.ctx.2, nid, body),
            &sc.empty_fwd,
            None,
            approx,
        ),
        NodeKind::Gamma { branches } => match_while(module, idx, sc, nid, branches, approx)
            .or_else(|| match_guarded_outer(module, idx, sc, nid, branches, approx)),
        _ => None,
    }
}

fn match_direct(
    module: &ZirModule,
    idx: &ModuleIndex,
    sc: &OuterScope<'_>,
    (site_region, theta_nid, inner_body): (RegionId, NodeId, RegionId),
    fwd_map: &FastHashMap<ValueId, ValueId>,
    outer_guard: Option<(ValueId, bool)>,
    approx: bool,
) -> Option<HoistKind> {
    let (t_ins, t_outs) = (
        module.node_inputs(theta_nid)?,
        module.node_outputs(theta_nid)?,
    );
    let acc_slot = sole_used_slot(idx, t_outs)?;
    check_inner_reduction(module, inner_body, acc_slot, approx)?;
    let ms = sc.inv_mat(site_region, fwd_map);
    let chk = |v: ValueId| can_materialize_outer(module, &ms, v);
    let ins_ok = t_ins
        .iter()
        .enumerate()
        .all(|(k, &v)| k == acc_slot || chk(v));
    let ext_ok = collect_external_values(module, inner_body)
        .into_iter()
        .all(chk);
    (ins_ok && ext_ok).then(|| {
        HoistKind::Direct(DirectHoist {
            site_region,
            theta_nid,
            inner_body,
            acc_slot,
            init_i: t_ins[acc_slot],
            acc_out: t_outs[acc_slot],
            fwd_map: fwd_map.clone(),
            outer_guard,
        })
    })
}

fn match_while(
    module: &ZirModule,
    idx: &ModuleIndex,
    sc: &OuterScope<'_>,
    gamma_nid: NodeId,
    branches: IdSpan,
    approx: bool,
) -> Option<HoistKind> {
    let &[br_zero, br_run] = module.gamma_branches(branches)? else {
        return None;
    };
    let (&enter_pred, fwd) = module.node_inputs(gamma_nid)?.split_first()?;
    let g_outs = module.node_outputs(gamma_nid)?;
    let g_slot = sole_used_slot(idx, g_outs)?;
    if !region_subtree_is_pure(module, br_zero) || !region_subtree_is_pure(module, br_run) {
        return None;
    }
    let rz = module.regions.get(br_zero)?;
    let z_res = peel_load_param(module, *rz.results.get(g_slot)?);
    let fwd_acc_idx = rz.params.iter().position(|&p| p == z_res)?;
    let rr = module.regions.get(br_run)?;
    let pr_acc = *rr.params.get(fwd_acc_idx)?;
    let mut inner_th = None;
    for &rnid in &rr.nodes {
        match module.nodes.get(rnid)?.kind {
            NodeKind::Theta { body } if inner_th.is_none() => inner_th = Some((rnid, body)),
            NodeKind::Const(_) | NodeKind::LoadParam { .. } | NodeKind::Return => {}
            _ => return None,
        }
    }
    let (th_nid, inner_body) = inner_th?;
    let (th_ins, th_outs) = (module.node_inputs(th_nid)?, module.node_outputs(th_nid)?);
    let rr_res = *rr.results.get(g_slot)?;
    let acc_slot = th_outs.iter().position(|&o| o == rr_res)?;
    let bad_acc = peel_load_param(module, *th_ins.get(acc_slot)?) != pr_acc
        || th_ins
            .iter()
            .enumerate()
            .any(|(k, &v)| k != acc_slot && peel_load_param(module, v) == pr_acc);
    if bad_acc {
        return None;
    }
    check_inner_reduction(module, inner_body, acc_slot, approx)?;
    let ms = sc.inv_mat(sc.ctx.2, &sc.empty_fwd);
    let chk = |v: ValueId| can_materialize_outer(module, &ms, v);
    let ext_ok = [br_zero, br_run]
        .into_iter()
        .all(|r| collect_external_values(module, r).into_iter().all(chk));
    if !chk(enter_pred)
        || !fwd
            .iter()
            .enumerate()
            .all(|(k, &v)| k == fwd_acc_idx || chk(v))
        || !ext_ok
    {
        return None;
    }
    Some(HoistKind::While(WhileHoist {
        gamma_nid,
        enter_pred,
        fwd: fwd.to_vec(),
        fwd_acc_idx,
        br_zero,
        br_run,
        g_slot,
        init_i: fwd[fwd_acc_idx],
        acc_out: g_outs[g_slot],
    }))
}

fn match_guarded_outer(
    module: &ZirModule,
    idx: &ModuleIndex,
    sc: &OuterScope<'_>,
    gamma_nid: NodeId,
    branches: IdSpan,
    approx: bool,
) -> Option<HoistKind> {
    let &[br_f, br_t] = module.gamma_branches(branches)? else {
        return None;
    };
    let (&sel, fwd) = module.node_inputs(gamma_nid)?.split_first()?;
    let init_ms = sc.init_mat();
    if !can_materialize_outer(module, &init_ms, sel) {
        return None;
    }
    for (br, run_on_true) in [(br_t, true), (br_f, false)] {
        let breg = module.regions.get(br)?;
        let fwd_map: FastHashMap<ValueId, ValueId> = breg
            .params
            .iter()
            .copied()
            .zip(fwd.iter().copied())
            .collect();
        let inv_ms = sc.inv_mat(sc.ctx.2, &sc.empty_fwd);
        let guard_sound = outer_guard_is_zero_trip_sound(module, sc.ctx.2, sel, run_on_true, |v| {
            can_materialize_outer(module, &inv_ms, v)
        });
        for &bnid in &breg.nodes {
            if let Some(NodeKind::Theta { body }) = module.nodes.get(bnid).map(|n| n.kind) {
                if region_subtree_may_trap(module, body) && !guard_sound {
                    continue;
                }
                let g = Some((sel, run_on_true));
                if let Some(hk) =
                    match_direct(module, idx, sc, (br, bnid, body), &fwd_map, g, approx)
                {
                    return Some(hk);
                }
            }
        }
    }
    None
}

fn emit_direct_hoist(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    sc: &OuterScope<'_>,
    memo: &mut FastHashMap<ValueId, ValueId>,
    d: DirectHoist,
    report: &mut LoopNestOptReport,
) -> (RegionId, NodeId, ValueId, ValueId, ValueId) {
    let (parent_rid, outer_nid, _) = sc.ctx;
    let sp = module.node_span(outer_nid).unwrap_or_else(Span::synthetic);
    let sum_f = module.edge_fact(d.acc_out).cloned().unwrap_or_default();
    let ms = sc.inv_mat(d.site_region, &d.fwd_map);
    let mut ext_map: FxHashMap<ValueId, ValueId> = FxHashMap::default();
    for ext in collect_external_values(module, d.inner_body) {
        ext_map.insert(ext, materialize_outer_val(module, batch, &ms, memo, ext));
    }
    let t_ins = module.node_inputs(d.theta_nid).unwrap_or(&[]).to_vec();
    let t_ofacts = node_output_facts(module, d.theta_nid);
    let mut m_ins: Vec<ValueId> = t_ins
        .iter()
        .enumerate()
        .map(|(k, &v)| {
            if k == d.acc_slot {
                v
            } else {
                materialize_outer_val(module, batch, &ms, memo, v)
            }
        })
        .collect();
    let guard = d
        .outer_guard
        .filter(|_| region_subtree_may_trap(module, d.inner_body));
    let h_sum = if let Some(g) = guard {
        report.nested_zero_trip_guarded += 1;
        let hb = clone_region_tree(
            batch,
            module,
            idx,
            d.inner_body,
            RegionKind::ThetaBody,
            &ext_map,
        );
        let init_ms = sc.init_mat();
        emit_guarded_hoisted_theta(
            module,
            batch,
            &init_ms,
            g,
            (hb, d.acc_slot, &mut m_ins, &t_ofacts, &sum_f),
        )
    } else {
        m_ins[d.acc_slot] =
            emit_zero_const(module, batch, (parent_rid, Some(outer_nid)), &sum_f.ty, sp);
        let hb = clone_region_tree(
            batch,
            module,
            idx,
            d.inner_body,
            RegionKind::ThetaBody,
            &ext_map,
        );
        LoopEmit::new(module, batch, sp).theta(parent_rid, Some(outer_nid), hb, &m_ins, &t_ofacts)
            [d.acc_slot]
    };
    (d.site_region, d.theta_nid, d.init_i, d.acc_out, h_sum)
}

fn emit_while_hoist(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    sc: &OuterScope<'_>,
    memo: &mut FastHashMap<ValueId, ValueId>,
    w: WhileHoist,
) -> (RegionId, NodeId, ValueId, ValueId, ValueId) {
    let (parent_rid, outer_nid, outer_body) = sc.ctx;
    let sp = module.node_span(outer_nid).unwrap_or_else(Span::synthetic);
    let sum_ty = module
        .edge_fact(w.acc_out)
        .map(|f| f.ty.clone())
        .unwrap_or_default();
    let ms = sc.inv_mat(outer_body, &sc.empty_fwd);
    let mut ext_map: FxHashMap<ValueId, ValueId> = FxHashMap::default();
    for root in [w.br_zero, w.br_run] {
        for ext in collect_external_values(module, root) {
            ext_map.insert(ext, materialize_outer_val(module, batch, &ms, memo, ext));
        }
    }
    let z_init = emit_zero_const(module, batch, (parent_rid, Some(outer_nid)), &sum_ty, sp);
    let mut g_ins = Vec::with_capacity(1 + w.fwd.len());
    g_ins.push(materialize_outer_val(
        module,
        batch,
        &ms,
        memo,
        w.enter_pred,
    ));
    for (k, &fv) in w.fwd.iter().enumerate() {
        g_ins.push(if k == w.fwd_acc_idx {
            z_init
        } else {
            materialize_outer_val(module, batch, &ms, memo, fv)
        });
    }
    let g_ofacts = node_output_facts(module, w.gamma_nid);
    let gk = RegionKind::GammaBranch;
    let hz = clone_region_tree(batch, module, idx, w.br_zero, gk, &ext_map);
    let hr = clone_region_tree(batch, module, idx, w.br_run, gk, &ext_map);
    let mut em = LoopEmit::new(module, batch, sp);
    let h_sum = em.gamma2(parent_rid, Some(outer_nid), (hz, hr), &g_ins, &g_ofacts)[w.g_slot];
    (outer_body, w.gamma_nid, w.init_i, w.acc_out, h_sum)
}
