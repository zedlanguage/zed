//! Phase 2C: Guarded-`Gamma` Horizontal-Fanout Multi-Consumer Carrier Fusion.
//!
//! Real Zed `loop i { ... while i < n; ... }` loops lower with a zero-trip
//! guard `Gamma(0 < bound, br_zero, br_run: Theta(...))`. When a non-escaping
//! guarded producer builds an intermediate carrier consumed by `k >= 2`
//! independent guarded consumers (and optional `ArrayLen`/`BytesLen` reads),
//! this module matches the cluster and delegates emission to
//! [`super::fanout_guarded_emit`].

#![forbid(unsafe_code)]

use zed_hash::FxHashSet;
use zed_num::Int;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, NodeId, NodeKind, PrimOp, Region, RegionId, ValueId, ZirError,
    ZirModule,
};

use super::analysis::{
    EscapeVerdict, UseDefIndex, check_non_escaping, const_int_of, is_empty_carrier, is_pure_region,
    node_ins, node_kind, node_out0,
};
use super::fanout_guarded_emit::{
    accs_closed_over_params, emit_fused_guarded, guarded_consumers_independent,
};
use super::hoist::{match_carrier_append, match_counted_iv};
use super::{CarrierFuseReport, CarrierKind, SkipReason, SkippedCarrierSite};

pub(super) struct GuardedProd {
    pub(super) outer_gamma: NodeId,
    pub(super) pred: ValueId,
    pub(super) br_run: RegionId,
    pub(super) g_fwd: Vec<ValueId>,
    pub(super) theta: NodeId,
    pub(super) body: RegionId,
    pub(super) carrier: CarrierKind,
    pub(super) iv_slot: usize,
    pub(super) buf_slot: usize,
    pub(super) bound: ValueId,
    pub(super) buf_out: ValueId,
    pub(super) elem_in_body: ValueId,
    pub(super) ascii_proven: bool,
}

pub(super) struct LiveAcc {
    pub(super) gamma_out: ValueId,
    pub(super) theta_slot: usize,
    pub(super) init_val: ValueId,
    pub(super) const_init: Option<(ConstVal, EdgeFact)>,
}

pub(super) struct GuardedCons {
    pub(super) outer_gamma: NodeId,
    pub(super) br_run: RegionId,
    pub(super) g_fwd: Vec<ValueId>,
    pub(super) theta: NodeId,
    pub(super) body: RegionId,
    pub(super) iv_slot: usize,
    pub(super) bound_slot: Option<usize>,
    pub(super) get_node: NodeId,
    pub(super) get_op: PrimOp,
    pub(super) get_out: ValueId,
    pub(super) accs: Vec<LiveAcc>,
}

/// Attempts guarded-`Gamma` horizontal-fanout fusion starting from `outer_gamma`.
pub(super) fn try_fuse_guarded_fanout(
    module: &mut ZirModule,
    idx: &UseDefIndex,
    func: FuncId,
    root_region: RegionId,
    outer_gamma: NodeId,
    seen_thetas: &mut FxHashSet<NodeId>,
    report: &mut CarrierFuseReport,
) -> Result<bool, ZirError> {
    let Some(prod) = match_guarded_producer(module, idx, outer_gamma) else {
        return Ok(false);
    };
    let Some((len_nodes, consumers)) =
        match_guarded_consumers(module, idx, func, root_region, &prod, report)
    else {
        return Ok(false);
    };
    seen_thetas.insert(prod.outer_gamma);
    seen_thetas.insert(prod.theta);
    for c in &consumers {
        seen_thetas.insert(c.outer_gamma);
        seen_thetas.insert(c.theta);
    }
    emit_fused_guarded(
        module,
        func,
        root_region,
        &prod,
        &len_nodes,
        &consumers,
        report,
    )?;
    Ok(true)
}

fn resolve_branch_val(reg: &Region, g_fwd: &[ValueId], val: ValueId) -> ValueId {
    reg.params
        .iter()
        .position(|&p| p == val)
        .and_then(|k| g_fwd.get(k).copied())
        .unwrap_or(val)
}

fn match_zero_lt_pred(module: &ZirModule, idx: &UseDefIndex, pred: ValueId) -> Option<ValueId> {
    let nid = idx.def_of(pred)?;
    if node_kind(module, nid) != Some(NodeKind::Prim(PrimOp::Lt)) {
        return None;
    }
    let ins = node_ins(module, nid);
    (ins.len() == 2 && const_int_of(module, idx, ins[0]) == Some(Int::from(0))).then_some(ins[1])
}

fn find_sole_pure_theta(module: &ZirModule, rid: RegionId) -> Option<(NodeId, RegionId)> {
    let reg = module.regions.get(rid)?;
    let mut found = None;
    for &nid in &reg.nodes {
        match node_kind(module, nid) {
            Some(NodeKind::Theta { body }) => {
                if found.is_some() || !is_pure_region(module, body) {
                    return None;
                }
                found = Some((nid, body));
            }
            Some(NodeKind::Const(_) | NodeKind::Prim(_)) => {}
            _ => return None,
        }
    }
    found
}

fn match_guarded_producer(
    module: &ZirModule,
    idx: &UseDefIndex,
    gamma: NodeId,
) -> Option<GuardedProd> {
    let Some(NodeKind::Gamma { branches }) = node_kind(module, gamma) else {
        return None;
    };
    let &[br_zero, br_run] = module.gamma_branches(branches)? else {
        return None;
    };
    if !is_pure_region(module, br_zero) || !is_pure_region(module, br_run) {
        return None;
    }
    let g_ins = node_ins(module, gamma);
    let g_outs = module.node_outputs(gamma)?;
    let pred = *g_ins.first()?;
    let g_fwd = &g_ins[1..];
    let bound = match_zero_lt_pred(module, idx, pred)?;
    let (theta, body) = find_sole_pure_theta(module, br_run)?;

    let (rreg, zreg, breg) = (
        module.regions.get(br_run)?,
        module.regions.get(br_zero)?,
        module.regions.get(body)?,
    );
    let t_ins: Vec<ValueId> = node_ins(module, theta)
        .iter()
        .map(|&v| resolve_branch_val(rreg, g_fwd, v))
        .collect();
    let (iv_slot, t_bound_raw) = match_counted_iv(module, idx, &t_ins, breg)?;
    let t_bound = resolve_branch_val(rreg, g_fwd, t_bound_raw);
    if t_bound != bound {
        return None;
    }
    let (buf_slot, carrier, elem_in_body, ascii_proven) =
        match_carrier_append(module, idx, &t_ins, breg)?;
    let t_out_buf = *module.node_outputs(theta)?.get(buf_slot)?;
    let g_slot = rreg.results.iter().position(|&v| v == t_out_buf)?;
    let zero_buf = resolve_branch_val(zreg, g_fwd, *zreg.results.get(g_slot)?);
    if is_empty_carrier(module, idx, zero_buf) != Some(carrier) {
        return None;
    }
    for (slot, &out_v) in g_outs.iter().enumerate() {
        if slot != g_slot && (!idx.uses_of(out_v).is_empty() || idx.is_region_result(out_v)) {
            return None;
        }
    }
    Some(GuardedProd {
        outer_gamma: gamma,
        pred,
        br_run,
        g_fwd: g_fwd.to_vec(),
        theta,
        body,
        carrier,
        iv_slot,
        buf_slot,
        bound,
        buf_out: g_outs[g_slot],
        elem_in_body,
        ascii_proven,
    })
}

fn collect_carrier_lens(
    module: &ZirModule,
    idx: &UseDefIndex,
    buf_out: ValueId,
    carrier: CarrierKind,
) -> Vec<NodeId> {
    idx.uses_of(buf_out)
        .iter()
        .filter(|u| {
            matches!(
                (carrier, node_kind(module, u.node)),
                (CarrierKind::Bytes, Some(NodeKind::Prim(PrimOp::BytesLen)))
                    | (
                        CarrierKind::Utf8String,
                        Some(NodeKind::Prim(PrimOp::StrByteLen | PrimOp::StrLen))
                    )
                    | (
                        CarrierKind::Array | CarrierKind::Seq,
                        Some(NodeKind::Prim(PrimOp::ArrayLen))
                    )
            )
        })
        .map(|u| u.node)
        .collect()
}

fn match_guarded_consumers(
    module: &ZirModule,
    idx: &UseDefIndex,
    func: FuncId,
    root_region: RegionId,
    prod: &GuardedProd,
    report: &mut CarrierFuseReport,
) -> Option<(Vec<NodeId>, Vec<GuardedCons>)> {
    let len_nodes = collect_carrier_lens(module, idx, prod.buf_out, prod.carrier);
    if len_nodes.is_empty() {
        return None;
    }
    let len_vals: FxHashSet<ValueId> = len_nodes
        .iter()
        .filter_map(|&ln| node_out0(module, ln))
        .collect();
    let root_nodes = module.regions.get(root_region)?.nodes.as_slice();
    let prod_pos = root_nodes.iter().position(|&n| n == prod.outer_gamma)?;

    let mut consumers = Vec::new();
    for &nid in &root_nodes[prod_pos + 1..] {
        if let Some(c) = match_one_guarded_consumer(
            module, idx, func, root_nodes, prod_pos, prod, &len_vals, nid, report,
        ) {
            consumers.push(c);
        }
    }
    if consumers.len() < 2 || !guarded_consumers_independent(module, &consumers) {
        return None;
    }
    let mut allowed: Vec<NodeId> = Vec::with_capacity(len_nodes.len() + consumers.len() * 3);
    allowed.extend_from_slice(&len_nodes);
    for c in &consumers {
        allowed.extend([c.outer_gamma, c.theta, c.get_node]);
    }
    if let EscapeVerdict::Escapes(reason) = check_non_escaping(module, idx, prod.buf_out, &allowed)
    {
        report.stats.sites_skipped += 1;
        report.skipped.push(SkippedCarrierSite {
            func,
            node: prod.outer_gamma,
            carrier: prod.carrier,
            reason,
        });
        return None;
    }
    Some((len_nodes, consumers))
}

#[expect(
    clippy::too_many_arguments,
    reason = "guarded consumer matcher validates guard, IV, element read, and live accs"
)]
fn match_one_guarded_consumer(
    module: &ZirModule,
    idx: &UseDefIndex,
    func: FuncId,
    root_nodes: &[NodeId],
    prod_pos: usize,
    prod: &GuardedProd,
    len_vals: &FxHashSet<ValueId>,
    gamma: NodeId,
    report: &mut CarrierFuseReport,
) -> Option<GuardedCons> {
    let Some(NodeKind::Gamma { branches }) = node_kind(module, gamma) else {
        return None;
    };
    let &[br_zero, br_run] = module.gamma_branches(branches)? else {
        return None;
    };
    if !is_pure_region(module, br_zero) || !is_pure_region(module, br_run) {
        return None;
    }
    let g_ins = node_ins(module, gamma);
    let g_outs = module.node_outputs(gamma)?;
    let pred = *g_ins.first()?;
    let g_fwd = &g_ins[1..];
    let guard_bound = match_zero_lt_pred(module, idx, pred)?;
    if !len_vals.contains(&guard_bound) {
        return None;
    }
    let (theta, body) = find_sole_pure_theta(module, br_run)?;
    let (rreg, zreg, breg) = (
        module.regions.get(br_run)?,
        module.regions.get(br_zero)?,
        module.regions.get(body)?,
    );
    let t_ins: Vec<ValueId> = node_ins(module, theta)
        .iter()
        .map(|&v| resolve_branch_val(rreg, g_fwd, v))
        .collect();
    let (iv_slot, t_bound_raw) = match_counted_iv(module, idx, &t_ins, breg)?;
    let t_bound = resolve_branch_val(rreg, g_fwd, t_bound_raw);
    if t_bound != guard_bound {
        return None;
    }
    let buf_slot = t_ins.iter().position(|&v| v == prod.buf_out);
    let bound_slot = t_ins.iter().position(|&v| v == guard_bound);
    let carrier_ref = buf_slot.map_or(prod.buf_out, |s| breg.params[s]);
    let (get_node, get_op, get_out) = match_body_carrier_get(
        module,
        func,
        prod,
        body,
        carrier_ref,
        breg.params[iv_slot],
        report,
    )?;
    let accs = extract_live_accs(
        module, idx, root_nodes, prod_pos, g_fwd, g_outs, zreg, rreg, theta, &t_ins, iv_slot,
        buf_slot,
    )?;
    if accs.is_empty() || !accs_closed_over_params(module, breg, iv_slot, bound_slot, &accs) {
        return None;
    }
    Some(GuardedCons {
        outer_gamma: gamma,
        br_run,
        g_fwd: g_fwd.to_vec(),
        theta,
        body,
        iv_slot,
        bound_slot,
        get_node,
        get_op,
        get_out,
        accs,
    })
}

fn match_body_carrier_get(
    module: &ZirModule,
    func: FuncId,
    prod: &GuardedProd,
    body: RegionId,
    carrier_ref: ValueId,
    p_iv: ValueId,
    report: &mut CarrierFuseReport,
) -> Option<(NodeId, PrimOp, ValueId)> {
    let bnodes = module.regions.get(body)?.nodes.as_slice();
    let mut found = None;
    for &nid in bnodes {
        let ins = node_ins(module, nid);
        if !ins.contains(&carrier_ref) {
            continue;
        }
        let Some(NodeKind::Prim(op)) = node_kind(module, nid) else {
            return None;
        };
        if ins != [carrier_ref, p_iv] || found.is_some() {
            return None;
        }
        if matches!(
            (prod.carrier, op),
            (CarrierKind::Utf8String, PrimOp::StrByteAt)
        ) && !prod.ascii_proven
        {
            report.stats.sites_skipped += 1;
            report.skipped.push(SkippedCarrierSite {
                func,
                node: nid,
                carrier: CarrierKind::Utf8String,
                reason: SkipReason::Utf8BoundaryUnsafe,
            });
            return None;
        }
        let valid = matches!(
            (prod.carrier, op),
            (CarrierKind::Bytes, PrimOp::BytesGet)
                | (CarrierKind::Array | CarrierKind::Seq, PrimOp::ArrayGet)
                | (
                    CarrierKind::Utf8String,
                    PrimOp::StrCharAt | PrimOp::StrByteAt
                )
        );
        if !valid {
            return None;
        }
        found = Some((nid, op, node_out0(module, nid)?));
    }
    found
}

#[expect(
    clippy::too_many_arguments,
    reason = "extracting live consumer accumulators validates zero-trip init parity and dominance"
)]
fn extract_live_accs(
    module: &ZirModule,
    idx: &UseDefIndex,
    root_nodes: &[NodeId],
    prod_pos: usize,
    g_fwd: &[ValueId],
    g_outs: &[ValueId],
    zreg: &Region,
    rreg: &Region,
    theta: NodeId,
    t_ins: &[ValueId],
    iv_slot: usize,
    buf_slot: Option<usize>,
) -> Option<Vec<LiveAcc>> {
    let t_outs = module.node_outputs(theta)?;
    let mut accs = Vec::new();
    let mut seen_slots = FxHashSet::default();
    for (g_slot, &g_out) in g_outs.iter().enumerate() {
        if idx.uses_of(g_out).is_empty() && !idx.is_region_result(g_out) {
            continue;
        }
        let rv = *rreg.results.get(g_slot)?;
        let t_slot = t_outs.iter().position(|&o| o == rv)?;
        if t_slot == iv_slot || Some(t_slot) == buf_slot || !seen_slots.insert(t_slot) {
            return None;
        }
        let init_val = t_ins[t_slot];
        let zero_val = resolve_branch_val(zreg, g_fwd, *zreg.results.get(g_slot)?);
        if init_val != zero_val {
            return None;
        }
        let const_init = resolve_dominating_or_const(module, idx, root_nodes, prod_pos, init_val)?;
        accs.push(LiveAcc {
            gamma_out: g_out,
            theta_slot: t_slot,
            init_val,
            const_init,
        });
    }
    Some(accs)
}

fn resolve_dominating_or_const(
    module: &ZirModule,
    idx: &UseDefIndex,
    root_nodes: &[NodeId],
    prod_pos: usize,
    val: ValueId,
) -> Option<Option<(ConstVal, EdgeFact)>> {
    let Some(def) = idx.def_of(val) else {
        return Some(None);
    };
    let Some(pos) = root_nodes.iter().position(|&n| n == def) else {
        return Some(None);
    };
    if pos < prod_pos {
        return Some(None);
    }
    let Some(NodeKind::Const(cid)) = node_kind(module, def) else {
        return None;
    };
    let cval = module.const_val(cid)?.clone();
    let fact = module.edge_fact(val).cloned().unwrap_or_default();
    Some(Some((cval, fact)))
}
