//! Phase 2: Producer-Consumer Carrier Hoisting (`ElidedCarrierPlan::FusedStream`).
//!
//! Recognizes non-escaping counted producer `Theta` loops building `Bytes`,
//! `Utf8String`, `Array`, or `Seq` carriers feeding a non-escaping counted
//! consumer `Theta` loop (with optional ASCII-safe `StrFromBytes` / `StrBytes`
//! bridges) and fuses them into a single zero-allocation `Theta`.

#![forbid(unsafe_code)]

use zed_hash::FxHashSet;
use zed_num::Int;
use zed_zir::{
    ConstVal, FuncId, NodeId, NodeKind, PrimOp, Region, RegionId, ValueId, ZirError, ZirModule,
};

use super::analysis::{
    EscapeVerdict, UseDefIndex, check_non_escaping, const_int_of, is_ascii_codepoint_expr,
    is_pure_region, is_str_edge, node_ins, node_kind, node_out0,
};
use super::hoist_emit::emit_fused_stream_theta;
use super::{CarrierFuseReport, CarrierKind, SkipReason, SkippedCarrierSite};

pub(super) struct ProducerInfo {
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

pub(super) struct ConsumerInfo {
    pub(super) theta: NodeId,
    pub(super) body: RegionId,
    pub(super) iv_slot: usize,
    pub(super) len_node: NodeId,
    pub(super) bridge_node: Option<NodeId>,
    pub(super) get_op: PrimOp,
    pub(super) get_out: ValueId,
    pub(super) acc_slots: Vec<usize>,
}

/// Runs Phase 2 producer-consumer carrier hoisting over `root_region`.
pub(super) fn hoist_producer_consumer_carriers(
    module: &mut ZirModule,
    func: FuncId,
    root_region: RegionId,
    report: &mut CarrierFuseReport,
) -> Result<(), ZirError> {
    let mut seen_thetas: FxHashSet<NodeId> = FxHashSet::default();
    let mut fused_any = true;
    while fused_any {
        fused_any = false;
        let idx = UseDefIndex::build(module, root_region);
        let nodes = module
            .regions
            .get(root_region)
            .map_or_else(Vec::new, |r| r.nodes.clone());
        for nid in nodes {
            if seen_thetas.contains(&nid) {
                continue;
            }
            let Some(prod) = match_producer_theta(module, &idx, nid) else {
                continue;
            };
            let Some(cons) = match_consumer_for_producer(module, &idx, func, &prod, report) else {
                continue;
            };
            seen_thetas.insert(prod.theta);
            seen_thetas.insert(cons.theta);
            if !verify_carrier_non_escaping(module, &idx, func, &prod, &cons, report) {
                continue;
            }
            emit_fused_stream_theta(module, func, root_region, &prod, &cons, report)?;
            fused_any = true;
            break;
        }
    }
    Ok(())
}

fn verify_carrier_non_escaping(
    module: &ZirModule,
    idx: &UseDefIndex,
    func: FuncId,
    prod: &ProducerInfo,
    cons: &ConsumerInfo,
    report: &mut CarrierFuseReport,
) -> bool {
    let mut allowed = vec![cons.len_node, cons.theta];
    if let Some(br) = cons.bridge_node {
        allowed.push(br);
    }
    if let EscapeVerdict::Escapes(reason) = check_non_escaping(module, idx, prod.buf_out, &allowed)
    {
        report.stats.sites_skipped += 1;
        report.skipped.push(SkippedCarrierSite {
            func,
            node: prod.theta,
            carrier: prod.carrier,
            reason,
        });
        return false;
    }
    if let Some(br) = cons.bridge_node
        && let Some(br_out) = module.node_outputs(br).and_then(|o| o.first().copied())
        && let EscapeVerdict::Escapes(reason) =
            check_non_escaping(module, idx, br_out, &[cons.len_node, cons.theta])
    {
        report.stats.sites_skipped += 1;
        report.skipped.push(SkippedCarrierSite {
            func,
            node: br,
            carrier: prod.carrier,
            reason,
        });
        return false;
    }
    true
}

fn match_producer_theta(
    module: &ZirModule,
    idx: &UseDefIndex,
    theta: NodeId,
) -> Option<ProducerInfo> {
    let Some(NodeKind::Theta { body }) = node_kind(module, theta) else {
        return None;
    };
    if !is_pure_region(module, body) {
        return None;
    }
    let ins = node_ins(module, theta);
    let outs = module.node_outputs(theta).unwrap_or(&[]);
    let body_reg = module.regions.get(body)?;
    let (iv_slot, bound) = match_counted_iv(module, idx, ins, body_reg)?;
    let (buf_slot, carrier, elem_in_body, ascii_proven) =
        match_carrier_append(module, idx, ins, body_reg)?;
    Some(ProducerInfo {
        theta,
        body,
        carrier,
        iv_slot,
        buf_slot,
        bound,
        buf_out: outs[buf_slot],
        elem_in_body,
        ascii_proven,
    })
}

fn match_counted_iv(
    module: &ZirModule,
    idx: &UseDefIndex,
    theta_ins: &[ValueId],
    body_reg: &Region,
) -> Option<(usize, ValueId)> {
    let cond_nid = idx.def_of(body_reg.results[0])?;
    if node_kind(module, cond_nid) != Some(NodeKind::Prim(PrimOp::Lt)) {
        return None;
    }
    let c_ins = node_ins(module, cond_nid);
    let bound = resolve_invariant_in_theta(theta_ins, body_reg, c_ins[1])?;
    for (slot, &init_val) in theta_ins.iter().enumerate() {
        if const_int_of(module, idx, init_val) != Some(Int::from(0))
            || body_reg.results[slot + 1] != c_ins[0]
        {
            continue;
        }
        let add_nid = idx.def_of(c_ins[0])?;
        if node_kind(module, add_nid) == Some(NodeKind::Prim(PrimOp::Add)) {
            let a_ins = node_ins(module, add_nid);
            if a_ins[0] == body_reg.params[slot]
                && const_int_of(module, idx, a_ins[1]) == Some(Int::from(1))
            {
                return Some((slot, bound));
            }
        }
    }
    None
}

fn resolve_invariant_in_theta(
    theta_ins: &[ValueId],
    body_reg: &Region,
    val: ValueId,
) -> Option<ValueId> {
    if let Some(pos) = body_reg.params.iter().position(|&p| p == val) {
        return (body_reg.results.get(pos + 1) == Some(&val)).then_some(theta_ins[pos]);
    }
    Some(val)
}

fn match_carrier_append(
    module: &ZirModule,
    idx: &UseDefIndex,
    theta_ins: &[ValueId],
    body_reg: &Region,
) -> Option<(usize, CarrierKind, ValueId, bool)> {
    for (slot, &init_val) in theta_ins.iter().enumerate() {
        let Some(carrier) = is_empty_carrier(module, idx, init_val) else {
            continue;
        };
        let p_buf = body_reg.params[slot];
        let next_buf = body_reg.results[slot + 1];
        let Some(upd_nid) = idx.def_of(next_buf) else {
            continue;
        };
        let u_ins = node_ins(module, upd_nid);
        if u_ins.len() != 2 || u_ins[0] != p_buf {
            continue;
        }
        let Some(kind) = node_kind(module, upd_nid) else {
            continue;
        };
        match (carrier, kind) {
            (CarrierKind::Bytes, NodeKind::Prim(PrimOp::BytesConcat)) => {
                if let Some(elem) = extract_singleton_elem(module, idx, u_ins[1], PrimOp::BytesMake)
                {
                    return Some((
                        slot,
                        CarrierKind::Bytes,
                        elem,
                        is_ascii_codepoint_expr(module, idx, elem),
                    ));
                }
            }
            (CarrierKind::Utf8String, NodeKind::Prim(PrimOp::Add))
                if is_str_edge(module, next_buf) =>
            {
                if let Some((cp, ascii)) = extract_str_unit_elem(module, idx, u_ins[1]) {
                    return Some((slot, CarrierKind::Utf8String, cp, ascii));
                }
            }
            (CarrierKind::Array, NodeKind::Prim(PrimOp::ArrayPush)) => {
                return Some((slot, CarrierKind::Array, u_ins[1], false));
            }
            (CarrierKind::Array, NodeKind::Prim(PrimOp::ArrayConcat)) => {
                if let Some(elem) = extract_singleton_elem(module, idx, u_ins[1], PrimOp::ArrayMake)
                {
                    return Some((slot, CarrierKind::Array, elem, false));
                }
            }
            (CarrierKind::Seq, NodeKind::Prim(PrimOp::SeqConcat)) => {
                if let Some(elem) = extract_singleton_elem(module, idx, u_ins[1], PrimOp::SeqMake) {
                    return Some((slot, CarrierKind::Seq, elem, false));
                }
            }
            _ => {}
        }
    }
    None
}

fn is_empty_carrier(module: &ZirModule, idx: &UseDefIndex, val: ValueId) -> Option<CarrierKind> {
    let nid = idx.def_of(val)?;
    let empty_ins = module.node_inputs(nid).is_some_and(<[ValueId]>::is_empty);
    match node_kind(module, nid) {
        Some(NodeKind::Prim(PrimOp::BytesMake)) if empty_ins => Some(CarrierKind::Bytes),
        Some(NodeKind::Prim(PrimOp::ArrayMake)) if empty_ins => Some(CarrierKind::Array),
        Some(NodeKind::Prim(PrimOp::SeqMake)) if empty_ins => Some(CarrierKind::Seq),
        Some(NodeKind::Const(cid)) => match module.const_val(cid) {
            Some(ConstVal::Bytes(bs)) if bs.is_empty() => Some(CarrierKind::Bytes),
            Some(ConstVal::Str(s)) if s.is_empty() => Some(CarrierKind::Utf8String),
            _ => None,
        },
        _ => None,
    }
}

fn extract_singleton_elem(
    module: &ZirModule,
    idx: &UseDefIndex,
    val: ValueId,
    make_op: PrimOp,
) -> Option<ValueId> {
    let nid = idx.def_of(val)?;
    if node_kind(module, nid) != Some(NodeKind::Prim(make_op)) {
        return None;
    }
    let ins = node_ins(module, nid);
    (ins.len() == 1).then_some(ins[0])
}

fn extract_str_unit_elem(
    module: &ZirModule,
    idx: &UseDefIndex,
    piece: ValueId,
) -> Option<(ValueId, bool)> {
    let nid = idx.def_of(piece)?;
    let &[arg0] = node_ins(module, nid) else {
        return None;
    };
    match node_kind(module, nid) {
        Some(NodeKind::Prim(PrimOp::StrFromCodepoint)) => {
            Some((arg0, is_ascii_codepoint_expr(module, idx, arg0)))
        }
        Some(NodeKind::Prim(PrimOp::StrLower | PrimOp::StrUpper | PrimOp::StrTrim)) => {
            let (cp, ascii) = extract_str_unit_elem(module, idx, arg0)?;
            ascii.then_some((cp, true))
        }
        _ => None,
    }
}

fn match_consumer_for_producer(
    module: &ZirModule,
    idx: &UseDefIndex,
    func: FuncId,
    prod: &ProducerInfo,
    report: &mut CarrierFuseReport,
) -> Option<ConsumerInfo> {
    let (carrier_val, bridge_node, eff_carrier) =
        find_bridge_or_direct(module, idx, func, prod, report)?;
    let (len_nodes, c_theta) = find_len_and_consumer_theta(module, idx, carrier_val, eff_carrier)?;
    let Some(NodeKind::Theta { body }) = node_kind(module, c_theta) else {
        return None;
    };
    if !is_pure_region(module, body) {
        return None;
    }
    let ins = node_ins(module, c_theta);
    let body_reg = module.regions.get(body)?;
    let (iv_slot, c_bound) = match_counted_iv(module, idx, ins, body_reg)?;
    let len_node = len_nodes
        .into_iter()
        .find(|&ln| node_out0(module, ln) == Some(c_bound))?;
    let buf_slot = ins.iter().position(|&v| v == carrier_val).unwrap_or(0);
    let p_buf = body_reg.params[buf_slot];
    let (get_op, get_out) = match_consumer_get(
        module,
        idx,
        func,
        prod,
        eff_carrier,
        p_buf,
        body_reg.params[iv_slot],
        report,
    )?;
    let bound_slot = ins.iter().position(|&v| v == c_bound);
    let acc_slots = (0..ins.len())
        .filter(|&s| s != iv_slot && s != buf_slot && Some(s) != bound_slot)
        .collect();
    Some(ConsumerInfo {
        theta: c_theta,
        body,
        iv_slot,
        len_node,
        bridge_node,
        get_op,
        get_out,
        acc_slots,
    })
}

fn find_len_and_consumer_theta(
    module: &ZirModule,
    idx: &UseDefIndex,
    carrier_val: ValueId,
    eff_carrier: CarrierKind,
) -> Option<(Vec<NodeId>, NodeId)> {
    let mut len_nodes = Vec::new();
    let mut cons_theta = None;
    for u in idx.uses_of(carrier_val) {
        match node_kind(module, u.node) {
            Some(NodeKind::Prim(PrimOp::BytesLen)) if eff_carrier == CarrierKind::Bytes => {
                len_nodes.push(u.node);
            }
            Some(NodeKind::Prim(PrimOp::StrByteLen | PrimOp::StrLen))
                if eff_carrier == CarrierKind::Utf8String =>
            {
                len_nodes.push(u.node);
            }
            Some(NodeKind::Prim(PrimOp::ArrayLen))
                if matches!(eff_carrier, CarrierKind::Array | CarrierKind::Seq) =>
            {
                len_nodes.push(u.node);
            }
            Some(NodeKind::Theta { .. }) => cons_theta = Some(u.node),
            _ => {}
        }
    }
    (!len_nodes.is_empty()).then_some((len_nodes, cons_theta?))
}

#[expect(
    clippy::too_many_arguments,
    reason = "consumer get matcher validates carrier kind, ASCII safety, induction var, and skip reporting"
)]
fn match_consumer_get(
    module: &ZirModule,
    idx: &UseDefIndex,
    func: FuncId,
    prod: &ProducerInfo,
    eff_carrier: CarrierKind,
    p_buf: ValueId,
    p_iv: ValueId,
    report: &mut CarrierFuseReport,
) -> Option<(PrimOp, ValueId)> {
    let [only_use] = idx.uses_of(p_buf) else {
        return None;
    };
    let get_node = only_use.node;
    let Some(NodeKind::Prim(get_op)) = node_kind(module, get_node) else {
        return None;
    };
    let g_ins = node_ins(module, get_node);
    if g_ins != [p_buf, p_iv] {
        return None;
    }
    if matches!(
        (eff_carrier, get_op),
        (CarrierKind::Utf8String, PrimOp::StrByteAt)
    ) && !prod.ascii_proven
    {
        report.stats.sites_skipped += 1;
        report.skipped.push(SkippedCarrierSite {
            func,
            node: get_node,
            carrier: CarrierKind::Utf8String,
            reason: SkipReason::Utf8BoundaryUnsafe,
        });
        return None;
    }
    let valid = matches!(
        (eff_carrier, get_op),
        (CarrierKind::Bytes, PrimOp::BytesGet)
            | (CarrierKind::Array | CarrierKind::Seq, PrimOp::ArrayGet)
            | (
                CarrierKind::Utf8String,
                PrimOp::StrCharAt | PrimOp::StrByteAt
            )
    );
    valid
        .then(|| node_out0(module, get_node).map(|o| (get_op, o)))
        .flatten()
}

fn find_bridge_or_direct(
    module: &ZirModule,
    idx: &UseDefIndex,
    func: FuncId,
    prod: &ProducerInfo,
    report: &mut CarrierFuseReport,
) -> Option<(ValueId, Option<NodeId>, CarrierKind)> {
    if let [only] = idx.uses_of(prod.buf_out) {
        let kind = node_kind(module, only.node);
        let bridged = match (prod.carrier, kind) {
            (CarrierKind::Bytes, Some(NodeKind::Prim(PrimOp::StrFromBytes))) => {
                Some(CarrierKind::Utf8String)
            }
            (CarrierKind::Utf8String, Some(NodeKind::Prim(PrimOp::StrBytes))) => {
                Some(CarrierKind::Bytes)
            }
            _ => None,
        };
        if let Some(target_kind) = bridged {
            if !prod.ascii_proven {
                report.stats.sites_skipped += 1;
                report.skipped.push(SkippedCarrierSite {
                    func,
                    node: only.node,
                    carrier: prod.carrier,
                    reason: SkipReason::Utf8BoundaryUnsafe,
                });
                return None;
            }
            return node_out0(module, only.node).map(|out| (out, Some(only.node), target_kind));
        }
    }
    Some((prod.buf_out, None, prod.carrier))
}
