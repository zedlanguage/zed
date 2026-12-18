//! Phase 2B: Horizontal-Fanout Multi-Consumer Carrier Fusion.
//!
//! Fuses a single non-escaping counted producer `Theta` feeding `k >= 2`
//! independent level-0 counted consumer `Theta` loops (e.g. `sum`, `min`, `max`,
//! `count` over the same intermediate array/bytes/string) into ONE single
//! zero-allocation `Theta` loop, preserving exact left-to-right IEEE-754 order
//! and Perceus RC soundness.

#![forbid(unsafe_code)]

use zed_hash::{FxHashMap, FxHashSet};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, NodeId, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirError, ZirModule, ZirType,
};

use super::analysis::{
    EscapeVerdict, UseDefIndex, check_non_escaping, is_pure_region, node_ins, node_kind, node_out0,
};
use super::hoist::{
    ConsumerInfo, ProducerInfo, find_bridge_or_direct, match_consumer_get, match_counted_iv,
};
use super::hoist_emit::{clone_snap, record_fused_cert, snapshot_region_defs};
use super::rewrite::{ZirEmit, replace_value_in_tree, splice_tail_before};
use super::{CarrierFuseReport, CarrierKind, SkippedCarrierSite};

/// Attempts horizontal-fanout fusion for `prod` when `>= 2` independent counted
/// consumers read its carrier. Returns `Ok(true)` if fused.
pub(super) fn try_fuse_fanout(
    module: &mut ZirModule,
    idx: &UseDefIndex,
    func: FuncId,
    root_region: RegionId,
    prod: &ProducerInfo,
    seen_thetas: &mut FxHashSet<NodeId>,
    report: &mut CarrierFuseReport,
) -> Result<bool, ZirError> {
    let Some(consumers) = match_fanout_consumers(module, idx, func, root_region, prod, report)
    else {
        return Ok(false);
    };
    seen_thetas.insert(prod.theta);
    for c in &consumers {
        seen_thetas.insert(c.theta);
    }
    emit_fused_fanout_theta(module, func, root_region, prod, &consumers, report)?;
    Ok(true)
}

fn match_fanout_consumers(
    module: &ZirModule,
    idx: &UseDefIndex,
    func: FuncId,
    root_region: RegionId,
    prod: &ProducerInfo,
    report: &mut CarrierFuseReport,
) -> Option<Vec<ConsumerInfo>> {
    let (carrier_val, bridge_node, eff_carrier) =
        find_bridge_or_direct(module, idx, func, prod, report)?;
    let (len_nodes, mut theta_nodes) =
        collect_len_and_thetas(module, idx, carrier_val, eff_carrier);
    if len_nodes.is_empty() || theta_nodes.len() < 2 {
        return None;
    }
    let root_nodes = module
        .regions
        .get(root_region)
        .map_or(&[][..], |r| r.nodes.as_slice());
    theta_nodes.sort_by_key(|t| root_nodes.iter().position(|n| n == t).unwrap_or(usize::MAX));
    theta_nodes.dedup();
    if theta_nodes.len() < 2 {
        return None;
    }
    let first_pos = root_nodes.iter().position(|&n| n == theta_nodes[0])?;

    let mut consumers = Vec::with_capacity(theta_nodes.len());
    for &c_theta in &theta_nodes {
        let cons = match_one_consumer(
            module,
            idx,
            func,
            prod,
            carrier_val,
            bridge_node,
            eff_carrier,
            &len_nodes,
            c_theta,
            report,
        )?;
        if !acc_inits_dominate(module, idx, root_nodes, first_pos, &cons) {
            return None;
        }
        consumers.push(cons);
    }
    if !consumers_are_independent(module, &consumers) {
        return None;
    }
    if !verify_fanout_non_escaping(
        module,
        idx,
        func,
        prod,
        bridge_node,
        &len_nodes,
        &consumers,
        report,
    ) {
        return None;
    }
    Some(consumers)
}

fn collect_len_and_thetas(
    module: &ZirModule,
    idx: &UseDefIndex,
    carrier_val: ValueId,
    eff_carrier: CarrierKind,
) -> (Vec<NodeId>, Vec<NodeId>) {
    let mut len_nodes = Vec::new();
    let mut thetas = Vec::new();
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
            Some(NodeKind::Theta { .. }) => thetas.push(u.node),
            _ => {}
        }
    }
    (len_nodes, thetas)
}

#[expect(
    clippy::too_many_arguments,
    reason = "fanout consumer matcher validates carrier, bridge, len nodes, induction var, and skip reporting"
)]
fn match_one_consumer(
    module: &ZirModule,
    idx: &UseDefIndex,
    func: FuncId,
    prod: &ProducerInfo,
    carrier_val: ValueId,
    bridge_node: Option<NodeId>,
    eff_carrier: CarrierKind,
    len_nodes: &[NodeId],
    c_theta: NodeId,
    report: &mut CarrierFuseReport,
) -> Option<ConsumerInfo> {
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
        .iter()
        .copied()
        .find(|&ln| node_out0(module, ln) == Some(c_bound))?;
    let buf_slot = ins.iter().position(|&v| v == carrier_val)?;
    let (get_op, get_out) = match_consumer_get(
        module,
        idx,
        func,
        prod,
        eff_carrier,
        body_reg.params[buf_slot],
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

fn acc_inits_dominate(
    module: &ZirModule,
    idx: &UseDefIndex,
    root_nodes: &[NodeId],
    first_pos: usize,
    cons: &ConsumerInfo,
) -> bool {
    let ins = node_ins(module, cons.theta);
    for &s in &cons.acc_slots {
        let Some(def) = idx.def_of(ins[s]) else {
            continue;
        };
        if let Some(pos) = root_nodes.iter().position(|&n| n == def)
            && pos >= first_pos
        {
            return false;
        }
    }
    true
}

fn consumers_are_independent(module: &ZirModule, consumers: &[ConsumerInfo]) -> bool {
    let mut all_outs: FxHashSet<ValueId> = FxHashSet::default();
    for c in consumers {
        for &v in module.node_outputs(c.theta).unwrap_or(&[]) {
            all_outs.insert(v);
        }
    }
    for c in consumers {
        if node_ins(module, c.theta)
            .iter()
            .any(|v| all_outs.contains(v))
        {
            return false;
        }
    }
    true
}

#[expect(
    clippy::too_many_arguments,
    reason = "non-escape verification checks producer carrier and optional bridge across all fanout consumers"
)]
fn verify_fanout_non_escaping(
    module: &ZirModule,
    idx: &UseDefIndex,
    func: FuncId,
    prod: &ProducerInfo,
    bridge_node: Option<NodeId>,
    len_nodes: &[NodeId],
    consumers: &[ConsumerInfo],
    report: &mut CarrierFuseReport,
) -> bool {
    let mut allowed: Vec<NodeId> = Vec::with_capacity(len_nodes.len() + consumers.len() + 1);
    allowed.extend_from_slice(len_nodes);
    for c in consumers {
        allowed.push(c.theta);
    }
    if let Some(br) = bridge_node {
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
    if let Some(br) = bridge_node
        && let Some(br_out) = node_out0(module, br)
    {
        let mut br_allowed: Vec<NodeId> = Vec::with_capacity(len_nodes.len() + consumers.len());
        br_allowed.extend_from_slice(len_nodes);
        for c in consumers {
            br_allowed.push(c.theta);
        }
        if let EscapeVerdict::Escapes(reason) = check_non_escaping(module, idx, br_out, &br_allowed)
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
    }
    true
}

struct ConsMeta {
    outs: Vec<ValueId>,
    params: Vec<ValueId>,
    results: Vec<ValueId>,
    snaps: FxHashMap<ValueId, super::hoist_emit::NodeSnap>,
    acc_off: usize,
}

fn collect_fanout_slots(
    module: &ZirModule,
    prod: &ProducerInfo,
    prod_ins: &[ValueId],
    prod_extra: &[usize],
    consumers: &[ConsumerInfo],
) -> (Vec<ValueId>, Vec<EdgeFact>, Vec<ConsMeta>) {
    let mut ins = Vec::new();
    let mut facts = Vec::new();
    for v in [prod_ins[prod.iv_slot], prod.bound] {
        ins.push(v);
        facts.push(module.edge_fact(v).cloned().unwrap_or_default());
    }
    for &s in prod_extra {
        let v = prod_ins[s];
        ins.push(v);
        facts.push(module.edge_fact(v).cloned().unwrap_or_default());
    }
    let mut meta = Vec::with_capacity(consumers.len());
    for c in consumers {
        let c_ins = node_ins(module, c.theta);
        let acc_off = ins.len();
        for &s in &c.acc_slots {
            let v = c_ins[s];
            ins.push(v);
            facts.push(module.edge_fact(v).cloned().unwrap_or_default());
        }
        let reg = module.regions.get(c.body);
        meta.push(ConsMeta {
            outs: module.node_outputs(c.theta).unwrap_or(&[]).to_vec(),
            params: reg.map_or_else(Vec::new, |r| r.params.clone()),
            results: reg.map_or_else(Vec::new, |r| r.results.clone()),
            snaps: snapshot_region_defs(module, c.body),
            acc_off,
        });
    }
    (ins, facts, meta)
}

#[expect(
    clippy::too_many_arguments,
    reason = "fanout result builder wires producer extra slots and each consumer's accumulators"
)]
fn build_fanout_results(
    e: &mut ZirEmit,
    fused_body: RegionId,
    f_params: &[ValueId],
    prod_extra_len: usize,
    elem_fused: ValueId,
    consumers: &[ConsumerInfo],
    cons_meta: &[ConsMeta],
    span: Span,
) -> Vec<ValueId> {
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let one = e.c_const(fused_body, ConstVal::Int(Int::from(1)), fi.clone(), span);
    let iv_next = e.prim(fused_body, PrimOp::Add, &[f_params[0], one], fi, span);
    let cont = e.prim(fused_body, PrimOp::Lt, &[iv_next, f_params[1]], fb, span);
    let mut results = Vec::with_capacity(f_params.len() + 1);
    results.extend([cont, iv_next, f_params[1]]);
    for k in 0..prod_extra_len {
        results.push(f_params[2 + k]);
    }
    for (c, m) in consumers.iter().zip(cons_meta) {
        let elem = if c.get_op == PrimOp::StrCharAt {
            let fs = EdgeFact::typed(ZirType::Str);
            e.prim(
                fused_body,
                PrimOp::StrFromCodepoint,
                &[elem_fused],
                fs,
                span,
            )
        } else {
            elem_fused
        };
        let mut c_map: FxHashMap<ValueId, ValueId> = FxHashMap::default();
        c_map.insert(m.params[c.iv_slot], f_params[0]);
        c_map.insert(c.get_out, elem);
        for (k, &s) in c.acc_slots.iter().enumerate() {
            c_map.insert(m.params[s], f_params[m.acc_off + k]);
        }
        for &s in &c.acc_slots {
            results.push(clone_snap(
                e,
                &m.snaps,
                m.results[s + 1],
                fused_body,
                &mut c_map,
            ));
        }
    }
    results
}

fn emit_fused_fanout_theta(
    module: &mut ZirModule,
    func: FuncId,
    root_region: RegionId,
    prod: &ProducerInfo,
    consumers: &[ConsumerInfo],
    report: &mut CarrierFuseReport,
) -> Result<(), ZirError> {
    let anchor = consumers[0].theta;
    let span = module.node_span(anchor).unwrap_or_else(Span::synthetic);
    let prod_ins = node_ins(module, prod.theta).to_vec();
    let prod_params = module
        .regions
        .get(prod.body)
        .map_or_else(Vec::new, |r| r.params.clone());
    let prod_snaps = snapshot_region_defs(module, prod.body);
    let prod_extra: Vec<usize> = (0..prod_ins.len())
        .filter(|&s| s != prod.iv_slot && s != prod.buf_slot)
        .collect();
    let (fused_ins, fused_facts, cons_meta) =
        collect_fanout_slots(module, prod, &prod_ins, &prod_extra, consumers);

    let param_specs: Vec<ParamSpec> = fused_facts.iter().cloned().map(ParamSpec::new).collect();
    let prev_len = module.regions.get(root_region).map_or(0, |r| r.nodes.len());
    let mut e = ZirEmit::from_module(module);
    let (fused_body, f_params) = e.region(RegionKind::ThetaBody, &param_specs);
    let mut p_map: FxHashMap<ValueId, ValueId> = FxHashMap::default();
    p_map.insert(prod_params[prod.iv_slot], f_params[0]);
    for (k, &s) in prod_extra.iter().enumerate() {
        p_map.insert(prod_params[s], f_params[2 + k]);
    }
    let elem_fused = clone_snap(
        &mut e,
        &prod_snaps,
        prod.elem_in_body,
        fused_body,
        &mut p_map,
    );
    let results = build_fanout_results(
        &mut e,
        fused_body,
        &f_params,
        prod_extra.len(),
        elem_fused,
        consumers,
        &cons_meta,
        span,
    );
    e.set_results(fused_body, &results);
    let fused_outs = e.theta(root_region, fused_body, &fused_ins, &fused_facts, span);
    e.finish_into(module)?;
    splice_tail_before(module, root_region, anchor, prev_len);
    for (c, m) in consumers.iter().zip(&cons_meta) {
        for (k, &s) in c.acc_slots.iter().enumerate() {
            replace_value_in_tree(module, root_region, m.outs[s], fused_outs[m.acc_off + k]);
        }
        record_fused_cert(func, prod, c, report);
    }
    Ok(())
}
