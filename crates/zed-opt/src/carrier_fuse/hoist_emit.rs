//! Phase 2 emission: constructs the zero-allocation fused `Theta` loop for
//! matched producer-consumer carrier pipelines.

#![forbid(unsafe_code)]

use zed_hash::FxHashMap;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirError, ZirModule, ZirType,
};

use super::hoist::{ConsumerInfo, ProducerInfo};
use super::rewrite::{ZirEmit, make_cert, replace_value_in_tree, splice_tail_before};
use super::{CarrierFuseReport, CarrierKind, ElidedCarrierPlan};

pub(super) struct BranchSnap {
    params: Vec<(ValueId, EdgeFact)>,
    snaps: FxHashMap<ValueId, NodeSnap>,
    results: Vec<ValueId>,
}

pub(super) struct NodeSnap {
    kind: NodeKind,
    const_val: Option<ConstVal>,
    inputs: Vec<ValueId>,
    gamma_branches: Vec<BranchSnap>,
    out_fact: EdgeFact,
    span: Span,
}

pub(super) fn snapshot_region_defs(
    module: &ZirModule,
    rid: RegionId,
) -> FxHashMap<ValueId, NodeSnap> {
    let mut map = FxHashMap::default();
    let nodes = module
        .regions
        .get(rid)
        .map_or(&[][..], |r| r.nodes.as_slice());
    for &nid in nodes {
        if let Some(node) = module.nodes.get(nid)
            && let Some(&out_v) = module.node_outputs(nid).and_then(<[ValueId]>::first)
        {
            let const_val = match node.kind {
                NodeKind::Const(cid) => module.const_val(cid).cloned(),
                _ => None,
            };
            let gamma_branches = match node.kind {
                NodeKind::Gamma { branches } => module
                    .gamma_branches(branches)
                    .unwrap_or(&[])
                    .iter()
                    .map(|&br| {
                        let reg = module.regions.get(br);
                        let params = reg
                            .map_or(&[][..], |r| r.params.as_slice())
                            .iter()
                            .map(|&p| (p, module.edge_fact(p).cloned().unwrap_or_default()))
                            .collect();
                        let results = reg.map_or_else(Vec::new, |r| r.results.clone());
                        BranchSnap {
                            params,
                            snaps: snapshot_region_defs(module, br),
                            results,
                        }
                    })
                    .collect(),
                _ => Vec::new(),
            };
            map.insert(
                out_v,
                NodeSnap {
                    kind: node.kind,
                    const_val,
                    inputs: module.node_inputs(nid).unwrap_or(&[]).to_vec(),
                    gamma_branches,
                    out_fact: module.edge_fact(out_v).cloned().unwrap_or_default(),
                    span: module.node_span(nid).unwrap_or_else(Span::synthetic),
                },
            );
        }
    }
    map
}

pub(super) fn emit_fused_stream_theta(
    module: &mut ZirModule,
    func: FuncId,
    root_region: RegionId,
    prod: &ProducerInfo,
    cons: &ConsumerInfo,
    report: &mut CarrierFuseReport,
) -> Result<(), ZirError> {
    let span = module.node_span(cons.theta).unwrap_or_else(Span::synthetic);
    let prod_ins = module.node_inputs(prod.theta).unwrap_or(&[]).to_vec();
    let cons_ins = module.node_inputs(cons.theta).unwrap_or(&[]).to_vec();
    let cons_outs = module.node_outputs(cons.theta).unwrap_or(&[]).to_vec();
    let prod_params = module
        .regions
        .get(prod.body)
        .map_or_else(Vec::new, |r| r.params.clone());
    let cons_params = module
        .regions
        .get(cons.body)
        .map_or_else(Vec::new, |r| r.params.clone());
    let cons_results = module
        .regions
        .get(cons.body)
        .map_or_else(Vec::new, |r| r.results.clone());
    let prod_snaps = snapshot_region_defs(module, prod.body);
    let cons_snaps = snapshot_region_defs(module, cons.body);

    let prod_extra: Vec<usize> = (0..prod_ins.len())
        .filter(|&s| s != prod.iv_slot && s != prod.buf_slot)
        .collect();
    let (fused_ins, fused_facts, cons_acc_off) =
        collect_fused_slots(module, prod, cons, &prod_ins, &cons_ins, &prod_extra);
    let param_specs: Vec<ParamSpec> = fused_facts.iter().cloned().map(ParamSpec::new).collect();

    let prev_len = module.regions.get(root_region).map_or(0, |r| r.nodes.len());
    let mut e = ZirEmit::from_module(module);
    let (fused_body, f_params) = e.region(RegionKind::ThetaBody, &param_specs);
    let mut c_map = seed_consumer_map(
        &mut e,
        fused_body,
        &f_params,
        prod,
        cons,
        &prod_params,
        &cons_params,
        &prod_extra,
        cons_acc_off,
        &prod_snaps,
        span,
    );
    let fused_results = build_fused_results(
        &mut e,
        fused_body,
        &f_params,
        prod_extra.len(),
        &cons.acc_slots,
        &cons_results,
        &cons_snaps,
        &mut c_map,
        span,
    );
    e.set_results(fused_body, &fused_results);
    let fused_outs = e.theta(root_region, fused_body, &fused_ins, &fused_facts, span);
    e.finish_into(module)?;
    splice_tail_before(module, root_region, cons.theta, prev_len);

    for (k, &s) in cons.acc_slots.iter().enumerate() {
        replace_value_in_tree(
            module,
            root_region,
            cons_outs[s],
            fused_outs[cons_acc_off + k],
        );
    }
    record_fused_cert(func, prod, cons, report);
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "seeding fused body value map connects producer and consumer slots"
)]
fn seed_consumer_map(
    e: &mut ZirEmit,
    fused_body: RegionId,
    f_params: &[ValueId],
    prod: &ProducerInfo,
    cons: &ConsumerInfo,
    prod_params: &[ValueId],
    cons_params: &[ValueId],
    prod_extra: &[usize],
    cons_acc_off: usize,
    prod_snaps: &FxHashMap<ValueId, NodeSnap>,
    span: Span,
) -> FxHashMap<ValueId, ValueId> {
    let mut p_map: FxHashMap<ValueId, ValueId> = FxHashMap::default();
    p_map.insert(prod_params[prod.iv_slot], f_params[0]);
    for (k, &s) in prod_extra.iter().enumerate() {
        p_map.insert(prod_params[s], f_params[2 + k]);
    }
    let elem_fused = clone_snap(e, prod_snaps, prod.elem_in_body, fused_body, &mut p_map);
    let elem_for_cons = if cons.get_op == PrimOp::StrCharAt {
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
    c_map.insert(cons_params[cons.iv_slot], f_params[0]);
    c_map.insert(cons.get_out, elem_for_cons);
    for (k, &s) in cons.acc_slots.iter().enumerate() {
        c_map.insert(cons_params[s], f_params[cons_acc_off + k]);
    }
    c_map
}

fn collect_fused_slots(
    module: &ZirModule,
    prod: &ProducerInfo,
    cons: &ConsumerInfo,
    prod_ins: &[ValueId],
    cons_ins: &[ValueId],
    prod_extra: &[usize],
) -> (Vec<ValueId>, Vec<EdgeFact>, usize) {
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
    let acc_off = ins.len();
    for &s in &cons.acc_slots {
        let v = cons_ins[s];
        ins.push(v);
        facts.push(module.edge_fact(v).cloned().unwrap_or_default());
    }
    (ins, facts, acc_off)
}

#[expect(
    clippy::too_many_arguments,
    reason = "fused Theta result builder needs emitter, params, slots, snaps, map, and span"
)]
fn build_fused_results(
    e: &mut ZirEmit,
    fused_body: RegionId,
    f_params: &[ValueId],
    prod_extra_len: usize,
    acc_slots: &[usize],
    cons_results: &[ValueId],
    cons_snaps: &FxHashMap<ValueId, NodeSnap>,
    c_map: &mut FxHashMap<ValueId, ValueId>,
    span: Span,
) -> Vec<ValueId> {
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let one = e.c_const(fused_body, ConstVal::Int(Int::from(1)), fi.clone(), span);
    let iv_next = e.prim(fused_body, PrimOp::Add, &[f_params[0], one], fi, span);
    let cont = e.prim(fused_body, PrimOp::Lt, &[iv_next, f_params[1]], fb, span);
    let mut results = Vec::with_capacity(f_params.len() + 1);
    results.push(cont);
    results.push(iv_next);
    results.push(f_params[1]);
    for k in 0..prod_extra_len {
        results.push(f_params[2 + k]);
    }
    for &s in acc_slots {
        results.push(clone_snap(
            e,
            cons_snaps,
            cons_results[s + 1],
            fused_body,
            c_map,
        ));
    }
    results
}

pub(super) fn record_fused_cert(
    func: FuncId,
    prod: &ProducerInfo,
    cons: &ConsumerInfo,
    report: &mut CarrierFuseReport,
) {
    let plan = ElidedCarrierPlan::FusedStream {
        carrier: prod.carrier,
        producer_theta: prod.theta,
        consumer_theta: cons.theta,
    };
    match prod.carrier {
        CarrierKind::Bytes => report.stats.bytes_streams_fused += 1,
        CarrierKind::Utf8String => report.stats.str_streams_fused += 1,
        CarrierKind::Array | CarrierKind::Seq => report.stats.array_seq_streams_fused += 1,
    }
    report.certs.push(make_cert(func, prod.carrier, plan));
}

pub(super) fn clone_snap(
    e: &mut ZirEmit,
    snaps: &FxHashMap<ValueId, NodeSnap>,
    val: ValueId,
    dst_region: RegionId,
    vmap: &mut FxHashMap<ValueId, ValueId>,
) -> ValueId {
    if let Some(&mapped) = vmap.get(&val) {
        return mapped;
    }
    let Some(snap) = snaps.get(&val) else {
        return val;
    };
    let mut new_ins = Vec::with_capacity(snap.inputs.len());
    for &iv in &snap.inputs {
        new_ins.push(clone_snap(e, snaps, iv, dst_region, vmap));
    }
    let new_out = match snap.kind {
        NodeKind::Const(_) => {
            let cval = snap.const_val.clone().unwrap_or(ConstVal::Unit);
            e.c_const(dst_region, cval, snap.out_fact.clone(), snap.span)
        }
        NodeKind::Prim(op) => e.prim(dst_region, op, &new_ins, snap.out_fact.clone(), snap.span),
        NodeKind::Gamma { .. } if !new_ins.is_empty() && !snap.gamma_branches.is_empty() => {
            let mut new_branches = Vec::with_capacity(snap.gamma_branches.len());
            for br in &snap.gamma_branches {
                let specs: Vec<ParamSpec> = br
                    .params
                    .iter()
                    .map(|(_, fact)| ParamSpec::new(fact.clone()))
                    .collect();
                let (new_br, br_params) = e.region(RegionKind::GammaBranch, &specs);
                let mut bmap = vmap.clone();
                for ((old_p, _), &new_p) in br.params.iter().zip(&br_params) {
                    bmap.insert(*old_p, new_p);
                }
                let new_res: Vec<ValueId> = br
                    .results
                    .iter()
                    .map(|&r| clone_snap(e, &br.snaps, r, new_br, &mut bmap))
                    .collect();
                e.set_results(new_br, &new_res);
                new_branches.push(new_br);
            }
            e.gamma(
                dst_region,
                new_ins[0],
                &new_ins[1..],
                &new_branches,
                std::slice::from_ref(&snap.out_fact),
                snap.span,
            )
        }
        _ => val,
    };
    vmap.insert(val, new_out);
    new_out
}
