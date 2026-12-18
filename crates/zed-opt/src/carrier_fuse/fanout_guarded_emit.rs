//! Phase 2C emission: constructs ONE zero-trip-guarded zero-allocation
//! `Gamma(0 < bound, br_zero, br_run: Theta(...))` for matched guarded
//! horizontal-fanout carrier clusters.

#![forbid(unsafe_code)]

use zed_hash::{FxHashMap, FxHashSet};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, NodeId, NodeKind, ParamSpec, PrimOp, Region, RegionId, RegionKind,
    ValueId, ValueOrigin, ZirError, ZirModule, ZirType,
};

use super::analysis::{node_ins, node_kind, node_out0};
use super::fanout_guarded::{GuardedCons, GuardedProd, LiveAcc};
use super::hoist_emit::{NodeSnap, clone_snap, snapshot_region_defs};
use super::rewrite::{ZirEmit, make_cert, replace_value_in_tree, splice_tail_before};
use super::{CarrierFuseReport, CarrierKind, ElidedCarrierPlan};

struct PureSetupSnap {
    params: Vec<ValueId>,
    order: Vec<ValueId>,
    snaps: FxHashMap<ValueId, NodeSnap>,
}

struct GuardedConsSnap {
    setup: PureSetupSnap,
    body_params: Vec<ValueId>,
    body_results: Vec<ValueId>,
    body_snaps: FxHashMap<ValueId, NodeSnap>,
    acc_off: usize,
}

struct ProdEmitSnap {
    setup: PureSetupSnap,
    t_ins: Vec<ValueId>,
    extra: Vec<usize>,
    extra_facts: Vec<EdgeFact>,
    body_params: Vec<ValueId>,
    body_results: Vec<ValueId>,
    body_snaps: FxHashMap<ValueId, NodeSnap>,
}

fn snapshot_pure_setup(module: &ZirModule, rid: RegionId, skip_val: ValueId) -> PureSetupSnap {
    let reg = module.regions.get(rid);
    let params = reg.map_or_else(Vec::new, |r| r.params.clone());
    let snaps = snapshot_region_defs(module, rid);
    let mut order = Vec::new();
    for &nid in reg.map_or(&[][..], |r| r.nodes.as_slice()) {
        let ok_kind = matches!(
            node_kind(module, nid),
            Some(NodeKind::Const(_) | NodeKind::Prim(_))
        );
        if ok_kind
            && !node_ins(module, nid).contains(&skip_val)
            && let Some(out) = node_out0(module, nid)
        {
            order.push(out);
        }
    }
    PureSetupSnap {
        params,
        order,
        snaps,
    }
}

fn snapshot_prod_emit(module: &ZirModule, prod: &GuardedProd) -> ProdEmitSnap {
    let setup = snapshot_pure_setup(module, prod.br_run, prod.buf_out);
    let breg = module.regions.get(prod.body);
    let t_ins = node_ins(module, prod.theta).to_vec();
    let extra: Vec<usize> = (0..t_ins.len())
        .filter(|&s| s != prod.iv_slot && s != prod.buf_slot)
        .collect();
    let extra_facts = extra
        .iter()
        .map(|&s| module.edge_fact(t_ins[s]).cloned().unwrap_or_default())
        .collect();
    ProdEmitSnap {
        setup,
        t_ins,
        extra,
        extra_facts,
        body_params: breg.map_or_else(Vec::new, |r| r.params.clone()),
        body_results: breg.map_or_else(Vec::new, |r| r.results.clone()),
        body_snaps: snapshot_region_defs(module, prod.body),
    }
}

fn collect_cons_snaps(
    module: &ZirModule,
    prod: &GuardedProd,
    prod_extra_len: usize,
    consumers: &[GuardedCons],
) -> (Vec<GuardedConsSnap>, Vec<EdgeFact>) {
    let mut cons_snaps = Vec::with_capacity(consumers.len());
    let mut acc_facts = Vec::new();
    let mut total_accs = 0usize;
    for c in consumers {
        let setup = snapshot_pure_setup(module, c.br_run, prod.buf_out);
        let breg = module.regions.get(c.body);
        let acc_off = 2 + prod_extra_len + total_accs;
        for a in &c.accs {
            acc_facts.push(module.edge_fact(a.gamma_out).cloned().unwrap_or_default());
        }
        total_accs += c.accs.len();
        cons_snaps.push(GuardedConsSnap {
            setup,
            body_params: breg.map_or_else(Vec::new, |r| r.params.clone()),
            body_results: breg.map_or_else(Vec::new, |r| r.results.clone()),
            body_snaps: snapshot_region_defs(module, c.body),
            acc_off,
        });
    }
    (cons_snaps, acc_facts)
}

/// Emits the single zero-allocation guarded `Gamma` + `Theta` and rewires
/// every consumer output and `ArrayLen`/`BytesLen` read.
pub(super) fn emit_fused_guarded(
    module: &mut ZirModule,
    func: FuncId,
    root_region: RegionId,
    prod: &GuardedProd,
    len_nodes: &[NodeId],
    consumers: &[GuardedCons],
    report: &mut CarrierFuseReport,
) -> Result<(), ZirError> {
    let span = module
        .node_span(prod.outer_gamma)
        .unwrap_or_else(Span::synthetic);
    let ps = snapshot_prod_emit(module, prod);
    let (cons_snaps, acc_facts) = collect_cons_snaps(module, prod, ps.extra.len(), consumers);

    let prev_len = module.regions.get(root_region).map_or(0, |r| r.nodes.len());
    let mut e = ZirEmit::from_module(module);
    let eff_len = emit_eff_len_gamma(&mut e, root_region, prod, span);
    let resolved_inits = emit_hoisted_inits(&mut e, root_region, consumers, span);
    let (fused_zero, _) = e.region(RegionKind::GammaBranch, &[]);
    e.set_results(fused_zero, &resolved_inits);
    let fused_run = emit_fused_run_branch(
        &mut e,
        prod,
        &ps,
        &resolved_inits,
        consumers,
        &cons_snaps,
        &acc_facts,
        span,
    );
    let g_outs = e.gamma_multi(
        root_region,
        prod.pred,
        &[],
        &[fused_zero, fused_run],
        &acc_facts,
        span,
    );
    e.finish_into(module)?;
    splice_tail_before(module, root_region, prod.outer_gamma, prev_len);

    for &ln in len_nodes {
        if let Some(lv) = node_out0(module, ln) {
            replace_value_in_tree(module, root_region, lv, eff_len);
        }
    }
    let mut out_idx = 0usize;
    for c in consumers {
        for a in &c.accs {
            replace_value_in_tree(module, root_region, a.gamma_out, g_outs[out_idx]);
            out_idx += 1;
        }
        record_guarded_cert(func, prod, c, report);
    }
    Ok(())
}

fn emit_eff_len_gamma(
    e: &mut ZirEmit,
    root_region: RegionId,
    prod: &GuardedProd,
    span: Span,
) -> ValueId {
    let fi = EdgeFact::typed(ZirType::Int);
    let (lz, _) = e.region(RegionKind::GammaBranch, &[]);
    let z0 = e.c_const(lz, ConstVal::Int(Int::from(0)), fi.clone(), span);
    e.set_results(lz, &[z0]);
    let (lr, _) = e.region(RegionKind::GammaBranch, &[]);
    e.set_results(lr, &[prod.bound]);
    e.gamma(root_region, prod.pred, &[], &[lz, lr], &[fi], span)
}

fn emit_hoisted_inits(
    e: &mut ZirEmit,
    root_region: RegionId,
    consumers: &[GuardedCons],
    span: Span,
) -> Vec<ValueId> {
    let mut out = Vec::new();
    for c in consumers {
        for a in &c.accs {
            let v = match &a.const_init {
                Some((cv, f)) => e.c_const(root_region, cv.clone(), f.clone(), span),
                None => a.init_val,
            };
            out.push(v);
        }
    }
    out
}

#[expect(
    clippy::too_many_arguments,
    reason = "run branch emitter clones setup, builds fused Theta body, and gathers accs"
)]
fn emit_fused_run_branch(
    e: &mut ZirEmit,
    prod: &GuardedProd,
    ps: &ProdEmitSnap,
    resolved_inits: &[ValueId],
    consumers: &[GuardedCons],
    cons_snaps: &[GuardedConsSnap],
    acc_facts: &[EdgeFact],
    span: Span,
) -> RegionId {
    let fi = EdgeFact::typed(ZirType::Int);
    let (fused_run, _) = e.region(RegionKind::GammaBranch, &[]);
    let mut prod_br_map: FxHashMap<ValueId, ValueId> = FxHashMap::default();
    for (&p, &f) in ps.setup.params.iter().zip(&prod.g_fwd) {
        prod_br_map.insert(p, f);
    }
    for &v in &ps.setup.order {
        let _ = clone_snap(e, &ps.setup.snaps, v, fused_run, &mut prod_br_map);
    }
    let zero_iv = e.c_const(fused_run, ConstVal::Int(Int::from(0)), fi.clone(), span);
    let mut theta_ins = vec![zero_iv, prod.bound];
    let mut theta_facts = vec![fi.clone(), fi];
    for (&s, fact) in ps.extra.iter().zip(&ps.extra_facts) {
        let v = clone_snap(e, &ps.setup.snaps, ps.t_ins[s], fused_run, &mut prod_br_map);
        theta_ins.push(v);
        theta_facts.push(fact.clone());
    }
    theta_ins.extend_from_slice(resolved_inits);
    theta_facts.extend_from_slice(acc_facts);

    let param_specs: Vec<ParamSpec> = theta_facts.iter().cloned().map(ParamSpec::new).collect();
    let (fused_body, f_params) = e.region(RegionKind::ThetaBody, &param_specs);
    let t_results = populate_fused_body(
        e,
        fused_run,
        fused_body,
        &f_params,
        prod,
        ps,
        prod_br_map,
        consumers,
        cons_snaps,
        span,
    );
    e.set_results(fused_body, &t_results);
    let t_outs = e.theta(fused_run, fused_body, &theta_ins, &theta_facts, span);
    e.set_results(fused_run, &t_outs[2 + ps.extra.len()..]);
    fused_run
}

#[expect(
    clippy::too_many_arguments,
    reason = "fused body builder clones producer element and all consumer accumulator updates"
)]
fn populate_fused_body(
    e: &mut ZirEmit,
    fused_run: RegionId,
    fused_body: RegionId,
    f_params: &[ValueId],
    prod: &GuardedProd,
    ps: &ProdEmitSnap,
    mut p_map: FxHashMap<ValueId, ValueId>,
    consumers: &[GuardedCons],
    cons_snaps: &[GuardedConsSnap],
    span: Span,
) -> Vec<ValueId> {
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    p_map.insert(ps.body_params[prod.iv_slot], f_params[0]);
    for (k, &s) in ps.extra.iter().enumerate() {
        p_map.insert(ps.body_params[s], f_params[2 + k]);
    }
    let elem_fused = clone_snap(e, &ps.body_snaps, prod.elem_in_body, fused_body, &mut p_map);
    let one = e.c_const(fused_body, ConstVal::Int(Int::from(1)), fi.clone(), span);
    let iv_next = e.prim(fused_body, PrimOp::Add, &[f_params[0], one], fi, span);
    let cont = e.prim(fused_body, PrimOp::Lt, &[iv_next, f_params[1]], fb, span);
    let mut t_results = Vec::with_capacity(f_params.len() + 1);
    t_results.extend([cont, iv_next, f_params[1]]);
    for &s in &ps.extra {
        t_results.push(clone_snap(
            e,
            &ps.body_snaps,
            ps.body_results[s + 1],
            fused_body,
            &mut p_map,
        ));
    }
    for (c, cs) in consumers.iter().zip(cons_snaps) {
        let mut c_map: FxHashMap<ValueId, ValueId> = FxHashMap::default();
        for (&p, &f) in cs.setup.params.iter().zip(&c.g_fwd) {
            c_map.insert(p, f);
        }
        for &v in &cs.setup.order {
            let _ = clone_snap(e, &cs.setup.snaps, v, fused_run, &mut c_map);
        }
        let elem = if c.get_op == PrimOp::StrCharAt {
            e.prim(
                fused_body,
                PrimOp::StrFromCodepoint,
                &[elem_fused],
                EdgeFact::typed(ZirType::Str),
                span,
            )
        } else {
            elem_fused
        };
        c_map.insert(cs.body_params[c.iv_slot], f_params[0]);
        if let Some(bs) = c.bound_slot {
            c_map.insert(cs.body_params[bs], f_params[1]);
        }
        c_map.insert(c.get_out, elem);
        for (k, a) in c.accs.iter().enumerate() {
            c_map.insert(cs.body_params[a.theta_slot], f_params[cs.acc_off + k]);
        }
        for a in &c.accs {
            t_results.push(clone_snap(
                e,
                &cs.body_snaps,
                cs.body_results[a.theta_slot + 1],
                fused_body,
                &mut c_map,
            ));
        }
    }
    t_results
}

pub(super) fn accs_closed_over_params(
    module: &ZirModule,
    breg: &Region,
    iv_slot: usize,
    bound_slot: Option<usize>,
    accs: &[LiveAcc],
) -> bool {
    let mut allowed: FxHashSet<ValueId> = FxHashSet::default();
    allowed.insert(breg.params[iv_slot]);
    if let Some(bs) = bound_slot {
        allowed.insert(breg.params[bs]);
    }
    for a in accs {
        allowed.insert(breg.params[a.theta_slot]);
    }
    let forbidden: FxHashSet<ValueId> = breg
        .params
        .iter()
        .copied()
        .filter(|p| !allowed.contains(p))
        .collect();
    if forbidden.is_empty() {
        return true;
    }
    let mut stack: Vec<ValueId> = accs
        .iter()
        .filter_map(|a| breg.results.get(a.theta_slot + 1).copied())
        .collect();
    let mut seen: FxHashSet<ValueId> = FxHashSet::default();
    while let Some(v) = stack.pop() {
        if !seen.insert(v) {
            continue;
        }
        if forbidden.contains(&v) {
            return false;
        }
        if let Some(vdef) = module.values.get(v)
            && let ValueOrigin::NodeOutput { node, .. } = vdef.origin
        {
            stack.extend_from_slice(node_ins(module, node));
            if let Some(NodeKind::Gamma { branches }) = node_kind(module, node) {
                for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                    if let Some(r) = module.regions.get(br) {
                        stack.extend_from_slice(&r.results);
                    }
                }
            }
        }
    }
    true
}

pub(super) fn guarded_consumers_independent(module: &ZirModule, consumers: &[GuardedCons]) -> bool {
    let mut all_outs: FxHashSet<ValueId> = FxHashSet::default();
    for c in consumers {
        for &v in module.node_outputs(c.outer_gamma).unwrap_or(&[]) {
            all_outs.insert(v);
        }
    }
    for c in consumers {
        if node_ins(module, c.outer_gamma)
            .iter()
            .any(|v| all_outs.contains(v))
            || c.accs.iter().any(|a| all_outs.contains(&a.init_val))
        {
            return false;
        }
    }
    true
}

fn record_guarded_cert(
    func: FuncId,
    prod: &GuardedProd,
    cons: &GuardedCons,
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
