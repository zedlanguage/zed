//! RVSDG ZIR rewriter for counted `Theta` `2x`/`4x` loop unrolling with exact
//! scalar remainder epilogue (`!has_bulk || i_mid < bound`).

#![forbid(unsafe_code)]

use zed_hash::FxHashMap;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, NodeId, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind,
    ValueId, ZirError, ZirModule, ZirType, compact_module_funcs,
};

use super::LoopUnrollReport;
use super::analyze::UnrollCandidate;

struct BranchSnap {
    params: Vec<(ValueId, EdgeFact)>,
    snaps: FxHashMap<ValueId, NodeSnap>,
    results: Vec<ValueId>,
}

struct NodeSnap {
    kind: NodeKind,
    const_val: Option<ConstVal>,
    inputs: Vec<ValueId>,
    gamma_branches: Vec<BranchSnap>,
    out_fact: EdgeFact,
    span: Span,
}

fn snapshot_region(module: &ZirModule, rid: RegionId) -> FxHashMap<ValueId, NodeSnap> {
    let mut map = FxHashMap::default();
    let nodes = module
        .regions
        .get(rid)
        .map_or(&[][..], |r| r.nodes.as_slice());
    for &nid in nodes {
        let Some(node) = module.nodes.get(nid) else {
            continue;
        };
        let Some(&out_v) = module.node_outputs(nid).and_then(<[ValueId]>::first) else {
            continue;
        };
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
                    BranchSnap {
                        params,
                        snaps: snapshot_region(module, br),
                        results: reg.map_or_else(Vec::new, |r| r.results.clone()),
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
    map
}

fn clone_val(
    b: &mut ModuleBuilder,
    snaps: &FxHashMap<ValueId, NodeSnap>,
    val: ValueId,
    dst: RegionId,
    vmap: &mut FxHashMap<ValueId, ValueId>,
    body_params: &[ValueId],
) -> Result<ValueId, ZirError> {
    if let Some(&mapped) = vmap.get(&val) {
        return Ok(mapped);
    }
    let Some(snap) = snaps.get(&val) else {
        return Ok(val);
    };
    let new_out = match snap.kind {
        NodeKind::LoadParam { index } => {
            if let Some(&p) = body_params.get(index as usize) {
                *vmap.get(&p).unwrap_or(&p)
            } else {
                val
            }
        }
        NodeKind::Const(_) => {
            let cv = snap.const_val.clone().unwrap_or(ConstVal::Unit);
            b.emit_const(dst, cv, snap.out_fact.clone(), snap.span)?.1
        }
        NodeKind::Prim(op) => {
            let mut ins = Vec::with_capacity(snap.inputs.len());
            for &iv in &snap.inputs {
                ins.push(clone_val(b, snaps, iv, dst, vmap, body_params)?);
            }
            b.emit_prim(dst, op, &ins, snap.out_fact.clone(), snap.span)?
                .1
        }
        NodeKind::Gamma { .. } if !snap.inputs.is_empty() && !snap.gamma_branches.is_empty() => {
            let mut ins = Vec::with_capacity(snap.inputs.len());
            for &iv in &snap.inputs {
                ins.push(clone_val(b, snaps, iv, dst, vmap, body_params)?);
            }
            let mut new_brs = Vec::with_capacity(snap.gamma_branches.len());
            for br in &snap.gamma_branches {
                let specs: Vec<ParamSpec> = br
                    .params
                    .iter()
                    .map(|(_, f)| ParamSpec::new(f.clone()))
                    .collect();
                let (nbr, nparams) = b.create_region(RegionKind::GammaBranch, &specs)?;
                let mut bmap = vmap.clone();
                for ((old_p, _), &new_p) in br.params.iter().zip(&nparams) {
                    bmap.insert(*old_p, new_p);
                }
                let mut nres = Vec::with_capacity(br.results.len());
                for &r in &br.results {
                    nres.push(clone_val(b, &br.snaps, r, nbr, &mut bmap, body_params)?);
                }
                b.set_region_results(nbr, &nres)?;
                new_brs.push(nbr);
            }
            let (_, outs) = b.emit_gamma(
                dst,
                ins[0],
                &ins[1..],
                &new_brs,
                std::slice::from_ref(&snap.out_fact),
                snap.span,
            )?;
            outs.first().copied().unwrap_or(val)
        }
        _ => val,
    };
    vmap.insert(val, new_out);
    Ok(new_out)
}

/// Applies all verified `UnrollCandidate`s to `module`, replacing each `Theta`
/// with a `U`-unrolled bulk `Theta` + exact scalar remainder epilogue.
pub(super) fn apply_unroll_candidates(
    module: &mut ZirModule,
    candidates: &[UnrollCandidate],
    report: &mut LoopUnrollReport,
) -> Result<(), ZirError> {
    for cand in candidates {
        unroll_one(module, cand)?;
        if cand.factor == 4 {
            report.loops_unrolled_4x += 1;
        } else {
            report.loops_unrolled_2x += 1;
        }
    }
    compact_module_funcs(module)
}

fn unroll_one(module: &mut ZirModule, cand: &UnrollCandidate) -> Result<(), ZirError> {
    let span = module.node_span(cand.theta).unwrap_or_else(Span::synthetic);
    let theta_ins = module.node_inputs(cand.theta).unwrap_or(&[]).to_vec();
    let theta_outs = module.node_outputs(cand.theta).unwrap_or(&[]).to_vec();
    let out_facts: Vec<EdgeFact> = theta_outs
        .iter()
        .map(|&v| module.edge_fact(v).cloned().unwrap_or_default())
        .collect();
    let specs: Vec<ParamSpec> = out_facts.iter().cloned().map(ParamSpec::new).collect();
    let body_params = module
        .regions
        .get(cand.body)
        .map_or_else(Vec::new, |r| r.params.clone());
    let body_results = module
        .regions
        .get(cand.body)
        .map_or_else(Vec::new, |r| r.results.clone());
    let snaps = snapshot_region(module, cand.body);
    let prev_len = module.regions.get(cand.region).map_or(0, |r| r.nodes.len());

    let mut b = ModuleBuilder::from_existing(std::mem::take(module));
    let final_vals = emit_bulk_and_remainder(
        &mut b,
        cand,
        &theta_ins,
        &specs,
        &out_facts,
        &body_params,
        &body_results,
        &snaps,
        span,
    )?;
    *module = b.finish();
    splice_and_replace(module, cand, prev_len, &theta_outs, &final_vals);
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "emits bulk Gamma(i+U<=bound) and exact scalar epilogue Gamma(!has_bulk || mid_iv<bound)"
)]
fn emit_bulk_and_remainder(
    b: &mut ModuleBuilder,
    cand: &UnrollCandidate,
    theta_ins: &[ValueId],
    specs: &[ParamSpec],
    out_facts: &[EdgeFact],
    body_params: &[ValueId],
    body_results: &[ValueId],
    snaps: &FxHashMap<ValueId, NodeSnap>,
    span: Span,
) -> Result<Vec<ValueId>, ZirError> {
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let u_val = b
        .emit_const(
            cand.region,
            ConstVal::Int(Int::from(i64::from(cand.factor))),
            fi.clone(),
            span,
        )?
        .1;
    let iv_plus_u = b
        .emit_prim(
            cand.region,
            PrimOp::Add,
            &[theta_ins[cand.iv_slot], u_val],
            fi,
            span,
        )?
        .1;
    let has_bulk = b
        .emit_prim(
            cand.region,
            PrimOp::Le,
            &[iv_plus_u, cand.bound],
            fb.clone(),
            span,
        )?
        .1;

    let (bulk_false, bf_params) = b.create_region(RegionKind::GammaBranch, specs)?;
    b.set_region_results(bulk_false, &bf_params)?;
    let (bulk_true, bt_params) = b.create_region(RegionKind::GammaBranch, specs)?;
    let bulk_outs = emit_bulk_theta(
        b,
        bulk_true,
        &bt_params,
        specs,
        out_facts,
        body_params,
        body_results,
        snaps,
        cand,
        span,
    )?;
    b.set_region_results(bulk_true, &bulk_outs)?;
    let (_, mid_vals) = b.emit_gamma(
        cand.region,
        has_bulk,
        theta_ins,
        &[bulk_false, bulk_true],
        out_facts,
        span,
    )?;

    let not_bulk = b
        .emit_prim(cand.region, PrimOp::Not, &[has_bulk], fb.clone(), span)?
        .1;
    let mid_lt = b
        .emit_prim(
            cand.region,
            PrimOp::Lt,
            &[mid_vals[cand.iv_slot], cand.bound],
            fb.clone(),
            span,
        )?
        .1;
    let need_rem = b
        .emit_prim(cand.region, PrimOp::Or, &[not_bulk, mid_lt], fb, span)?
        .1;
    let (rem_false, rf_params) = b.create_region(RegionKind::GammaBranch, specs)?;
    b.set_region_results(rem_false, &rf_params)?;
    let (rem_true, rt_params) = b.create_region(RegionKind::GammaBranch, specs)?;
    let rem_outs = emit_scalar_theta(
        b,
        rem_true,
        &rt_params,
        specs,
        out_facts,
        body_params,
        body_results,
        snaps,
        span,
    )?;
    b.set_region_results(rem_true, &rem_outs)?;
    let (_, final_vals) = b.emit_gamma(
        cand.region,
        need_rem,
        &mid_vals,
        &[rem_false, rem_true],
        out_facts,
        span,
    )?;
    Ok(final_vals)
}

#[expect(
    clippy::too_many_arguments,
    reason = "bulk unrolled Theta emission needs builder, branch params, specs, snaps, candidate, and span"
)]
fn emit_bulk_theta(
    b: &mut ModuleBuilder,
    dst: RegionId,
    br_params: &[ValueId],
    specs: &[ParamSpec],
    out_facts: &[EdgeFact],
    body_params: &[ValueId],
    body_results: &[ValueId],
    snaps: &FxHashMap<ValueId, NodeSnap>,
    cand: &UnrollCandidate,
    span: Span,
) -> Result<Vec<ValueId>, ZirError> {
    let (tb, tparams) = b.create_region(RegionKind::ThetaBody, specs)?;
    let mut cur_state = tparams;
    for _step in 0..cand.factor {
        let mut vmap: FxHashMap<ValueId, ValueId> = FxHashMap::default();
        for (&old_p, &cur_v) in body_params.iter().zip(&cur_state) {
            vmap.insert(old_p, cur_v);
        }
        let mut next_state = Vec::with_capacity(body_params.len());
        for &res_v in body_results.iter().skip(1) {
            next_state.push(clone_val(b, snaps, res_v, tb, &mut vmap, body_params)?);
        }
        cur_state = next_state;
    }
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let u_c = b
        .emit_const(
            tb,
            ConstVal::Int(Int::from(i64::from(cand.factor))),
            fi.clone(),
            span,
        )?
        .1;
    let iv_next_u = b
        .emit_prim(tb, PrimOp::Add, &[cur_state[cand.iv_slot], u_c], fi, span)?
        .1;
    let cont = b
        .emit_prim(tb, PrimOp::Le, &[iv_next_u, cand.bound], fb, span)?
        .1;
    let mut results = Vec::with_capacity(cur_state.len() + 1);
    results.push(cont);
    results.extend_from_slice(&cur_state);
    b.set_region_results(tb, &results)?;
    let (_, outs) = b.emit_theta(dst, tb, br_params, out_facts, span)?;
    Ok(outs)
}

#[expect(
    clippy::too_many_arguments,
    reason = "scalar remainder Theta emission clones the original 1x loop body"
)]
fn emit_scalar_theta(
    b: &mut ModuleBuilder,
    dst: RegionId,
    br_params: &[ValueId],
    specs: &[ParamSpec],
    out_facts: &[EdgeFact],
    body_params: &[ValueId],
    body_results: &[ValueId],
    snaps: &FxHashMap<ValueId, NodeSnap>,
    span: Span,
) -> Result<Vec<ValueId>, ZirError> {
    let (tb, tparams) = b.create_region(RegionKind::ThetaBody, specs)?;
    let mut vmap: FxHashMap<ValueId, ValueId> = FxHashMap::default();
    for (&old_p, &new_p) in body_params.iter().zip(&tparams) {
        vmap.insert(old_p, new_p);
    }
    let mut results = Vec::with_capacity(body_results.len());
    for &res_v in body_results {
        results.push(clone_val(b, snaps, res_v, tb, &mut vmap, body_params)?);
    }
    b.set_region_results(tb, &results)?;
    let (_, outs) = b.emit_theta(dst, tb, br_params, out_facts, span)?;
    Ok(outs)
}

fn splice_and_replace(
    module: &mut ZirModule,
    cand: &UnrollCandidate,
    prev_len: usize,
    old_outs: &[ValueId],
    new_outs: &[ValueId],
) {
    if let Some(reg) = module.regions.get_mut(cand.region)
        && prev_len < reg.nodes.len()
        && let Some(pos) = reg.nodes[..prev_len].iter().position(|&n| n == cand.theta)
    {
        let tail: Vec<NodeId> = reg.nodes.drain(prev_len..).collect();
        reg.nodes.splice(pos..pos, tail);
        reg.nodes.retain(|&n| n != cand.theta);
    }
    let mut repl: FxHashMap<ValueId, ValueId> = FxHashMap::default();
    for (&old_v, &new_v) in old_outs.iter().zip(new_outs) {
        repl.insert(old_v, new_v);
    }
    let mut stack = vec![cand.func_root];
    while let Some(rid) = stack.pop() {
        if let Some(reg) = module.regions.get_mut(rid) {
            for r in &mut reg.results {
                if let Some(&nv) = repl.get(r) {
                    *r = nv;
                }
            }
        }
        let nodes = module
            .regions
            .get(rid)
            .map_or_else(Vec::new, |r| r.nodes.clone());
        for nid in nodes {
            if let Some(node) = module.nodes.get(nid)
                && let Some(range) = node.inputs.checked_range(module.value_pool.len())
            {
                for v in &mut module.value_pool[range] {
                    if let Some(&nv) = repl.get(v) {
                        *v = nv;
                    }
                }
                match node.kind {
                    NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
                    NodeKind::Gamma { branches } => {
                        stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                    }
                    NodeKind::ElseHandle {
                        body,
                        arms,
                        default_arm,
                    } => {
                        stack.push(body);
                        for arm in module.else_arms(arms).unwrap_or(&[]) {
                            stack.push(arm.handler);
                        }
                        if let Some(d) = default_arm {
                            stack.push(d);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
}
