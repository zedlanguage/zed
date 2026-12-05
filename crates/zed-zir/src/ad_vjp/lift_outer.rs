//! Strictly iterative `O(V + E)` pre-pass lifting direct lexical outer-region
//! value references in `Gamma`, `ElseHandle`, `Theta`, and `Lambda` child
//! regions into explicit forwarded inputs, invariant loop-carried state, or
//! closure captures before reverse-mode AD translation.

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_span::Span;

use crate::ad_jvp::emit::JvpBuilder;
use crate::builder::ParamSpec;
use crate::facts::EdgeFact;
use crate::ir::{
    ConstVal, ElseArm, FuncId, NodeId, NodeKind, RegionId, RegionKind, ValueId, ZirModule,
};
use crate::validate::validate_module;

use super::VjpError;

/// Lifted copy of a [`ZirModule`] with zero direct lexical outer references.
pub(crate) struct LiftedModule {
    pub(crate) module: ZirModule,
    pub(crate) orig_to_lifted: DenseMap<ValueId, ValueId>,
}

struct LiftJob {
    orig_rid: RegionId,
    dst_rid: RegionId,
    dst_params: Vec<ValueId>,
    extra_bindings: Vec<(ValueId, ValueId)>,
    theta_extra_params: Vec<ValueId>,
}

/// Returns `Ok(None)` when reachable functions in `lift_funcs` already have zero
/// free lexical outer-region references, or `Ok(Some(lifted))` with every outer
/// reference in `lift_funcs` explicitly lifted across `Gamma`/`ElseHandle`/
/// `Theta`/`Lambda` boundaries (non-target functions are preserved 1-to-1 as
/// empty stubs so unreachable `PortCall`/`State` bodies are never walked).
pub(crate) fn lift_lexical_outer_refs(
    src: &ZirModule,
    lift_funcs: &FastHashSet<FuncId>,
) -> Result<Option<LiftedModule>, VjpError> {
    let free_in_region = compute_free_outer_values(src, lift_funcs);
    let any_free = free_in_region.iter().any(|(_, vs)| !vs.is_empty());
    if !any_free {
        return Ok(None);
    }
    let mut b = JvpBuilder::new();
    let mut orig_to_lifted: DenseMap<ValueId, ValueId> = DenseMap::with_capacity(src.values.len());
    let mut worklist: Vec<LiftJob> = Vec::with_capacity(src.regions.len());
    for (fid, fdef) in src.funcs.iter_enumerated() {
        if lift_funcs.contains(&fid) {
            let specs = region_specs_with_extra(src, fdef.body, &[]);
            let (_, dst_body, dst_params) =
                b.begin_function(fdef.name, &specs, fdef.exported, fdef.span);
            worklist.push(LiftJob {
                orig_rid: fdef.body,
                dst_rid: dst_body,
                dst_params,
                extra_bindings: Vec::new(),
                theta_extra_params: Vec::new(),
            });
        } else {
            let (_, dst_body, _) = b.begin_function(fdef.name, &[], false, fdef.span);
            b.set_region_results(dst_body, &[]);
        }
    }
    if let Some(entry) = src.entry {
        b.set_entry(entry);
    }
    while let Some(job) = worklist.pop() {
        lift_region(
            src,
            &mut b,
            &free_in_region,
            job,
            &mut orig_to_lifted,
            &mut worklist,
        );
    }
    let module = b.finish()?;
    validate_module(&module)?;
    Ok(Some(LiftedModule {
        module,
        orig_to_lifted,
    }))
}

fn compute_free_outer_values(
    src: &ZirModule,
    lift_funcs: &FastHashSet<FuncId>,
) -> DenseMap<RegionId, Vec<ValueId>> {
    let postorder = collect_regions_postorder(src, lift_funcs);
    let mut owner: DenseMap<ValueId, RegionId> = DenseMap::with_capacity(src.values.len());
    for &rid in &postorder {
        let reg = &src.regions.as_slice()[rid.0 as usize];
        for &pv in &reg.params {
            owner.insert(pv, rid);
        }
        for &nid in &reg.nodes {
            for &ov in src.node_outputs(nid).unwrap_or(&[]) {
                owner.insert(ov, rid);
            }
        }
    }
    let mut free_map: DenseMap<RegionId, Vec<ValueId>> = DenseMap::with_capacity(src.regions.len());
    for rid in postorder {
        let reg = &src.regions.as_slice()[rid.0 as usize];
        let mut set: FastHashSet<ValueId> = FastHashSet::default();
        for &nid in &reg.nodes {
            for &iv in src.node_inputs(nid).unwrap_or(&[]) {
                if owner.get(iv).copied() != Some(rid) {
                    set.insert(iv);
                }
            }
            let kind = src.nodes.get(nid).map_or(NodeKind::Return, |n| n.kind);
            for child in direct_child_regions(src, kind) {
                if let Some(child_free) = free_map.get(child) {
                    for &fv in child_free {
                        if owner.get(fv).copied() != Some(rid) {
                            set.insert(fv);
                        }
                    }
                }
            }
        }
        for &rv in &reg.results {
            if owner.get(rv).copied() != Some(rid) {
                set.insert(rv);
            }
        }
        let mut sorted: Vec<ValueId> = set.into_iter().collect();
        sorted.sort();
        free_map.insert(rid, sorted);
    }
    free_map
}

fn collect_regions_postorder(src: &ZirModule, lift_funcs: &FastHashSet<FuncId>) -> Vec<RegionId> {
    let mut order = Vec::with_capacity(src.regions.len());
    let mut stack: Vec<(RegionId, bool)> = src
        .funcs
        .iter_enumerated()
        .filter(|(fid, _)| lift_funcs.contains(fid))
        .map(|(_, f)| (f.body, false))
        .collect();
    while let Some((rid, done)) = stack.pop() {
        if done {
            order.push(rid);
            continue;
        }
        stack.push((rid, true));
        let reg = &src.regions.as_slice()[rid.0 as usize];
        for &nid in &reg.nodes {
            let kind = src.nodes.as_slice()[nid.0 as usize].kind;
            for child in direct_child_regions(src, kind) {
                stack.push((child, false));
            }
        }
    }
    order
}

pub(crate) fn direct_child_regions(src: &ZirModule, kind: NodeKind) -> Vec<RegionId> {
    match kind {
        NodeKind::Gamma { branches } => src.gamma_branches(branches).unwrap_or(&[]).to_vec(),
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => vec![body],
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let mut out = vec![body];
            for arm in src.else_arms(arms).unwrap_or(&[]) {
                out.push(arm.handler);
            }
            if let Some(def) = default_arm {
                out.push(def);
            }
            out
        }
        _ => Vec::new(),
    }
}

fn lift_region(
    src: &ZirModule,
    b: &mut JvpBuilder,
    free_map: &DenseMap<RegionId, Vec<ValueId>>,
    job: LiftJob,
    orig_to_lifted: &mut DenseMap<ValueId, ValueId>,
    worklist: &mut Vec<LiftJob>,
) {
    let reg = &src.regions.as_slice()[job.orig_rid.0 as usize];
    let mut val_map: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    for (&op, &dp) in reg.params.iter().zip(job.dst_params.iter()) {
        val_map.insert(op, dp);
        orig_to_lifted.insert(op, dp);
    }
    for (orig_outer, dst_extra) in job.extra_bindings {
        val_map.insert(orig_outer, dst_extra);
    }
    let mut had_ret = false;
    let mut ret_span = Span::synthetic();
    for &nid in &reg.nodes {
        let kind = src.nodes.get(nid).map_or(NodeKind::Return, |n| n.kind);
        let span = src.node_span(nid).unwrap_or(Span::synthetic());
        if matches!(kind, NodeKind::Return) {
            had_ret = true;
            ret_span = span;
            continue;
        }
        lift_node(
            src,
            b,
            free_map,
            job.dst_rid,
            nid,
            kind,
            &mut val_map,
            orig_to_lifted,
            worklist,
            span,
        );
    }
    let mut dst_res: Vec<ValueId> = reg
        .results
        .iter()
        .map(|&v| val_map.get(&v).copied().unwrap_or(ValueId(0)))
        .collect();
    dst_res.extend_from_slice(&job.theta_extra_params);
    b.set_region_results(job.dst_rid, &dst_res);
    if had_ret {
        b.emit_return(job.dst_rid, &dst_res, ret_span);
    }
}

#[expect(clippy::too_many_arguments, reason = "emits one lifted ZIR node")]
fn lift_node(
    src: &ZirModule,
    b: &mut JvpBuilder,
    free_map: &DenseMap<RegionId, Vec<ValueId>>,
    dst_rid: RegionId,
    nid: NodeId,
    kind: NodeKind,
    val_map: &mut FastHashMap<ValueId, ValueId>,
    orig_to_lifted: &mut DenseMap<ValueId, ValueId>,
    worklist: &mut Vec<LiftJob>,
    span: Span,
) {
    let orig_in = src.node_inputs(nid).unwrap_or(&[]);
    let orig_out = src.node_outputs(nid).unwrap_or(&[]);
    let mapped_in: Vec<ValueId> = orig_in
        .iter()
        .map(|&v| val_map.get(&v).copied().unwrap_or(ValueId(0)))
        .collect();
    let out_facts: Vec<EdgeFact> = orig_out
        .iter()
        .map(|&v| src.edge_fact(v).cloned().unwrap_or_else(EdgeFact::unknown))
        .collect();
    let first = out_facts.first().cloned().unwrap_or_else(EdgeFact::unknown);
    let dst_outs = match kind {
        NodeKind::Const(cid) => {
            let cv = src.const_val(cid).cloned().unwrap_or(ConstVal::Unit);
            vec![b.emit_const(dst_rid, cv, first, span)]
        }
        NodeKind::Prim(op) => vec![b.emit_prim(dst_rid, op, &mapped_in, first, span)],
        NodeKind::LoadParam { index } => vec![b.emit_load_param(dst_rid, index, first, span)],
        NodeKind::Apply { target } => b.emit_apply(dst_rid, target, &mapped_in, &out_facts, span),
        NodeKind::PortCall { port, op } => {
            b.latch_err(crate::ad_jvp::JvpError::ImpurePortCall {
                node: nid,
                port,
                op,
            });
            Vec::new()
        }
        _ => lift_ctrl_node(
            src, b, free_map, dst_rid, kind, &mapped_in, &out_facts, first, val_map, worklist, span,
        ),
    };
    for (&ov, &dv) in orig_out.iter().zip(dst_outs.iter()) {
        val_map.insert(ov, dv);
        orig_to_lifted.insert(ov, dv);
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "lifts outer lexical refs across structured control-flow boundaries"
)]
fn lift_ctrl_node(
    src: &ZirModule,
    b: &mut JvpBuilder,
    free_map: &DenseMap<RegionId, Vec<ValueId>>,
    dst_rid: RegionId,
    kind: NodeKind,
    mapped_in: &[ValueId],
    out_facts: &[EdgeFact],
    first: EdgeFact,
    val_map: &FastHashMap<ValueId, ValueId>,
    worklist: &mut Vec<LiftJob>,
    span: Span,
) -> Vec<ValueId> {
    let extra = union_child_free(src, free_map, kind);
    let extra_mapped: Vec<ValueId> = extra
        .iter()
        .map(|&v| val_map.get(&v).copied().unwrap_or(ValueId(0)))
        .collect();
    match kind {
        NodeKind::Gamma { branches } => {
            let (&sel, fwd) = mapped_in.split_first().unwrap_or((&ValueId(0), &[]));
            let mut full_fwd = fwd.to_vec();
            full_fwd.extend_from_slice(&extra_mapped);
            let mut dst_brs = Vec::new();
            for &br in src.gamma_branches(branches).unwrap_or(&[]) {
                dst_brs.push(schedule_lifted_child(src, b, br, &extra, false, worklist));
            }
            b.emit_gamma(dst_rid, sel, &full_fwd, &dst_brs, out_facts, span)
        }
        NodeKind::Theta { body } => {
            let mut full_in = mapped_in.to_vec();
            full_in.extend_from_slice(&extra_mapped);
            let mut full_facts = out_facts.to_vec();
            for &ev in &extra {
                full_facts.push(src.edge_fact(ev).cloned().unwrap_or_else(EdgeFact::unknown));
            }
            let dst_b = schedule_lifted_child(src, b, body, &extra, true, worklist);
            b.emit_theta(dst_rid, dst_b, &full_in, &full_facts, span)
        }
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => {
            let mut full_caps = mapped_in.to_vec();
            full_caps.extend_from_slice(&extra_mapped);
            let dst_b = schedule_lifted_child(src, b, body, &extra, false, worklist);
            vec![b.emit_lambda(
                dst_rid,
                dst_b,
                param_count,
                result_count,
                &full_caps,
                first,
                span,
            )]
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => lift_else_node(
            src,
            b,
            dst_rid,
            body,
            arms,
            default_arm,
            mapped_in,
            &extra,
            &extra_mapped,
            out_facts,
            worklist,
            span,
        ),
        _ => Vec::new(),
    }
}

#[expect(clippy::too_many_arguments, reason = "lifts outer refs for ElseHandle")]
fn lift_else_node(
    src: &ZirModule,
    b: &mut JvpBuilder,
    dst_rid: RegionId,
    body: RegionId,
    arms: crate::ir::IdSpan,
    default_arm: Option<RegionId>,
    mapped_in: &[ValueId],
    extra: &[ValueId],
    extra_mapped: &[ValueId],
    out_facts: &[EdgeFact],
    worklist: &mut Vec<LiftJob>,
    span: Span,
) -> Vec<ValueId> {
    let mut full_in = mapped_in.to_vec();
    full_in.extend_from_slice(extra_mapped);
    let dst_body = schedule_lifted_child(src, b, body, extra, false, worklist);
    let mut dst_arms = Vec::new();
    for arm in src.else_arms(arms).unwrap_or(&[]) {
        dst_arms.push(ElseArm {
            atom: arm.atom,
            handler: schedule_lifted_child(src, b, arm.handler, extra, false, worklist),
        });
    }
    let dst_def = default_arm.map(|d| schedule_lifted_child(src, b, d, extra, false, worklist));
    b.emit_else_handle(
        dst_rid, dst_body, &dst_arms, dst_def, &full_in, out_facts, span,
    )
}

fn union_child_free(
    src: &ZirModule,
    free_map: &DenseMap<RegionId, Vec<ValueId>>,
    kind: NodeKind,
) -> Vec<ValueId> {
    let mut set: FastHashSet<ValueId> = FastHashSet::default();
    for c in direct_child_regions(src, kind) {
        if let Some(vs) = free_map.get(c) {
            set.extend(vs.iter().copied());
        }
    }
    let mut out: Vec<ValueId> = set.into_iter().collect();
    out.sort();
    out
}

fn schedule_lifted_child(
    src: &ZirModule,
    b: &mut JvpBuilder,
    orig_rid: RegionId,
    extra: &[ValueId],
    is_theta: bool,
    worklist: &mut Vec<LiftJob>,
) -> RegionId {
    let kind = src
        .regions
        .get(orig_rid)
        .map_or(RegionKind::Function, |r| r.kind);
    let orig_param_count = src.regions.get(orig_rid).map_or(0, |r| r.params.len());
    let specs = region_specs_with_extra(src, orig_rid, extra);
    let (dst_rid, dst_params) = b.create_region(kind, &specs);
    let extra_dst: Vec<ValueId> = dst_params.get(orig_param_count..).unwrap_or(&[]).to_vec();
    let extra_bindings: Vec<(ValueId, ValueId)> = extra
        .iter()
        .copied()
        .zip(extra_dst.iter().copied())
        .collect();
    let theta_extra_params = if is_theta { extra_dst } else { Vec::new() };
    worklist.push(LiftJob {
        orig_rid,
        dst_rid,
        dst_params,
        extra_bindings,
        theta_extra_params,
    });
    dst_rid
}

fn region_specs_with_extra(src: &ZirModule, rid: RegionId, extra: &[ValueId]) -> Vec<ParamSpec> {
    let reg = &src.regions.as_slice()[rid.0 as usize];
    let mut specs = Vec::with_capacity(reg.params.len() + extra.len());
    for &pv in &reg.params {
        specs.push(ParamSpec {
            name: src.values.get(pv).and_then(|d| d.name),
            fact: src.edge_fact(pv).cloned().unwrap_or_else(EdgeFact::unknown),
        });
    }
    for &ev in extra {
        specs.push(ParamSpec {
            name: src.values.get(ev).and_then(|d| d.name),
            fact: src.edge_fact(ev).cloned().unwrap_or_else(EdgeFact::unknown),
        });
    }
    specs
}
