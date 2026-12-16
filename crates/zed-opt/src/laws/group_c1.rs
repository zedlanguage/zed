//! Group C1 laws (Laws 12–13): `FixUnfolding` and `FixFusion`.

use zed_hash::{FxHashMap, FxHashSet};
use zed_num::Int;
use zed_span::Span;
use zed_verify::AlgebraLawId;
use zed_zir::{
    ConstVal, EdgeFact, IdSpan, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ValueId, ZirModule,
};

use super::clone::{
    clone_region_tree, inline_region_into, node_span, region_tree_uses_any_set, set_region_results,
};
use super::group_b2::collect_theta_nodes;
use super::guards::{debug_filter_allows, is_pure_total_region};
use super::index::{ModuleIndex, RewriteBatch};
use super::{LawConfig, LawWitnessDetail};

/// Law 12 (`FixUnfolding`): `fix(F) ≡ F(fix(F))` — one-step `Theta` peel.
pub(crate) fn apply_fix_unfolding(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    for (rid, nid, body) in collect_theta_nodes(module) {
        if !batch.can_visit(nid) {
            continue;
        }
        try_unfold_theta_one(module, idx, config, batch, rid, nid, body);
    }
}

fn try_unfold_theta_one(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
    rid: RegionId,
    nid: NodeId,
    body: RegionId,
) {
    let inputs = module.node_inputs(nid).unwrap_or(&[]).to_vec();
    let outputs = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    let sp = node_span(module, nid);
    let eligible = module
        .regions
        .get(rid)
        .is_some_and(|r| r.kind != RegionKind::GammaBranch)
        && module.regions.get(body).is_some_and(|body_reg| {
            body_reg.nodes.len() <= config.max_unfold_nodes
                && is_pure_total_region(module, idx, body)
                && body_reg
                    .results
                    .first()
                    .and_then(|&c| idx.const_of(module, c))
                    != Some(&ConstVal::Bool(false))
        })
        && !inputs.is_empty()
        && inputs.iter().any(|&v| idx.const_of(module, v).is_some())
        && debug_filter_allows(AlgebraLawId::FixUnfolding, &[sp], config);
    if !eligible {
        return;
    }
    downgrade_outer_unique_refs(module, batch, body);
    let inlined = inline_region_into(batch, module, idx, body, rid, Some(nid), &inputs);
    if inlined.len() == outputs.len() + 1 {
        let gamma_outs = emit_unfold_gamma(
            module,
            idx,
            batch,
            rid,
            nid,
            body,
            inlined[0],
            &inlined[1..],
            &outputs,
            sp,
        );
        for (&old_o, &new_o) in outputs.iter().zip(gamma_outs.iter()) {
            batch.substitute(old_o, new_o);
        }
        batch.mark_dead(nid);
        batch.record_fire(
            nid,
            AlgebraLawId::FixUnfolding,
            LawWitnessDetail::ControlRewrite {
                node: nid.0,
                partner: None,
            },
            None,
        );
    }
}

fn downgrade_outer_unique_refs(module: &mut ZirModule, batch: &mut RewriteBatch, root: RegionId) {
    let mut inner_regions = FxHashSet::default();
    let mut stack = vec![root];
    let mut referenced = Vec::new();
    while let Some(rid) = stack.pop() {
        if !inner_regions.insert(rid) {
            continue;
        }
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        referenced.extend_from_slice(&reg.results);
        for &nid in &reg.nodes {
            referenced.extend_from_slice(module.node_inputs(nid).unwrap_or(&[]));
            if let Some(node) = module.nodes.get(nid) {
                match node.kind {
                    NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => stack.push(body),
                    NodeKind::Gamma { branches }
                    | NodeKind::ParBool { branches, .. }
                    | NodeKind::ParFork { branches, .. }
                    | NodeKind::DagSchedule {
                        chunks: branches, ..
                    } => {
                        stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                    }
                    NodeKind::ElseHandle {
                        body,
                        arms,
                        default_arm,
                    } => {
                        stack.push(body);
                        stack.extend(
                            module
                                .else_arms(arms)
                                .unwrap_or(&[])
                                .iter()
                                .map(|a| a.handler),
                        );
                        stack.extend(default_arm);
                    }
                    _ => {}
                }
            }
        }
    }
    for v in referenced {
        let rv = batch.resolve(v);
        if module
            .values
            .get(rv)
            .is_some_and(|vd| !inner_regions.contains(&vd.region))
        {
            batch.downgrade_unique(module, rv);
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "peeled-loop Gamma builder creates stop/continue branches and emits Gamma"
)]
fn emit_unfold_gamma(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    body: RegionId,
    cont1: ValueId,
    next1: &[ValueId],
    outputs: &[ValueId],
    span: Span,
) -> Vec<ValueId> {
    let next_facts: Vec<EdgeFact> = next1
        .iter()
        .map(|&v| module.edge_fact(v).cloned().unwrap_or_default())
        .collect();
    let out_facts: Vec<EdgeFact> = outputs
        .iter()
        .map(|&v| module.edge_fact(v).cloned().unwrap_or_default())
        .collect();
    let (br_done, done_params) = batch.create_region(module, RegionKind::GammaBranch, &next_facts);
    set_region_results(module, br_done, done_params);
    let (br_cont, cont_params) = batch.create_region(module, RegionKind::GammaBranch, &next_facts);
    let cloned_body = clone_region_tree(
        batch,
        module,
        idx,
        body,
        RegionKind::ThetaBody,
        &FxHashMap::default(),
    );
    let (_, res_outs) = batch.emit_node(
        module,
        br_cont,
        None,
        NodeKind::Theta { body: cloned_body },
        &cont_params,
        &out_facts,
        span,
    );
    set_region_results(module, br_cont, res_outs);
    let br_start = u32::try_from(module.region_pool.len()).unwrap_or(u32::MAX);
    module.region_pool.push(br_done);
    module.region_pool.push(br_cont);
    let mut gamma_in = Vec::with_capacity(1 + next1.len());
    gamma_in.push(cont1);
    gamma_in.extend_from_slice(next1);
    batch
        .emit_node(
            module,
            rid,
            Some(anchor),
            NodeKind::Gamma {
                branches: IdSpan::new(br_start, 2),
            },
            &gamma_in,
            &out_facts,
            span,
        )
        .1
}

/// Law 13 (`FixFusion`): Fuses adjacent independent lockstep `Theta` loops.
pub(crate) fn apply_fix_fusion(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
) {
    let rids: Vec<RegionId> = module.regions.iter_enumerated().map(|(r, _)| r).collect();
    for rid in rids {
        if idx.is_cryptosafe_region(rid) {
            continue;
        }
        let nodes = module
            .regions
            .get(rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        let mut i = 0usize;
        while i + 1 < nodes.len() && batch.has_budget() {
            let (t1, t2) = (nodes[i], nodes[i + 1]);
            if !batch.is_dead(t1)
                && !batch.is_dead(t2)
                && !batch.is_protected(t1)
                && !batch.is_protected(t2)
                && let (Some(NodeKind::Theta { body: b1 }), Some(NodeKind::Theta { body: b2 })) = (
                    module.nodes.get(t1).map(|n| n.kind),
                    module.nodes.get(t2).map(|n| n.kind),
                )
                && try_fuse_lockstep_thetas(module, idx, config, batch, rid, t1, b1, t2, b2)
            {
                i += 2;
            } else {
                i += 1;
            }
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "lockstep Theta fusion connects both loop nodes and body regions"
)]
fn try_fuse_lockstep_thetas(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    config: &LawConfig,
    batch: &mut RewriteBatch,
    rid: RegionId,
    t1: NodeId,
    b1: RegionId,
    t2: NodeId,
    b2: RegionId,
) -> bool {
    let in1 = module.node_inputs(t1).unwrap_or(&[]).to_vec();
    let in2 = module.node_inputs(t2).unwrap_or(&[]).to_vec();
    let out1 = module.node_outputs(t1).unwrap_or(&[]).to_vec();
    let out2 = module.node_outputs(t2).unwrap_or(&[]).to_vec();
    let (sp1, sp2) = (node_span(module, t1), node_span(module, t2));
    let out1_set: FxHashSet<ValueId> = out1.iter().copied().collect();
    if in1.is_empty()
        || in2.is_empty()
        || !is_pure_total_region(module, idx, b1)
        || !is_pure_total_region(module, idx, b2)
        || in2.iter().any(|v| out1_set.contains(v))
        || region_tree_uses_any_set(module, b2, &out1_set)
        || !same_value_or_int_const(module, idx, in1[0], in2[0])
        || !same_induction_driver(module, idx, b1, b2)
        || !debug_filter_allows(AlgebraLawId::FixFusion, &[sp1, sp2], config)
    {
        return false;
    }
    let Some(fused_outs) = emit_fused_theta(
        module, idx, batch, rid, t2, b1, b2, &in1, &in2, &out1, &out2, sp1,
    ) else {
        return false;
    };
    batch.substitute(out1[0], fused_outs[0]);
    for (&o, &fo) in out1.iter().skip(1).zip(fused_outs[1..in1.len()].iter()) {
        batch.substitute(o, fo);
    }
    batch.substitute(out2[0], fused_outs[0]);
    for (&o, &fo) in out2.iter().skip(1).zip(fused_outs[in1.len()..].iter()) {
        batch.substitute(o, fo);
    }
    batch.mark_dead(t1);
    batch.mark_dead(t2);
    batch.add_matched(t1);
    batch.record_fire(
        t2,
        AlgebraLawId::FixFusion,
        LawWitnessDetail::Fuse {
            outer: t2.0,
            inner: t1.0,
        },
        None,
    );
    true
}

#[expect(
    clippy::too_many_arguments,
    reason = "fused Theta emitter combines carried inputs, bodies, and output facts"
)]
fn emit_fused_theta(
    module: &mut ZirModule,
    idx: &ModuleIndex,
    batch: &mut RewriteBatch,
    rid: RegionId,
    anchor: NodeId,
    b1: RegionId,
    b2: RegionId,
    in1: &[ValueId],
    in2: &[ValueId],
    out1: &[ValueId],
    out2: &[ValueId],
    span: Span,
) -> Option<Vec<ValueId>> {
    let mut fused_in = vec![batch.resolve(in1[0])];
    fused_in.extend(in1.iter().skip(1).map(|&v| batch.resolve(v)));
    fused_in.extend(in2.iter().skip(1).map(|&v| batch.resolve(v)));
    let p_facts: Vec<EdgeFact> = fused_in
        .iter()
        .map(|&v| module.edge_fact(v).cloned().unwrap_or_default())
        .collect();
    let (fused_body, f_params) = batch.create_region(module, RegionKind::ThetaBody, &p_facts);
    let mut b1_args = vec![f_params[0]];
    b1_args.extend_from_slice(&f_params[1..in1.len()]);
    let mut b2_args = vec![f_params[0]];
    b2_args.extend_from_slice(&f_params[in1.len()..]);
    let res1 = inline_region_into(batch, module, idx, b1, fused_body, None, &b1_args);
    let res2 = inline_region_into(batch, module, idx, b2, fused_body, None, &b2_args);
    if res1.len() != in1.len() + 1 || res2.len() != in2.len() + 1 {
        return None;
    }
    let mut fused_res = vec![res1[0], res1[1]];
    fused_res.extend_from_slice(&res1[2..]);
    fused_res.extend_from_slice(&res2[2..]);
    set_region_results(module, fused_body, fused_res);
    let mut out_facts = vec![module.edge_fact(out1[0]).cloned().unwrap_or_default()];
    out_facts.extend(
        out1.iter()
            .skip(1)
            .map(|&v| module.edge_fact(v).cloned().unwrap_or_default()),
    );
    out_facts.extend(
        out2.iter()
            .skip(1)
            .map(|&v| module.edge_fact(v).cloned().unwrap_or_default()),
    );
    Some(
        batch
            .emit_node(
                module,
                rid,
                Some(anchor),
                NodeKind::Theta { body: fused_body },
                &fused_in,
                &out_facts,
                span,
            )
            .1,
    )
}

fn same_value_or_int_const(module: &ZirModule, idx: &ModuleIndex, a: ValueId, b: ValueId) -> bool {
    a == b
        || matches!(
            (idx.const_of(module, a), idx.const_of(module, b)),
            (Some(ConstVal::Int(x)), Some(ConstVal::Int(y))) if x == y
        )
}

fn same_induction_driver(
    module: &ZirModule,
    idx: &ModuleIndex,
    b1: RegionId,
    b2: RegionId,
) -> bool {
    let extract = |rid: RegionId| -> Option<(PrimOp, Int, PrimOp, Int, bool)> {
        let reg = module.regions.get(rid)?;
        let (p0, cont, next_i) = (
            *reg.params.first()?,
            *reg.results.first()?,
            *reg.results.get(1)?,
        );
        let (step_n, cmp_n) = (idx.producer(next_i)?, idx.producer(cont)?);
        let (NodeKind::Prim(step_op), NodeKind::Prim(cmp_op)) = (
            module.nodes.get(step_n)?.kind,
            module.nodes.get(cmp_n)?.kind,
        ) else {
            return None;
        };
        let (step_in, cmp_in) = (module.node_inputs(step_n)?, module.node_inputs(cmp_n)?);
        let (ConstVal::Int(step_c), ConstVal::Int(bound_c)) = (step_in.len() == 2
            && step_in[0] == p0
            && cmp_in.len() == 2
            && (cmp_in[0] == p0 || cmp_in[0] == next_i))
            .then(|| {
                Some((
                    idx.const_of(module, step_in[1])?,
                    idx.const_of(module, cmp_in[1])?,
                ))
            })
            .flatten()?
        else {
            return None;
        };
        Some((
            step_op,
            step_c.clone(),
            cmp_op,
            bound_c.clone(),
            cmp_in[0] == next_i,
        ))
    };
    matches!((extract(b1), extract(b2)), (Some(d1), Some(d2)) if d1 == d2)
}
