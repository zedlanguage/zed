//! `Theta` union SROA IR rewriting, next-iteration pair emission, and exit materialization.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, NodeId, RegionId, ValueId, ValueOrigin, ZirModule, ZirType};

use crate::wave_o8_util::{alloc_value, push_value_pool};

use super::UnionTagSroaReport;
use super::analyze::{ScalarAtomUnion, UnionUsePlan};
use super::rewrite::{
    apply_union_use_rewrites, emit_const, emit_decompose_entry, emit_materialize_union,
    splice_around_node,
};
use super::theta::{ArmSource, NextUnionPlan, ThetaSlotPlan};

#[derive(Default)]
struct ThetaAcc {
    new_ins: Vec<ValueId>,
    new_outs: Vec<ValueId>,
    new_params: Vec<ValueId>,
    new_results: Vec<ValueId>,
    pre_nodes: Vec<NodeId>,
    post_nodes: Vec<NodeId>,
    body_tail: Vec<NodeId>,
    exit_folds: Vec<(UnionUsePlan, ScalarAtomUnion, ValueId, ValueId, EdgeFact)>,
}

/// Applies all verified `Theta` union split plans to `theta_nid`.
pub(crate) fn apply_theta_union_plans(
    module: &mut ZirModule,
    parent_rid: RegionId,
    theta_nid: NodeId,
    body_rid: RegionId,
    plans: Vec<ThetaSlotPlan>,
    report: &mut UnionTagSroaReport,
) {
    let span = module.node_span(theta_nid).unwrap_or_else(Span::synthetic);
    let old_ins = module.node_inputs(theta_nid).unwrap_or(&[]).to_vec();
    let old_outs = module.node_outputs(theta_nid).unwrap_or(&[]).to_vec();
    let (old_params, old_results) = module
        .regions
        .get(body_rid)
        .map(|r| (r.params.clone(), r.results.clone()))
        .unwrap_or_default();
    let mut by_slot: Vec<Option<ThetaSlotPlan>> = (0..old_ins.len()).map(|_| None).collect();
    for p in plans {
        let slot = p.slot;
        by_slot[slot] = Some(p);
    }
    let mut acc = ThetaAcc {
        new_results: vec![old_results[0]],
        ..ThetaAcc::default()
    };
    for slot in 0..old_ins.len() {
        if let Some(plan) = by_slot[slot].take() {
            rewrite_split_slot(
                module,
                (parent_rid, theta_nid, body_rid, span),
                (old_ins[slot], old_outs[slot]),
                plan,
                &mut acc,
                report,
            );
        } else {
            acc.new_ins.push(old_ins[slot]);
            acc.new_outs.push(old_outs[slot]);
            acc.new_params.push(old_params[slot]);
            acc.new_results.push(old_results[slot + 1]);
        }
    }
    finalize_theta_node(module, parent_rid, theta_nid, body_rid, &mut acc);
    let no_exempt = FastHashSet::default();
    for (eplan, union, e_has, e_pay, sfact) in acc.exit_folds {
        report.tag_checks_folded += apply_union_use_rewrites(
            module, parent_rid, &eplan, union, e_has, e_pay, &sfact, &no_exempt, span,
        );
    }
}

fn alloc_slot_pairs(
    module: &mut ZirModule,
    (parent_rid, theta_nid, body_rid): (RegionId, NodeId, RegionId),
    p_idx: u32,
    o_idx: u32,
    scalar_fact: &EdgeFact,
) -> ((ValueId, ValueId), (ValueId, ValueId)) {
    let bf = EdgeFact::typed(ZirType::Bool);
    let p_has = alloc_value(
        module,
        body_rid,
        ValueOrigin::RegionParam {
            region: body_rid,
            index: p_idx,
        },
        bf.clone(),
    );
    let p_pay = alloc_value(
        module,
        body_rid,
        ValueOrigin::RegionParam {
            region: body_rid,
            index: p_idx + 1,
        },
        scalar_fact.clone(),
    );
    let e_has = alloc_value(
        module,
        parent_rid,
        ValueOrigin::NodeOutput {
            node: theta_nid,
            index: o_idx,
        },
        bf,
    );
    let e_pay = alloc_value(
        module,
        parent_rid,
        ValueOrigin::NodeOutput {
            node: theta_nid,
            index: o_idx + 1,
        },
        scalar_fact.clone(),
    );
    ((p_has, p_pay), (e_has, e_pay))
}

fn rewrite_split_slot(
    module: &mut ZirModule,
    (parent_rid, theta_nid, body_rid, span): (RegionId, NodeId, RegionId, Span),
    (old_in, old_out): (ValueId, ValueId),
    plan: ThetaSlotPlan,
    acc: &mut ThetaAcc,
    report: &mut UnionTagSroaReport,
) {
    let (init_h, init_p, enodes) = emit_decompose_entry(
        module,
        parent_rid,
        old_in,
        plan.union,
        &plan.scalar_fact,
        span,
    );
    acc.pre_nodes.extend(enodes);
    let p_idx = u32::try_from(acc.new_params.len()).unwrap_or(u32::MAX);
    let o_idx = u32::try_from(acc.new_outs.len()).unwrap_or(u32::MAX);
    let ((p_has, p_pay), (e_has, e_pay)) = alloc_slot_pairs(
        module,
        (parent_rid, theta_nid, body_rid),
        p_idx,
        o_idx,
        &plan.scalar_fact,
    );
    let exempt_brs: FastHashSet<RegionId> = match &plan.next {
        NextUnionPlan::GammaJoin { arms, .. } => arms.iter().map(|&(br, _)| br).collect(),
        _ => FastHashSet::default(),
    };
    report.tag_checks_folded += apply_union_use_rewrites(
        module,
        body_rid,
        &plan.body_uses,
        plan.union,
        p_has,
        p_pay,
        &plan.scalar_fact,
        &exempt_brs,
        span,
    );
    let refined_fact = EdgeFact::typed(plan.union.scalar.to_zir_type());
    for rv in plan.refined_scalars {
        if let Some(ef) = module.edge_facts.get_mut(rv.index()) {
            *ef = refined_fact.clone();
        }
    }
    let (next_h, next_p) = emit_next_pair(
        module,
        body_rid,
        plan.next,
        plan.union,
        &plan.scalar_fact,
        (p_has, p_pay),
        span,
        &mut acc.body_tail,
    );
    acc.new_ins.extend([init_h, init_p]);
    acc.new_outs.extend([e_has, e_pay]);
    acc.new_params.extend([p_has, p_pay]);
    acc.new_results.extend([next_h, next_p]);
    if plan.exit_used {
        if let Some(eplan) = plan.exit_uses {
            acc.exit_folds
                .push((eplan, plan.union, e_has, e_pay, plan.scalar_fact));
        } else {
            acc.post_nodes.push(emit_materialize_union(
                module, parent_rid, e_has, e_pay, plan.union, old_out, span,
            ));
            report.exits_materialized += 1;
        }
    }
    report.theta_slots_split += 1;
}

#[expect(
    clippy::too_many_arguments,
    reason = "Next-iteration pair emission inputs"
)]
fn emit_next_pair(
    module: &mut ZirModule,
    body_rid: RegionId,
    next: NextUnionPlan,
    union: ScalarAtomUnion,
    scalar_fact: &EdgeFact,
    (p_has, p_pay): (ValueId, ValueId),
    span: Span,
    body_tail: &mut Vec<NodeId>,
) -> (ValueId, ValueId) {
    match next {
        NextUnionPlan::SelfParam => (p_has, p_pay),
        NextUnionPlan::KnownAtom => {
            emit_atom_pair(module, body_rid, union, scalar_fact, span, body_tail)
        }
        NextUnionPlan::KnownScalar(v) => (
            emit_const(
                module,
                body_rid,
                ConstVal::Bool(true),
                EdgeFact::typed(ZirType::Bool),
                span,
                body_tail,
            ),
            v,
        ),
        NextUnionPlan::GammaJoin { gamma_nid, arms } => emit_gamma_next_pair(
            module,
            body_rid,
            gamma_nid,
            arms,
            union,
            scalar_fact,
            (p_has, p_pay),
            span,
        ),
    }
}

#[expect(clippy::too_many_arguments, reason = "Gamma next-pair emission inputs")]
fn emit_gamma_next_pair(
    module: &mut ZirModule,
    body_rid: RegionId,
    gamma_nid: NodeId,
    arms: Vec<(RegionId, ArmSource)>,
    union: ScalarAtomUnion,
    scalar_fact: &EdgeFact,
    (p_has, p_pay): (ValueId, ValueId),
    span: Span,
) -> (ValueId, ValueId) {
    let h_out = alloc_value(
        module,
        body_rid,
        ValueOrigin::NodeOutput {
            node: gamma_nid,
            index: 0,
        },
        EdgeFact::typed(ZirType::Bool),
    );
    let p_out = alloc_value(
        module,
        body_rid,
        ValueOrigin::NodeOutput {
            node: gamma_nid,
            index: 1,
        },
        scalar_fact.clone(),
    );
    for (br, src) in arms {
        let mut bnodes = Vec::new();
        let (ah, ap) = match src {
            ArmSource::SelfParam => (p_has, p_pay),
            ArmSource::KnownAtom => {
                emit_atom_pair(module, br, union, scalar_fact, span, &mut bnodes)
            }
            ArmSource::KnownScalar(v) => (
                emit_const(
                    module,
                    br,
                    ConstVal::Bool(true),
                    EdgeFact::typed(ZirType::Bool),
                    span,
                    &mut bnodes,
                ),
                v,
            ),
        };
        if let Some(breg) = module.regions.get_mut(br) {
            breg.nodes.extend(bnodes);
            breg.results = vec![ah, ap];
        }
    }
    let out_span = push_value_pool(module, &[h_out, p_out]);
    if let Some(node) = module.nodes.get_mut(gamma_nid) {
        node.outputs = out_span;
    }
    (h_out, p_out)
}

fn emit_atom_pair(
    module: &mut ZirModule,
    rid: RegionId,
    union: ScalarAtomUnion,
    scalar_fact: &EdgeFact,
    span: Span,
    nodes: &mut Vec<NodeId>,
) -> (ValueId, ValueId) {
    let h = emit_const(
        module,
        rid,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        span,
        nodes,
    );
    let (dc, _) = union.scalar.dummy_const();
    (
        h,
        emit_const(module, rid, dc, scalar_fact.clone(), span, nodes),
    )
}

fn finalize_theta_node(
    module: &mut ZirModule,
    parent_rid: RegionId,
    theta_nid: NodeId,
    body_rid: RegionId,
    acc: &mut ThetaAcc,
) {
    let (in_span, out_span) = (
        push_value_pool(module, &acc.new_ins),
        push_value_pool(module, &acc.new_outs),
    );
    if let Some(node) = module.nodes.get_mut(theta_nid) {
        node.inputs = in_span;
        node.outputs = out_span;
    }
    for (idx, &ov) in acc.new_outs.iter().enumerate() {
        if let Some(def) = module.values.get_mut(ov) {
            def.region = parent_rid;
            def.origin = ValueOrigin::NodeOutput {
                node: theta_nid,
                index: u32::try_from(idx).unwrap_or(u32::MAX),
            };
        }
    }
    for (idx, &pv) in acc.new_params.iter().enumerate() {
        if let Some(def) = module.values.get_mut(pv) {
            def.region = body_rid;
            def.origin = ValueOrigin::RegionParam {
                region: body_rid,
                index: u32::try_from(idx).unwrap_or(u32::MAX),
            };
        }
    }
    if let Some(breg) = module.regions.get_mut(body_rid) {
        breg.params = std::mem::take(&mut acc.new_params);
        breg.results = std::mem::take(&mut acc.new_results);
        breg.nodes.extend(acc.body_tail.iter().copied());
    }
    splice_around_node(
        module,
        parent_rid,
        theta_nid,
        &acc.pre_nodes,
        &acc.post_nodes,
    );
}
