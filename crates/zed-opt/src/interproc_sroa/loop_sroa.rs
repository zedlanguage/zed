//! `O(V + E)` Loop-Carried Record SROA for RVSDG `Theta` loops.
//!
//! Scalar-replaces `Record`-typed loop-carried `Theta` state (`1..=16` fields)
//! across `RecordMake`, `RecordWith` chains, and inner `Gamma`/`ElseHandle`
//! branches, folding `RecordGet` projections and neutralizing dead allocations.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_span::Span;
use zed_zir::{EdgeFact, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use super::InterprocSroaStats;
use super::record_emit::{
    alloc_node_out_scalars, alloc_region_param_scalars, emit_record_gets, emit_record_make_into,
    finalize_record_sroa, push_pool, splice_around_node,
};
use super::record_util::{
    RecordExpr, collect_expr_uses, collect_only_record_gets, ctrl_child_regions,
    decompose_record_chain_only, decompose_record_expr, extract_record_shape,
    materialize_record_expr, merge_expr_facts,
};
use super::scan::{ModuleScan, ValUse};

struct ThetaSlotPlan {
    slot: usize,
    fields: Vec<SymId>,
    field_facts: Vec<EdgeFact>,
    init_expr: Option<RecordExpr>,
    next_expr: RecordExpr,
    projs: Vec<(NodeId, ValueId, usize)>,
    post_projs: Option<Vec<(NodeId, ValueId, usize)>>,
}

struct ThetaRewriteCtx<'a> {
    parent_rid: RegionId,
    theta_nid: NodeId,
    body_rid: RegionId,
    span: Span,
    val_remap: &'a mut FastHashMap<ValueId, ValueId>,
    dead_projs: &'a mut Vec<NodeId>,
    maybe_dead: &'a mut Vec<NodeId>,
    stats: &'a mut InterprocSroaStats,
}

/// Runs one `O(V + E)` pass of `Theta` loop-carried `Record` SROA.
pub(crate) fn sroa_theta_records(
    module: &mut ZirModule,
    scan: &ModuleScan,
    stats: &mut InterprocSroaStats,
) -> bool {
    let mut thetas = Vec::new();
    for (rid, reg) in module.regions.iter_enumerated() {
        if scan.in_crypto[rid.index()] {
            continue;
        }
        for &nid in &reg.nodes {
            if let NodeKind::Theta { body } = module.nodes.as_slice()[nid.index()].kind
                && !scan.in_crypto[body.index()]
            {
                thetas.push((rid, nid, body));
            }
        }
    }
    let mut changed = false;
    let mut val_remap: FastHashMap<ValueId, ValueId> = FastHashMap::default();
    let mut dead_projs: Vec<NodeId> = Vec::new();
    let mut maybe_dead: Vec<NodeId> = Vec::new();
    for (parent_rid, theta_nid, body_rid) in thetas {
        let plans = analyze_theta_slots(module, scan, parent_rid, theta_nid, body_rid);
        if plans.is_empty() {
            continue;
        }
        let span = module.node_spans[theta_nid.index()];
        let mut rctx = ThetaRewriteCtx {
            parent_rid,
            theta_nid,
            body_rid,
            span,
            val_remap: &mut val_remap,
            dead_projs: &mut dead_projs,
            maybe_dead: &mut maybe_dead,
            stats,
        };
        rewrite_theta_slots(module, &plans, &mut rctx);
        changed = true;
    }
    if changed {
        finalize_record_sroa(module, &val_remap, &dead_projs, &maybe_dead, stats);
    }
    changed
}

fn analyze_theta_slots(
    module: &ZirModule,
    scan: &ModuleScan,
    parent_rid: RegionId,
    theta_nid: NodeId,
    body_rid: RegionId,
) -> Vec<ThetaSlotPlan> {
    let theta_ins = module.node_inputs(theta_nid).unwrap_or(&[]);
    let theta_outs = module.node_outputs(theta_nid).unwrap_or(&[]);
    let body_reg = &module.regions.as_slice()[body_rid.index()];
    if theta_ins.len() != body_reg.params.len()
        || theta_outs.len() != body_reg.params.len()
        || body_reg.results.len() != body_reg.params.len() + 1
    {
        return Vec::new();
    }
    let allowed_regions = collect_branch_descendants(module, scan, body_rid);
    let mut used_ctrls = FastHashSet::default();
    let mut plans = Vec::new();
    for (slot, &param_vid) in body_reg.params.iter().enumerate() {
        let edges = (
            theta_ins[slot],
            param_vid,
            body_reg.results[slot + 1],
            theta_outs[slot],
        );
        if let Some(plan) = analyze_single_theta_slot(
            module,
            scan,
            parent_rid,
            body_rid,
            slot,
            edges,
            &allowed_regions,
            &mut used_ctrls,
        ) {
            plans.push(plan);
        }
    }
    plans
}

#[expect(
    clippy::too_many_arguments,
    reason = "single-slot Theta planner checks record expression, param uses, and field facts"
)]
fn analyze_single_theta_slot(
    module: &ZirModule,
    scan: &ModuleScan,
    parent_rid: RegionId,
    body_rid: RegionId,
    slot: usize,
    edges: (ValueId, ValueId, ValueId, ValueId),
    allowed_regions: &FastHashSet<RegionId>,
    used_ctrls: &mut FastHashSet<NodeId>,
) -> Option<ThetaSlotPlan> {
    let (init_vid, param_vid, next_vid, out_vid) = edges;
    let (fields, base_facts) = extract_record_shape(module, param_vid)
        .or_else(|| extract_record_shape(module, init_vid))?;
    let mut local_ctrls = FastHashSet::default();
    let next_expr = decompose_record_expr(
        module,
        scan,
        body_rid,
        next_vid,
        &fields,
        Some(param_vid),
        0,
        used_ctrls,
        &mut local_ctrls,
    )?;
    let mut branch_slots = FastHashSet::default();
    let mut with_nodes = FastHashSet::default();
    if !collect_expr_uses(module, scan, &next_expr, &mut branch_slots, &mut with_nodes) {
        return None;
    }
    let projs = collect_theta_param_uses(
        module,
        scan,
        body_rid,
        slot,
        param_vid,
        &fields,
        allowed_regions,
        &branch_slots,
        &with_nodes,
    )?;
    let init_expr = decompose_record_chain_only(module, parent_rid, init_vid, &fields, None, 0);
    let mut fact_slots: Vec<Option<EdgeFact>> = base_facts.into_iter().map(Some).collect();
    if let Some(ie) = init_expr.as_ref() {
        merge_expr_facts(module, ie, &mut fact_slots)?;
    }
    merge_expr_facts(module, &next_expr, &mut fact_slots)?;
    let field_facts = fact_slots
        .into_iter()
        .map(Option::unwrap_or_default)
        .collect();
    let post_projs = collect_only_record_gets(module, scan, parent_rid, out_vid, &fields);
    used_ctrls.extend(local_ctrls);
    Some(ThetaSlotPlan {
        slot,
        fields,
        field_facts,
        init_expr,
        next_expr,
        projs,
        post_projs,
    })
}

fn collect_branch_descendants(
    module: &ZirModule,
    scan: &ModuleScan,
    body_rid: RegionId,
) -> FastHashSet<RegionId> {
    let mut allowed = FastHashSet::default();
    let mut stack = vec![body_rid];
    while let Some(rid) = stack.pop() {
        if scan.in_crypto[rid.index()] || !allowed.insert(rid) {
            continue;
        }
        for &nid in &module.regions.as_slice()[rid.index()].nodes {
            if let Some(children) = ctrl_child_regions(module, nid) {
                stack.extend(children);
            }
        }
    }
    allowed
}

#[expect(
    clippy::too_many_arguments,
    reason = "fail-closed Theta param verifier checks dominance, branch slots, and withs"
)]
fn collect_theta_param_uses(
    module: &ZirModule,
    scan: &ModuleScan,
    body_rid: RegionId,
    slot: usize,
    param_vid: ValueId,
    fields: &[SymId],
    allowed_regions: &FastHashSet<RegionId>,
    branch_slots: &FastHashSet<(RegionId, usize)>,
    with_nodes: &FastHashSet<NodeId>,
) -> Option<Vec<(NodeId, ValueId, usize)>> {
    let mut projs = Vec::new();
    for use_site in &scan.val_uses[param_vid.index()] {
        match *use_site {
            ValUse::RegionResult { region, result_idx } => {
                let is_self_next = region == body_rid && result_idx == slot + 1;
                if !is_self_next && !branch_slots.contains(&(region, result_idx)) {
                    return None;
                }
            }
            ValUse::NodeInput {
                region,
                node,
                input_idx,
            } => {
                if !allowed_regions.contains(&region) {
                    return None;
                }
                match module.nodes.as_slice()[node.index()].kind {
                    NodeKind::Prim(PrimOp::RecordGet(sym)) if input_idx == 0 => {
                        let fidx = fields.binary_search(&sym).ok()?;
                        let out_vid = module.node_outputs(node)?[0];
                        projs.push((node, out_vid, fidx));
                    }
                    NodeKind::Prim(PrimOp::RecordWith(sym)) if input_idx == 0 => {
                        fields.binary_search(&sym).ok()?;
                        if !with_nodes.contains(&node) {
                            return None;
                        }
                    }
                    _ => return None,
                }
            }
        }
    }
    Some(projs)
}

fn rewrite_theta_slots(
    module: &mut ZirModule,
    plans: &[ThetaSlotPlan],
    ctx: &mut ThetaRewriteCtx<'_>,
) {
    let plan_by_slot: FastHashMap<usize, &ThetaSlotPlan> =
        plans.iter().map(|p| (p.slot, p)).collect();
    let old_ins = module
        .node_inputs(ctx.theta_nid)
        .map_or_else(Vec::new, <[ValueId]>::to_vec);
    let old_params = module.regions.as_slice()[ctx.body_rid.index()]
        .params
        .clone();
    let old_results = module.regions.as_slice()[ctx.body_rid.index()]
        .results
        .clone();
    let old_outs = module
        .node_outputs(ctx.theta_nid)
        .map_or_else(Vec::new, <[ValueId]>::to_vec);

    let mut pre_nodes: Vec<NodeId> = Vec::new();
    let mut post_nodes: Vec<NodeId> = Vec::new();
    let mut new_ins = Vec::with_capacity(old_ins.len());
    let mut new_params = Vec::with_capacity(old_params.len());
    let mut new_results = vec![old_results[0]];
    let mut new_outs = Vec::with_capacity(old_outs.len());

    for slot in 0..old_params.len() {
        if let Some(&plan) = plan_by_slot.get(&slot) {
            rewrite_expanded_theta_slot(
                module,
                plan,
                old_ins[slot],
                old_params[slot],
                old_outs[slot],
                &mut pre_nodes,
                &mut post_nodes,
                &mut new_ins,
                &mut new_params,
                &mut new_results,
                &mut new_outs,
                ctx,
            );
        } else {
            new_ins.push(old_ins[slot]);
            let ppos = u32::try_from(new_params.len()).unwrap_or(u32::MAX);
            if let Some(def) = module.values.get_mut(old_params[slot]) {
                def.origin = ValueOrigin::RegionParam {
                    region: ctx.body_rid,
                    index: ppos,
                };
            }
            new_params.push(old_params[slot]);
            new_results.push(old_results[slot + 1]);
            let opos = u32::try_from(new_outs.len()).unwrap_or(u32::MAX);
            if let Some(def) = module.values.get_mut(old_outs[slot]) {
                def.origin = ValueOrigin::NodeOutput {
                    node: ctx.theta_nid,
                    index: opos,
                };
            }
            new_outs.push(old_outs[slot]);
        }
    }

    let in_span = push_pool(module, &new_ins);
    let out_span = push_pool(module, &new_outs);
    if let Some(node) = module.nodes.get_mut(ctx.theta_nid) {
        node.inputs = in_span;
        node.outputs = out_span;
    }
    if let Some(reg) = module.regions.get_mut(ctx.body_rid) {
        reg.params = new_params;
        reg.results = new_results;
    }
    splice_around_node(module, ctx.parent_rid, ctx.theta_nid, pre_nodes, post_nodes);
}

#[expect(
    clippy::too_many_arguments,
    reason = "per-slot Theta expander updates pre/post node lists and the four slot vectors"
)]
fn rewrite_expanded_theta_slot(
    module: &mut ZirModule,
    plan: &ThetaSlotPlan,
    old_in: ValueId,
    old_param: ValueId,
    old_out: ValueId,
    pre_nodes: &mut Vec<NodeId>,
    post_nodes: &mut Vec<NodeId>,
    new_ins: &mut Vec<ValueId>,
    new_params: &mut Vec<ValueId>,
    new_results: &mut Vec<ValueId>,
    new_outs: &mut Vec<ValueId>,
    ctx: &mut ThetaRewriteCtx<'_>,
) {
    let init_scalars = if let Some(ie) = &plan.init_expr {
        materialize_record_expr(module, ie, &[], &plan.field_facts, ctx.maybe_dead)
    } else {
        emit_record_gets(
            module,
            ctx.parent_rid,
            old_in,
            &plan.fields,
            &plan.field_facts,
            ctx.span,
            pre_nodes,
        )
    };
    new_ins.extend_from_slice(&init_scalars);
    let param_scalars = alloc_region_param_scalars(
        module,
        ctx.body_rid,
        old_param,
        new_params.len(),
        &plan.field_facts,
    );
    new_params.extend_from_slice(&param_scalars);
    for &(proj_nid, out_vid, fidx) in &plan.projs {
        ctx.val_remap.insert(out_vid, param_scalars[fidx]);
        ctx.dead_projs.push(proj_nid);
        ctx.stats.projections_folded += 1;
    }
    let next_scalars = materialize_record_expr(
        module,
        &plan.next_expr,
        &param_scalars,
        &plan.field_facts,
        ctx.maybe_dead,
    );
    new_results.extend_from_slice(&next_scalars);
    let reuse_first = plan.post_projs.as_ref().map(|_| old_out);
    let out_scalars = alloc_node_out_scalars(
        module,
        ctx.parent_rid,
        ctx.theta_nid,
        reuse_first,
        new_outs.len(),
        &plan.field_facts,
    );
    new_outs.extend_from_slice(&out_scalars);
    if let Some(post_projs) = &plan.post_projs {
        for &(proj_nid, out_vid, fidx) in post_projs {
            ctx.val_remap.insert(out_vid, out_scalars[fidx]);
            ctx.dead_projs.push(proj_nid);
            ctx.stats.projections_folded += 1;
        }
    } else {
        emit_record_make_into(
            module,
            ctx.parent_rid,
            &plan.fields,
            &out_scalars,
            old_out,
            ctx.span,
            post_nodes,
        );
    }
}
