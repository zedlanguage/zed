//! Small-`Theta` callee eligibility, `Theta` region cloning, and `O(V + E)`
//! bottom-up call-DAG ordering helpers for [`crate::inline_small`] (`Wave P3`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_zir::{ApplyTarget, FuncId, NodeKind, RegionId, ValueId, ZirModule};

use crate::inline_small::{CalleeEligibility, InlineSmallConfig};
use crate::inline_small_clone::{clone_sub_region_pub, push_child_regions};

#[derive(Default)]
struct CalleeCounts {
    nodes: usize,
    gammas: usize,
    thetas: usize,
    has_direct_calls: bool,
}

fn scan_callee_node(
    module: &ZirModule,
    kind: NodeKind,
    theta_depth: usize,
    counts: &mut CalleeCounts,
    work: &mut Vec<(RegionId, usize)>,
) -> bool {
    counts.nodes += 1;
    match kind {
        NodeKind::Const(_) | NodeKind::Prim(_) | NodeKind::LoadParam { .. } => true,
        NodeKind::Apply {
            target: ApplyTarget::Direct(_),
        } => {
            counts.has_direct_calls = true;
            true
        }
        NodeKind::Gamma { .. } => {
            counts.gammas += 1;
            let mut kids = Vec::new();
            push_child_regions(module, kind, &mut kids);
            for k in kids {
                work.push((k, theta_depth));
            }
            true
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            counts.gammas += 1;
            let mut kids = Vec::new();
            crate::inline_small_else::push_else_handle_regions(
                module,
                body,
                arms,
                default_arm,
                &mut kids,
            );
            for k in kids {
                work.push((k, theta_depth));
            }
            true
        }
        NodeKind::Theta { body } => {
            if theta_depth >= 1 {
                return false;
            }
            counts.thetas += 1;
            work.push((body, theta_depth + 1));
            true
        }
        NodeKind::Lambda { .. }
        | NodeKind::Apply {
            target: ApplyTarget::Indirect,
        }
        | NodeKind::ParBool { .. }
        | NodeKind::ParFork { .. }
        | NodeKind::DagSchedule { .. }
        | NodeKind::PortCall { .. }
        | NodeKind::Return => false,
    }
}

/// Classifies `fid` for small pure helper inlining, permitting at most
/// `cfg.max_theta_nodes` non-nested (`theta_depth <= 1`) `Theta` loops alongside
/// `Gamma`/`ElseHandle` control flow within `cfg.max_callee_nodes`.
pub(crate) fn classify_callee_theta_aware(
    module: &ZirModule,
    fid: FuncId,
    is_recursive: bool,
    is_special: bool,
    cfg: &InlineSmallConfig,
) -> CalleeEligibility {
    if is_recursive {
        return CalleeEligibility::Recursive;
    }
    if is_special {
        return CalleeEligibility::ImpureOrSpecial;
    }
    let Some(fdef) = module.funcs.get(fid) else {
        return CalleeEligibility::ImpureOrSpecial;
    };
    let mut work: Vec<(RegionId, usize)> = vec![(fdef.body, 0)];
    let mut counts = CalleeCounts::default();

    while let Some((rid, theta_depth)) = work.pop() {
        if let Some(reg) = module.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid)
                    && !scan_callee_node(module, node.kind, theta_depth, &mut counts, &mut work)
                {
                    return CalleeEligibility::ImpureOrSpecial;
                }
            }
        }
    }
    if counts.thetas > cfg.max_theta_nodes {
        return if cfg.max_theta_nodes == 0 {
            CalleeEligibility::ImpureOrSpecial
        } else {
            CalleeEligibility::TooLarge
        };
    }
    if counts.nodes > cfg.max_callee_nodes || counts.gammas > cfg.max_gamma_nodes {
        return CalleeEligibility::TooLarge;
    }
    CalleeEligibility::Eligible(counts.nodes, counts.has_direct_calls)
}

/// Deep-clones a `NodeKind::Theta { body }` into a fresh `RegionKind::ThetaBody`
/// region with fresh `RegionParam` values and remapped internal edges.
pub(crate) fn clone_theta_node(
    module: &mut ZirModule,
    body: RegionId,
    outer_map: &FastHashMap<ValueId, ValueId>,
) -> Option<NodeKind> {
    let new_body = clone_sub_region_pub(module, body, outer_map)?;
    Some(NodeKind::Theta { body: new_body })
}

/// Deterministic `O(V + E)` bottom-up topological order over direct-call graph `adj`.
pub(crate) fn compute_bottom_up_order(adj: &[Vec<usize>]) -> Vec<usize> {
    let n = adj.len();
    let mut state = vec![0u8; n];
    let mut order = Vec::with_capacity(n);
    let mut stack: Vec<(usize, usize)> = Vec::new();
    for start in 0..n {
        if state[start] != 0 {
            continue;
        }
        state[start] = 1;
        stack.push((start, 0));
        while let Some((u, ei)) = stack.last_mut() {
            let u = *u;
            if *ei < adj[u].len() {
                let v = adj[u][*ei];
                *ei += 1;
                if v < n && state[v] == 0 {
                    state[v] = 1;
                    stack.push((v, 0));
                }
            } else {
                stack.pop();
                state[u] = 2;
                order.push(u);
            }
        }
    }
    order
}

/// Collects regions in `body` with `Theta` depth, sorted deepest-first.
pub(crate) fn collect_func_regions_by_depth(
    module: &ZirModule,
    body: RegionId,
) -> Vec<(RegionId, usize)> {
    let mut out = Vec::new();
    let mut work = vec![(body, 0usize)];
    while let Some((rid, depth)) = work.pop() {
        out.push((rid, depth));
        if let Some(reg) = module.regions.get(rid) {
            let base_depth = depth + usize::from(reg.kind == zed_zir::RegionKind::ThetaBody);
            for &nid in &reg.nodes {
                if let Some(node) = module.nodes.get(nid) {
                    let mut kids = Vec::new();
                    push_child_regions(module, node.kind, &mut kids);
                    let next_depth =
                        base_depth + usize::from(matches!(node.kind, NodeKind::Theta { .. }));
                    for k in kids {
                        work.push((k, next_depth));
                    }
                }
            }
        }
    }
    out.sort_by_key(|&(_, depth)| std::cmp::Reverse(depth));
    out
}

struct ThetaSlotPlan {
    slot: usize,
    shape: crate::loop_record_sroa::AggShape,
    make_nid: zed_zir::NodeId,
    next_fields: Vec<ValueId>,
    field_facts: Vec<zed_zir::EdgeFact>,
    projs: Vec<(zed_zir::NodeId, ValueId, usize)>,
}

fn collect_theta_param_projs(
    module: &ZirModule,
    body_rid: RegionId,
    param_val: ValueId,
    shape: &crate::loop_record_sroa::AggShape,
) -> Option<Vec<(zed_zir::NodeId, ValueId, usize)>> {
    use crate::loop_record_sroa::AggShape;
    let (mut projs, mut stack) = (Vec::new(), vec![(body_rid, false)]);
    while let Some((rid, _)) = stack.pop() {
        let reg = module.regions.get(rid)?;
        if reg.results.contains(&param_val) {
            return None;
        }
        for &nid in &reg.nodes {
            let node = module.nodes.get(nid)?;
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            if ins.contains(&param_val) {
                if ins != [param_val] {
                    return None;
                }
                let fidx = match (shape, node.kind) {
                    (AggShape::Tuple(n), NodeKind::Prim(zed_zir::PrimOp::TupleGet(i)))
                        if (i as usize) < *n =>
                    {
                        i as usize
                    }
                    (AggShape::Record(ks), NodeKind::Prim(zed_zir::PrimOp::RecordGet(s))) => {
                        ks.iter().position(|&k| k == s)?
                    }
                    _ => return None,
                };
                let &[ov] = module.node_outputs(nid).unwrap_or(&[]) else {
                    return None;
                };
                projs.push((nid, ov, fidx));
            }
            crate::wave_o8_util::push_child_regions(module, node.kind, false, &mut stack);
        }
    }
    (!projs.is_empty()).then_some(projs)
}

fn analyze_theta_aggregates(
    module: &ZirModule,
    theta_nid: zed_zir::NodeId,
    body_rid: RegionId,
) -> Vec<ThetaSlotPlan> {
    use crate::loop_record_sroa::{
        MAX_RECORD_SROA_FIELDS, count_uses_in_subtree, repr_conflict, val_repr,
    };
    let (ins, outs) = (
        module.node_inputs(theta_nid).unwrap_or(&[]),
        module.node_outputs(theta_nid).unwrap_or(&[]),
    );
    let Some(breg) = module.regions.get(body_rid) else {
        return Vec::new();
    };
    if breg.params.len() != ins.len()
        || outs.len() != ins.len()
        || breg.results.len() != ins.len() + 1
        || crate::inline_leaf::body_has_load_param(module, body_rid)
    {
        return Vec::new();
    }
    let (mut total_slots, mut plans) = (breg.params.len(), Vec::new());
    for slot in 0..breg.params.len() {
        let (init_v, param_v, next_v) = (ins[slot], breg.params[slot], breg.results[slot + 1]);
        let Some(def) = module.values.get(next_v) else {
            continue;
        };
        let zed_zir::ValueOrigin::NodeOutput {
            node: make_nid,
            index: 0,
        } = def.origin
        else {
            continue;
        };
        if def.region != body_rid || count_uses_in_subtree(module, body_rid, next_v) != 1 {
            continue;
        }
        let Some((shape, next_fields)) = crate::inline_leaf::parse_agg_make(module, make_nid)
        else {
            continue;
        };
        if total_slots.saturating_sub(1) + next_fields.len() > MAX_RECORD_SROA_FIELDS {
            continue;
        }
        let Some(field_facts) = crate::inline_leaf::theta_field_facts(module, init_v, &shape)
        else {
            continue;
        };
        let Some(projs) = collect_theta_param_projs(module, body_rid, param_v, &shape) else {
            continue;
        };
        let bad = field_facts
            .iter()
            .zip(&next_fields)
            .any(|(ff, &nf)| repr_conflict(ff.value_repr(), val_repr(module, nf)))
            || projs.iter().any(|&(_, ov, fi)| {
                repr_conflict(field_facts[fi].value_repr(), val_repr(module, ov))
            });
        if !bad {
            total_slots = total_slots - 1 + next_fields.len();
            plans.push(ThetaSlotPlan {
                slot,
                shape,
                make_nid,
                next_fields,
                field_facts,
                projs,
            });
        }
    }
    plans
}

struct ThetaExpandAcc {
    new_ins: Vec<ValueId>,
    new_outs: Vec<ValueId>,
    new_params: Vec<ValueId>,
    new_results: Vec<ValueId>,
    pre: Vec<zed_zir::NodeId>,
    post: Vec<zed_zir::NodeId>,
    proj_map: FastHashMap<ValueId, ValueId>,
    dead: Vec<zed_zir::NodeId>,
}

fn expand_theta_slot(
    module: &mut ZirModule,
    ctx: (RegionId, zed_zir::NodeId, RegionId, zed_span::Span),
    old_io: (ValueId, ValueId, ValueId),
    p: ThetaSlotPlan,
    acc: &mut ThetaExpandAcc,
    report: &mut crate::loop_record_sroa::LoopRecordSroaReport,
) {
    use crate::inline_small_else::{emit_sroa_node, emit_theta_recon};
    use crate::loop_record_sroa::{AggShape, set_edge_fact};
    let (parent_rid, theta_nid, body_rid, span) = ctx;
    let (old_in, old_out, old_param) = old_io;
    let (mut sp, mut se) = (
        Vec::with_capacity(p.field_facts.len()),
        Vec::with_capacity(p.field_facts.len()),
    );
    for (fi, fact) in p.field_facts.iter().enumerate() {
        let op = match &p.shape {
            AggShape::Tuple(_) => zed_zir::PrimOp::TupleGet(u32::try_from(fi).unwrap_or(u32::MAX)),
            AggShape::Record(ks) => zed_zir::PrimOp::RecordGet(ks[fi]),
        };
        let (pn, pv) = emit_sroa_node(
            module,
            parent_rid,
            NodeKind::Prim(op),
            &[old_in],
            fact.clone(),
            span,
        );
        acc.pre.push(pn);
        acc.new_ins.push(pv);
        let bv = if fi == 0 {
            set_edge_fact(module, old_param, fact.clone());
            old_param
        } else {
            let orig = zed_zir::ValueOrigin::RegionParam {
                region: body_rid,
                index: 0,
            };
            crate::wave_o8_util::alloc_value(module, body_rid, orig, fact.clone())
        };
        let orig_o = zed_zir::ValueOrigin::NodeOutput {
            node: theta_nid,
            index: 0,
        };
        let ev = crate::wave_o8_util::alloc_value(module, parent_rid, orig_o, fact.clone());
        sp.push(bv);
        se.push(ev);
        acc.new_params.push(bv);
        acc.new_outs.push(ev);
    }
    for (pnid, ov, fi) in p.projs {
        acc.proj_map.insert(ov, sp[fi]);
        acc.dead.push(pnid);
        report.record_gets_folded += 1;
    }
    acc.new_results.extend(p.next_fields);
    acc.dead.push(p.make_nid);
    report.record_makes_eliminated += 1;
    emit_theta_recon(
        module,
        parent_rid,
        &p.shape,
        se,
        old_out,
        span,
        &mut acc.post,
    );
}

/// Unpacks one level of loop-carried `RecordMake`/`TupleMake` on `theta_nid`.
pub(crate) fn sroa_theta_aggregates(
    module: &mut ZirModule,
    parent_rid: RegionId,
    theta_nid: zed_zir::NodeId,
    body_rid: RegionId,
    unit_cid: &mut Option<zed_zir::ConstId>,
    report: &mut crate::loop_record_sroa::LoopRecordSroaReport,
) {
    use crate::inline_small_else::{ThetaCommit, commit_theta_sroa};
    let plans = analyze_theta_aggregates(module, theta_nid, body_rid);
    if plans.is_empty() {
        return;
    }
    let span = module
        .node_span(theta_nid)
        .unwrap_or_else(zed_span::Span::synthetic);
    let old_ins = module.node_inputs(theta_nid).unwrap_or(&[]).to_vec();
    let old_outs = module.node_outputs(theta_nid).unwrap_or(&[]).to_vec();
    let Some((old_params, old_results)) = module
        .regions
        .get(body_rid)
        .map(|r| (r.params.clone(), r.results.clone()))
    else {
        return;
    };
    let mut by_slot: FastHashMap<usize, ThetaSlotPlan> =
        plans.into_iter().map(|p| (p.slot, p)).collect();
    let mut acc = ThetaExpandAcc {
        new_ins: Vec::new(),
        new_outs: Vec::new(),
        new_params: Vec::new(),
        new_results: vec![old_results[0]],
        pre: Vec::new(),
        post: Vec::new(),
        proj_map: FastHashMap::default(),
        dead: Vec::new(),
    };
    for slot in 0..old_params.len() {
        if let Some(p) = by_slot.remove(&slot) {
            let io = (old_ins[slot], old_outs[slot], old_params[slot]);
            expand_theta_slot(
                module,
                (parent_rid, theta_nid, body_rid, span),
                io,
                p,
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
    commit_theta_sroa(
        module,
        ThetaCommit {
            parent_rid,
            theta_nid,
            body_rid,
            new_ins: &acc.new_ins,
            new_outs: &acc.new_outs,
            new_params: acc.new_params,
            new_results: acc.new_results,
            pre_nodes: &acc.pre,
            post_nodes: &acc.post,
            proj_map: &acc.proj_map,
            dead_nodes: &acc.dead,
        },
        unit_cid,
    );
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn theta_helpers_handle_oob_func_and_region_cleanly() {
        let mut m = ZirModule::new();
        let cfg = InlineSmallConfig::default();
        assert_eq!(
            classify_callee_theta_aware(&m, FuncId(99), false, false, &cfg),
            CalleeEligibility::ImpureOrSpecial
        );
        let vm = FastHashMap::default();
        assert!(
            clone_theta_node(&mut m, RegionId(99), &vm).is_none()
                && analyze_theta_aggregates(&m, zed_zir::NodeId(99), RegionId(99)).is_empty()
        );
    }
}
