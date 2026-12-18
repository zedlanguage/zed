//! Verified reference-vs-optimized parity helpers and pure-`Gamma`-bridged
//! Perceus reuse-token pairing for [`super::optimize_reuse`].

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_ds::{DenseMap, DiGraphBuilder, Id, NodeId as DsNodeId, tarjan_scc};
use zed_intern::Interner;
use zed_zir::{
    AliasClass, ApplyTarget, ClosureAllocMode, FuncId, IdSpan, ModuleRcPlan, NodeId, NodeKind,
    PrimOp, RcOp, RegionId, RegionKind, ReuseDispatchKind, ReuseLayout, ReuseLoopPlan, ReuseScope,
    ReuseSitePlan, ValueHoleEvalResult, ValueHoleEvalStats, ValueHoleNode, ValueHoleProgram,
    ValueId, ZirModule, ZirType, alloc_layout, analyze_liveness, eval_trmc_reference,
    eval_trmc_value_hole, infer_value_layouts,
};

use super::{ReuseOptConfig, ReuseOptError, ReuseOptResult, optimize_reuse, verify_reuse_opt_cert};
use crate::hoist::is_fallible_kind;

/// Structured before-vs-after execution and memory parity report.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReuseParityReport {
    /// Reference (unoptimized recursive) execution metrics.
    pub ref_stats: ValueHoleEvalStats,
    /// Optimized (Value-Hole TRMC + unique reuse + `REFCOUNT_FRAME`) execution metrics.
    pub opt_stats: ValueHoleEvalStats,
    /// Number of input elements processed.
    pub input_len: usize,
    /// `true` when the program exited via early failure atom abort.
    pub aborted_with_atom: bool,
}

/// Runs reference unoptimized evaluation against optimized Value-Hole TRMC +
/// Perceus unique reuse + `REFCOUNT_FRAME` evaluation.
pub fn verify_value_hole_parity(
    input: &[i64],
    prog: ValueHoleProgram,
) -> Result<ReuseParityReport, ReuseOptError> {
    let ref_res = eval_trmc_reference(input, prog);
    let rc = if prog.input_unique { 1 } else { 2 };
    let len = input.len();
    let mut cells: Vec<ValueHoleNode> = input
        .iter()
        .enumerate()
        .map(|(i, &head)| ValueHoleNode {
            head,
            tail: (i + 1 < len).then_some(i + 1),
            rc,
        })
        .collect();
    let head = (!input.is_empty()).then_some(0usize);
    let opt_res = eval_trmc_value_hole(&mut cells, head, prog);
    check_value_hole_outcomes(len, prog, &ref_res, &opt_res)
}

pub(super) fn check_value_hole_outcomes(
    input_len: usize,
    prog: ValueHoleProgram,
    ref_res: &ValueHoleEvalResult,
    opt_res: &ValueHoleEvalResult,
) -> Result<ReuseParityReport, ReuseOptError> {
    let fail = |reason| Err(ReuseOptError::ParityMismatch { reason });
    if ref_res.outcome != opt_res.outcome {
        return fail("reference and Value-Hole TRMC outputs diverged");
    }
    if opt_res.stats.max_stack_depth != 1 {
        return fail("Value-Hole TRMC did not execute in O(1) stack depth");
    }
    if ref_res.stats.live_objects != 0 || opt_res.stats.live_objects != 0 {
        return fail("non-zero live_objects after teardown (memory leak)");
    }
    if !opt_res.stats.frame_sentinel_verified {
        return fail("REFCOUNT_FRAME sentinel invariant check failed");
    }
    if prog.input_unique && opt_res.stats.heap_cell_allocs != 0 {
        return fail("unique input reuse loop performed unexpected steady-state heap allocations");
    }
    if prog.frame_callable_step && opt_res.stats.closure_heap_allocs != 0 {
        return fail("FrameCallable step closure performed unexpected heap allocation");
    }
    if opt_res.stats.heap_cell_allocs > ref_res.stats.heap_cell_allocs && ref_res.outcome.is_ok() {
        return fail("optimized path allocated more heap cells than reference path");
    }
    Ok(ReuseParityReport {
        ref_stats: ref_res.stats,
        opt_stats: opt_res.stats,
        input_len,
        aborted_with_atom: ref_res.outcome.is_err(),
    })
}

/// Runs [`optimize_reuse`] and independently verifies the emitted [`super::ReuseOptCert`].
pub fn verify_reuse_module_invariants(
    module: &ZirModule,
    interner: &Interner,
    config: &ReuseOptConfig,
) -> Result<ReuseOptResult, ReuseOptError> {
    let res = optimize_reuse(module, interner, config)?;
    verify_reuse_opt_cert(
        module,
        &res.module,
        &res.rc_plan,
        &res.plan,
        &res.cert,
        interner,
    )?;
    Ok(res)
}

#[derive(Clone, Copy)]
enum DropLoc {
    Entry(usize),
    Post(NodeId, usize),
}

/// `O(V + E)` second-stage Perceus reuse-token pairing pass recovering same-size /
/// same-layout allocations across pure, total `Gamma` nodes in `Theta`/`Gamma`/func regions.
pub(super) fn strengthen_pure_gamma_reuses(
    module: &ZirModule,
    rc_plan: &mut ModuleRcPlan,
    plan: &mut ReuseLoopPlan,
) -> Result<bool, ReuseOptError> {
    let liveness = analyze_liveness(module)?;
    let layouts = infer_value_layouts(module, &liveness);
    let scopes = compute_scopes(module);
    let mut frame_vals = vec![false; module.values.len()];
    for cs in &plan.closure_sites {
        if cs.alloc_mode == ClosureAllocMode::FrameCallable
            && let Some(s) = frame_vals.get_mut(cs.lambda_value.index())
        {
            *s = true;
        }
    }
    let mut added = false;
    for &rid in &liveness.region_postorder {
        if region_has_restitution(rc_plan, rid) {
            continue;
        }
        let scope = scopes
            .get(rid.index())
            .copied()
            .unwrap_or(ReuseScope::AcyclicRegion);
        added |= pair_region(module, rid, scope, &layouts, &frame_vals, rc_plan, plan);
    }
    Ok(added)
}

#[derive(Clone, Copy)]
struct PoolEntry {
    value: ValueId,
    layout: ReuseLayout,
    loc: DropLoc,
    holds_children: bool,
    dismantled: bool,
}

fn pair_region(
    module: &ZirModule,
    rid: RegionId,
    scope: ReuseScope,
    layouts: &DenseMap<ValueId, Option<ReuseLayout>>,
    frame_vals: &[bool],
    rc_plan: &mut ModuleRcPlan,
    plan: &mut ReuseLoopPlan,
) -> bool {
    let Some(order) = rc_plan.regions.get(rid).map(|r| r.node_order.clone()) else {
        return false;
    };
    let mut pool: Vec<PoolEntry> = Vec::new();
    let (mut rem_entry, mut rem_post, mut added) =
        (Vec::new(), BTreeMap::<NodeId, Vec<usize>>::new(), false);
    for (idx, &op) in rc_plan
        .regions
        .get(rid)
        .map_or(&[][..], |r| r.entry_ops.as_slice())
        .iter()
        .enumerate()
    {
        push_cand(
            op,
            DropLoc::Entry(idx),
            rid,
            layouts,
            frame_vals,
            rc_plan,
            &mut pool,
        );
    }
    for &nid in &order {
        let Some(node) = module.nodes.get(nid) else {
            continue;
        };
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        if let Some(t_lay) = alloc_layout(module, nid)
            && rc_plan
                .node(nid)
                .is_some_and(|n| !n.pre.iter().any(|op| matches!(op, RcOp::TryReuse { .. })))
            && out_needs_rc(module, nid)
            && let Some(pos) = pool
                .iter()
                .rposition(|e| e.layout.is_compatible(t_lay) && !ins.contains(&e.value))
        {
            let entry = pool.swap_remove(pos);
            if let Some(nops) = rc_plan.node_ops.get_mut(nid) {
                nops.pre.push(RcOp::TryReuse {
                    from: entry.value,
                    target_node: nid,
                });
            }
            match entry.loc {
                DropLoc::Entry(i) => rem_entry.push(i),
                DropLoc::Post(sn, i) => rem_post.entry(sn).or_default().push(i),
            }
            record_site(plan, rid, entry, nid, t_lay, scope);
            added = true;
        }
        update_pool(module, node.kind, ins, &mut pool);
        if let Some(nops) = rc_plan.node(nid) {
            for (idx, &op) in nops.post.iter().enumerate() {
                push_cand(
                    op,
                    DropLoc::Post(nid, idx),
                    rid,
                    layouts,
                    frame_vals,
                    rc_plan,
                    &mut pool,
                );
            }
        }
    }
    if added {
        if let Some(rp) = rc_plan.regions.get_mut(rid) {
            remove_sorted(&mut rp.entry_ops, &mut rem_entry);
        }
        for (sn, mut idxs) in rem_post {
            if let Some(nops) = rc_plan.node_ops.get_mut(sn) {
                remove_sorted(&mut nops.post, &mut idxs);
            }
        }
    }
    added
}

fn push_cand(
    op: RcOp,
    loc: DropLoc,
    rid: RegionId,
    layouts: &DenseMap<ValueId, Option<ReuseLayout>>,
    frame_vals: &[bool],
    rc_plan: &ModuleRcPlan,
    pool: &mut Vec<PoolEntry>,
) {
    let (v, holds_children, dismantled) = match op {
        RcOp::Drop(v) => (v, true, false),
        RcOp::DropResidual {
            agg,
            remaining_mask,
        } => {
            let unique = rc_plan.alias(agg) == AliasClass::Unique;
            (agg, remaining_mask != 0 || !unique, true)
        }
        _ => return,
    };
    if matches!(rc_plan.alias(v), AliasClass::Shared | AliasClass::Borrowed)
        || frame_vals.get(v.index()).copied().unwrap_or(false)
        || rc_plan.callee_restitute.is_restitutable_value(rid, v)
    {
        return;
    }
    if let Some(layout) = layouts.get(v).copied().flatten() {
        pool.push(PoolEntry {
            value: v,
            layout,
            loc,
            holds_children,
            dismantled,
        });
    }
}

const fn is_cow_mutator_prim(op: PrimOp) -> bool {
    matches!(
        op,
        PrimOp::ArrayPush
            | PrimOp::ArrayPop
            | PrimOp::ArraySet
            | PrimOp::ArrayConcat
            | PrimOp::MapSet
            | PrimOp::MapRemove
            | PrimOp::SetInsert
            | PrimOp::SetRemove
            | PrimOp::RecordWith(_)
            | PrimOp::SeqConcat
            | PrimOp::BytesConcat
            | PrimOp::StoreOp
    )
}

fn update_pool(module: &ZirModule, kind: NodeKind, ins: &[ValueId], pool: &mut Vec<PoolEntry>) {
    match kind {
        NodeKind::Gamma { branches } if is_pure_total_gamma(module, branches) => {
            pool.retain(|e| !ins.contains(&e.value));
        }
        NodeKind::Const(_) | NodeKind::LoadParam { .. } | NodeKind::Return => {}
        NodeKind::Prim(op) if !is_cow_mutator_prim(op) => {}
        NodeKind::Prim(_) => pool.retain(|e| !e.holds_children),
        _ => pool.clear(),
    }
}

fn is_pure_total_gamma(module: &ZirModule, branches: IdSpan) -> bool {
    let pure_node = |n: &zed_zir::Node| {
        matches!(
            n.kind,
            NodeKind::Const(_) | NodeKind::LoadParam { .. } | NodeKind::Return
        ) || matches!(
            n.kind,
            NodeKind::Prim(op) if !is_fallible_kind(n.kind) && !is_cow_mutator_prim(op)
        )
    };
    module.gamma_branches(branches).is_some_and(|brs| {
        brs.iter().all(|&rid| {
            module.regions.get(rid).is_some_and(|r| {
                r.nodes
                    .iter()
                    .all(|&nid| module.nodes.get(nid).is_some_and(pure_node))
            })
        })
    })
}

fn region_has_restitution(rc_plan: &ModuleRcPlan, rid: RegionId) -> bool {
    rc_plan.regions.get(rid).is_some_and(|rp| {
        rp.node_order.iter().any(|&nid| {
            rc_plan.restituted_calls.contains_key(&nid)
                || rc_plan
                    .node(nid)
                    .is_some_and(|n| n.post.iter().any(|op| matches!(op, RcOp::Restitute { .. })))
        })
    })
}

fn out_needs_rc(module: &ZirModule, nid: NodeId) -> bool {
    module
        .node_outputs(nid)
        .and_then(|o| o.first().copied())
        .is_some_and(|out| {
            !matches!(
                module.edge_fact(out).map(|f| &f.ty),
                Some(ZirType::Bool | ZirType::F64 | ZirType::F32 | ZirType::Unit)
            )
        })
}

fn record_site(
    plan: &mut ReuseLoopPlan,
    region: RegionId,
    entry: PoolEntry,
    target_node: NodeId,
    target_layout: ReuseLayout,
    scope: ReuseScope,
) {
    plan.reuse_sites.push(ReuseSitePlan {
        region,
        from: entry.value,
        target_node,
        from_layout: entry.layout,
        target_layout,
        size_class: entry.layout.size_class(),
        scope,
        dispatch: ReuseDispatchKind::DynamicCheckRcOne,
        composes_with_dismantle: entry.dismantled,
        respects_restitution: false,
    });
    plan.stats.total_reuse_sites += 1;
    plan.stats.dynamic_rc_reuses += 1;
    plan.stats.dismantle_composed_reuses += usize::from(entry.dismantled);
    match scope {
        ReuseScope::ThetaLoop => plan.stats.theta_loop_reuses += 1,
        ReuseScope::RecursiveFunc => plan.stats.recursive_func_reuses += 1,
        ReuseScope::AcyclicRegion => {}
    }
}

fn remove_sorted(ops: &mut Vec<RcOp>, idxs: &mut [usize]) {
    idxs.sort_unstable();
    let mut prev = None;
    for &i in idxs.iter().rev() {
        if prev != Some(i) && i < ops.len() {
            ops.remove(i);
            prev = Some(i);
        }
    }
}

fn compute_scopes(module: &ZirModule) -> Vec<ReuseScope> {
    let (r_len, f_len) = (module.regions.len(), module.funcs.len());
    let (mut owner, mut in_theta) = (vec![None; r_len], vec![false; r_len]);
    let mut stack: Vec<_> = module
        .funcs
        .iter_enumerated()
        .map(|(fid, f)| (f.body, fid, false))
        .collect();
    while let Some((rid, fid, th)) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        if owner[rid.index()].is_some() {
            continue;
        }
        let is_th = th || reg.kind == RegionKind::ThetaBody;
        owner[rid.index()] = Some(fid);
        in_theta[rid.index()] = is_th;
        for &nid in &reg.nodes {
            if let Some(n) = module.nodes.get(nid) {
                push_children(module, n.kind, fid, is_th, &mut stack);
            }
        }
    }
    let mut cg_b = DiGraphBuilder::with_nodes(f_len);
    for (_, n) in module.nodes.iter_enumerated() {
        if let NodeKind::Apply {
            target: ApplyTarget::Direct(c),
        } = n.kind
            && let Some(caller) = owner.get(n.region.index()).copied().flatten()
            && c.index() < f_len
        {
            cg_b.add_edge(DsNodeId(caller.0), DsNodeId(c.0));
        }
    }
    let cg = cg_b.build();
    let mut rec = vec![false; f_len];
    for comp in &tarjan_scc(&cg).components {
        if comp.len() > 1 || comp.first().is_some_and(|&u| cg.successors(u).contains(&u)) {
            comp.iter().for_each(|&u| rec[u.index()] = true);
        }
    }
    (0..r_len)
        .map(|i| {
            if in_theta[i] {
                ReuseScope::ThetaLoop
            } else if owner[i].is_some_and(|f| rec[f.index()]) {
                ReuseScope::RecursiveFunc
            } else {
                ReuseScope::AcyclicRegion
            }
        })
        .collect()
}

fn push_children(
    module: &ZirModule,
    kind: NodeKind,
    fid: FuncId,
    th: bool,
    stack: &mut Vec<(RegionId, FuncId, bool)>,
) {
    match kind {
        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push((body, fid, th)),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => {
            stack.extend(
                module
                    .gamma_branches(branches)
                    .unwrap_or(&[])
                    .iter()
                    .map(|&b| (b, fid, th)),
            );
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            stack.push((body, fid, th));
            stack.extend(
                module
                    .else_arms(arms)
                    .unwrap_or(&[])
                    .iter()
                    .map(|a| (a.handler, fid, th)),
            );
            if let Some(d) = default_arm {
                stack.push((d, fid, th));
            }
        }
        _ => {}
    }
}
