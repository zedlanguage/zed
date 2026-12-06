//! Bottom-up call detection and `O(V + E)` forward `BoxedWord` taint analysis
//! for runtime failure-atom propagation across ZIR regions and functions.

use zed_ds::Id;
use zed_zir::{
    ApplyTarget, FuncId, ModuleRcPlan, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule,
    ZirType,
};

pub(crate) use crate::proof_fold::compute_region_has_calls;
use crate::proof_fold::domain_fits_signed_i64;
use crate::ssa_restitute::collect_needed_restitute_funcs;
use crate::tail_call::{analyze_func_tail_calls_unopt, region_has_non_tail_calls_unopt};

/// Result of module-wide call detection and failure-atom boxing analysis.
pub(crate) struct TaintAnalysis {
    /// Indexed by `ValueId::index()`: `true` when the value must remain `BoxedWord`.
    pub forced_boxed: Vec<bool>,
    /// Indexed by `RegionId::index()`: `true` when the region executes any `Apply`.
    pub region_has_calls: Vec<bool>,
}

#[derive(Clone, Copy)]
enum RegionParent {
    Func(FuncId),
    GammaBranch(NodeId),
    ThetaBody(NodeId),
    ElseBody { node: NodeId, has_default: bool },
    ElseHandler(NodeId),
}

struct ConsumerGraph {
    direct_calls: Vec<Vec<NodeId>>,
    input_uses: Vec<Vec<(NodeId, u32)>>,
    region_parent: Vec<Option<RegionParent>>,
    value_res_sites: Vec<Vec<(RegionId, usize)>>,
    param_loads: Vec<Vec<ValueId>>,
}

fn compute_func_needs_stack_guard(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    region_calls: &[bool],
) -> Vec<bool> {
    let rest_funcs = collect_needed_restitute_funcs(module, rc_plan);
    let mut guarded = vec![false; module.funcs.len()];
    for (fid, fdef) in module.funcs.iter_enumerated() {
        let has_any = region_calls.get(fdef.body.index()).copied().unwrap_or(true);
        if !has_any {
            continue;
        }
        if rest_funcs.contains(&fid) {
            guarded[fid.index()] = true;
            continue;
        }
        let tail_plan = analyze_func_tail_calls_unopt(module, rc_plan, fid, fdef.body);
        guarded[fid.index()] = region_has_non_tail_calls_unopt(module, fdef.body, &tail_plan);
    }
    guarded
}

fn set_parent(parents: &mut [Option<RegionParent>], rid: RegionId, parent: RegionParent) {
    if let Some(slot) = parents.get_mut(rid.index()) {
        *slot = Some(parent);
    }
}

fn push_adj<T>(table: &mut [Vec<T>], idx: usize, item: T) {
    if let Some(list) = table.get_mut(idx) {
        list.push(item);
    }
}

fn build_consumer_graph(module: &ZirModule) -> ConsumerGraph {
    let mut direct_calls = vec![Vec::new(); module.funcs.len()];
    let mut input_uses = vec![Vec::new(); module.values.len()];
    let mut region_parent = vec![None; module.regions.len()];
    let mut value_res_sites = vec![Vec::new(); module.values.len()];
    let mut param_loads = vec![Vec::new(); module.values.len()];

    for (fid, fdef) in module.funcs.iter_enumerated() {
        set_parent(&mut region_parent, fdef.body, RegionParent::Func(fid));
    }
    for (rid, reg) in module.regions.iter_enumerated() {
        for (slot, &rvid) in reg.results.iter().enumerate() {
            push_adj(&mut value_res_sites, rvid.index(), (rid, slot));
        }
    }
    for (nid, node) in module.nodes.iter_enumerated() {
        record_node_edges(
            module,
            (nid, node.region, node.kind),
            &mut direct_calls,
            &mut input_uses,
            &mut region_parent,
            &mut param_loads,
        );
    }
    ConsumerGraph {
        direct_calls,
        input_uses,
        region_parent,
        value_res_sites,
        param_loads,
    }
}

fn record_node_edges(
    module: &ZirModule,
    (nid, rid, kind): (NodeId, RegionId, NodeKind),
    direct_calls: &mut [Vec<NodeId>],
    input_uses: &mut [Vec<(NodeId, u32)>],
    region_parent: &mut [Option<RegionParent>],
    param_loads: &mut [Vec<ValueId>],
) {
    for (slot, &inp) in module.node_inputs(nid).unwrap_or(&[]).iter().enumerate() {
        if let Ok(slot_u32) = u32::try_from(slot) {
            push_adj(input_uses, inp.index(), (nid, slot_u32));
        }
    }
    match kind {
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => push_adj(direct_calls, fid.index(), nid),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                set_parent(region_parent, br, RegionParent::GammaBranch(nid));
            }
        }
        NodeKind::DagSchedule { .. } => {
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            let outs = module.node_outputs(nid).unwrap_or(&[]);
            zed_zir::for_each_par_node_dataflow_edge(module, kind, ins, outs, |src, dst| {
                push_adj(param_loads, src.index(), dst);
            });
        }
        NodeKind::Theta { body } => set_parent(region_parent, body, RegionParent::ThetaBody(nid)),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            set_parent(
                region_parent,
                body,
                RegionParent::ElseBody {
                    node: nid,
                    has_default: default_arm.is_some(),
                },
            );
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                set_parent(region_parent, arm.handler, RegionParent::ElseHandler(nid));
            }
            if let Some(def) = default_arm {
                set_parent(region_parent, def, RegionParent::ElseHandler(nid));
            }
        }
        NodeKind::LoadParam { index } => {
            if let Some(&pvid) = module
                .regions
                .get(rid)
                .and_then(|r| r.params.get(index as usize))
                && let Some(outs) = module.node_outputs(nid)
            {
                for &o in outs {
                    push_adj(param_loads, pvid.index(), o);
                }
            }
        }
        _ => {}
    }
}

#[inline]
fn mark(vid: ValueId, boxed: &mut [bool], work: &mut Vec<ValueId>) {
    if let Some(slot) = boxed.get_mut(vid.index())
        && !*slot
    {
        *slot = true;
        work.push(vid);
    }
}

fn mark_slice(vids: &[ValueId], boxed: &mut [bool], work: &mut Vec<ValueId>) {
    for &v in vids {
        mark(v, boxed, work);
    }
}

fn seed_tainted_values(
    module: &ZirModule,
    region_calls: &[bool],
    func_guarded: &[bool],
    boxed: &mut [bool],
    work: &mut Vec<ValueId>,
) {
    for (fid, fdef) in module.funcs.iter_enumerated() {
        if let Some(reg) = module.regions.get(fdef.body) {
            if func_guarded[fid.index()] {
                mark_slice(&reg.results, boxed, work);
            } else {
                for &rvid in &reg.results {
                    if is_atom_union(module, rvid) {
                        mark(rvid, boxed, work);
                    }
                }
            }
            for &pvid in &reg.params {
                if is_untyped_any(module, pvid) {
                    mark(pvid, boxed, work);
                }
            }
        }
    }
    seed_tainted_nodes(module, region_calls, func_guarded, boxed, work);
}

fn seed_tainted_nodes(
    module: &ZirModule,
    region_calls: &[bool],
    func_guarded: &[bool],
    boxed: &mut [bool],
    work: &mut Vec<ValueId>,
) {
    for (nid, node) in module.nodes.iter_enumerated() {
        match node.kind {
            NodeKind::Lambda {
                body, param_count, ..
            } => {
                if let Some(reg) = module.regions.get(body) {
                    if region_calls.get(body.index()).copied().unwrap_or(true) {
                        mark_slice(&reg.results, boxed, work);
                    }
                    for &pvid in reg.params.iter().take(param_count as usize) {
                        if is_untyped_any(module, pvid) {
                            mark(pvid, boxed, work);
                        }
                    }
                }
            }
            NodeKind::Apply {
                target: ApplyTarget::Indirect,
            }
            | NodeKind::ParBool {
                full_scan: false, ..
            }
            | NodeKind::ParFork { .. } => {
                mark_slice(module.node_outputs(nid).unwrap_or(&[]), boxed, work)
            }
            NodeKind::DagSchedule { chunks, .. } => {
                mark_slice(module.node_outputs(nid).unwrap_or(&[]), boxed, work);
                crate::par_fork::for_each_tainted_dag_result(module, chunks, |v| {
                    mark(v, boxed, work);
                });
            }
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            } if func_guarded.get(fid.index()).copied().unwrap_or(true) => {
                mark_slice(module.node_outputs(nid).unwrap_or(&[]), boxed, work);
            }
            NodeKind::PortCall { .. } => {
                for &ovid in module.node_outputs(nid).unwrap_or(&[]) {
                    if !module
                        .edge_fact(ovid)
                        .is_some_and(|f| matches!(f.ty, ZirType::State(_)))
                    {
                        mark(ovid, boxed, work);
                    }
                }
            }
            NodeKind::Gamma { .. } => {
                if let Some(&sel) = module.node_inputs(nid).and_then(|i| i.first())
                    && !is_static_gamma_selector(module, sel)
                {
                    mark_slice(module.node_outputs(nid).unwrap_or(&[]), boxed, work);
                }
            }
            NodeKind::Theta { body } => {
                let cond_is_bool = module
                    .regions
                    .get(body)
                    .and_then(|r| r.results.first())
                    .is_some_and(|&c| is_static_bool(module, c));
                if !cond_is_bool {
                    mark_slice(module.node_outputs(nid).unwrap_or(&[]), boxed, work);
                }
            }
            _ => {}
        }
    }
}

fn is_untyped_any(module: &ZirModule, vid: ValueId) -> bool {
    module
        .edge_fact(vid)
        .is_none_or(|f| matches!(f.ty, ZirType::Unknown))
}

fn is_atom_union(module: &ZirModule, vid: ValueId) -> bool {
    module.edge_fact(vid).is_some_and(|f| {
        matches!(
            &f.ty,
            ZirType::Union(arms) if arms.iter().any(|t| matches!(t, ZirType::Atom(_)))
        )
    })
}

fn is_static_bool(module: &ZirModule, vid: ValueId) -> bool {
    module
        .edge_fact(vid)
        .is_some_and(|f| !f.needs_rc() && f.ty == ZirType::Bool)
}

fn is_static_gamma_selector(module: &ZirModule, vid: ValueId) -> bool {
    module.edge_fact(vid).is_some_and(|f| {
        !f.needs_rc()
            && (f.ty == ZirType::Bool
                || (f.ty == ZirType::Int && f.domain.as_ref().is_some_and(domain_fits_signed_i64)))
    })
}

#[inline]
fn mark_region_param(
    module: &ZirModule,
    rid: RegionId,
    idx: usize,
    boxed: &mut [bool],
    work: &mut Vec<ValueId>,
) {
    if let Some(&pvid) = module.regions.get(rid).and_then(|r| r.params.get(idx)) {
        mark(pvid, boxed, work);
    }
}

fn propagate_region_result(
    module: &ZirModule,
    graph: &ConsumerGraph,
    rid: RegionId,
    slot: usize,
    boxed: &mut [bool],
    work: &mut Vec<ValueId>,
) {
    match graph.region_parent.get(rid.index()).copied().flatten() {
        Some(RegionParent::Func(fid)) => {
            for &cnid in &graph.direct_calls[fid.index()] {
                if let Some(&out) = module.node_outputs(cnid).and_then(|o| o.get(slot)) {
                    mark(out, boxed, work);
                }
            }
        }
        Some(RegionParent::GammaBranch(gnid) | RegionParent::ElseHandler(gnid)) => {
            if let Some(&out) = module.node_outputs(gnid).and_then(|o| o.get(slot)) {
                mark(out, boxed, work);
            }
        }
        Some(RegionParent::ElseBody {
            node: enid,
            has_default,
        }) => {
            if (slot > 0 || !has_default)
                && let Some(&out) = module.node_outputs(enid).and_then(|o| o.get(slot))
            {
                mark(out, boxed, work);
            }
            if slot == 0
                && let Some(NodeKind::ElseHandle {
                    default_arm: Some(def),
                    ..
                }) = module.nodes.get(enid).map(|n| n.kind)
            {
                mark_region_param(module, def, 0, boxed, work);
            }
        }
        Some(RegionParent::ThetaBody(tnid)) => {
            let outs = module.node_outputs(tnid).unwrap_or(&[]);
            if slot == 0 {
                mark_slice(outs, boxed, work);
            } else {
                let pslot = slot - 1;
                mark_region_param(module, rid, pslot, boxed, work);
                if let Some(&out) = outs.get(pslot) {
                    mark(out, boxed, work);
                }
            }
        }
        None => {}
    }
}

fn propagate_node_consumer(
    module: &ZirModule,
    nid: NodeId,
    input_slot: u32,
    boxed: &mut [bool],
    work: &mut Vec<ValueId>,
) {
    let Some(node) = module.nodes.get(nid) else {
        return;
    };
    let slot = input_slot as usize;
    let outputs = module.node_outputs(nid).unwrap_or(&[]);
    match node.kind {
        NodeKind::Prim(op) => {
            if !matches!(
                op,
                PrimOp::Eq | PrimOp::Ne | PrimOp::AtomIs(_) | PrimOp::IsAnyAtom
            ) {
                mark_slice(outputs, boxed, work);
            }
        }
        NodeKind::Gamma { branches } => {
            if slot == 0 {
                mark_slice(outputs, boxed, work);
            } else {
                let param_idx = slot - 1;
                for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                    mark_region_param(module, br, param_idx, boxed, work);
                }
            }
        }
        NodeKind::ParBool { branches, .. } | NodeKind::ParFork { branches, .. } => {
            let guarded = matches!(
                node.kind,
                NodeKind::ParFork {
                    fork_mode: zed_zir::ForkMode::Guarded,
                    ..
                }
            );
            if !guarded || slot > 0 {
                let param_idx = slot - usize::from(guarded);
                for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                    mark_region_param(module, br, param_idx, boxed, work);
                }
            }
        }
        NodeKind::Theta { body } => mark_region_param(module, body, slot, boxed, work),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            mark_region_param(module, body, slot, boxed, work);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                mark_region_param(module, arm.handler, slot + 1, boxed, work);
            }
            if let Some(def) = default_arm {
                mark_region_param(module, def, slot + 1, boxed, work);
            }
        }
        NodeKind::Lambda {
            body, param_count, ..
        } => mark_region_param(module, body, param_count as usize + slot, boxed, work),
        NodeKind::Apply {
            target: ApplyTarget::Direct(callee_fid),
        } => {
            if let Some(fdef) = module.funcs.get(callee_fid) {
                mark_region_param(module, fdef.body, slot, boxed, work);
            }
        }
        _ => {}
    }
}

/// Runs bottom-up call detection and forward monotone worklist propagation in
/// `O(V + E)` time to determine every value that must remain `BoxedWord`.
pub(crate) fn analyze_taint_and_calls(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    order: &[RegionId],
) -> TaintAnalysis {
    let region_has_calls = compute_region_has_calls(module, order);
    let func_guarded = compute_func_needs_stack_guard(module, rc_plan, &region_has_calls);
    let graph = build_consumer_graph(module);
    let mut forced_boxed = vec![false; module.values.len()];
    let mut work = Vec::new();

    seed_tainted_values(
        module,
        &region_has_calls,
        &func_guarded,
        &mut forced_boxed,
        &mut work,
    );
    while let Some(v) = work.pop() {
        let vi = v.index();
        mark_slice(&graph.param_loads[vi], &mut forced_boxed, &mut work);
        for &(rid, slot) in &graph.value_res_sites[vi] {
            propagate_region_result(module, &graph, rid, slot, &mut forced_boxed, &mut work);
        }
        for &(nid, slot) in &graph.input_uses[vi] {
            propagate_node_consumer(module, nid, slot, &mut forced_boxed, &mut work);
        }
    }
    TaintAnalysis {
        forced_boxed,
        region_has_calls,
    }
}
