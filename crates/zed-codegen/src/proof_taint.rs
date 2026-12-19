//! Bottom-up call detection and `O(V + E)` forward `BoxedWord` taint analysis
//! for runtime failure-atom propagation across ZIR regions and functions.

#![forbid(unsafe_code)]

#[path = "proof_taint_record.rs"]
mod record_taint;
#[path = "proof_taint_refine.rs"]
mod refine;

use record_taint::{self as rt, SeedCtx};

use refine::{
    AtomBits, UNTRACKED_BIT, compute_func_needs_stack_guard, compute_native_intrinsic_calls,
    compute_par_bool_inline, else_body_uncaught_fact_mask, else_slot0_escape_mask, is_atom_union,
    is_phantom_state_value, is_static_bool, is_static_gamma_selector, is_untyped_any, mark,
    mark_region_param, mark_slice, seed_lambda_taint, seed_prim_output_taint,
};
use zed_ds::Id;
use zed_zir::{
    ApplyTarget, ConstVal, ForkMode, FuncId, IdSpan, ModuleRcPlan, NodeId, NodeKind, PrimOp,
    RegionId, ValueId, ZirModule, ZirType,
};

pub(crate) use crate::proof_fold::compute_region_has_calls;

/// Result of module-wide call detection and failure-atom boxing analysis.
pub(crate) struct TaintAnalysis {
    /// Indexed by `ValueId::index()`: `true` when the value must remain `BoxedWord`.
    pub forced_boxed: Vec<bool>,
    /// Indexed by `RegionId::index()`: `true` when the region executes any `Apply`.
    pub region_has_calls: Vec<bool>,
}

#[derive(Clone, Copy)]
pub(super) enum RegionParent {
    Func(FuncId),
    GammaBranch(NodeId),
    ThetaBody(NodeId),
    ElseBody(NodeId, RegionId, IdSpan, Option<RegionId>),
    ElseHandler(NodeId),
}

pub(super) struct ConsumerGraph {
    pub(super) direct_calls: Vec<Vec<NodeId>>,
    pub(super) input_uses: Vec<Vec<(NodeId, u32)>>,
    pub(super) region_parent: Vec<Option<RegionParent>>,
    pub(super) value_res_sites: Vec<Vec<(RegionId, usize)>>,
    pub(super) param_loads: Vec<Vec<ValueId>>,
}

fn set_parent(p: &mut [Option<RegionParent>], rid: RegionId, parent: RegionParent) {
    if let Some(slot) = p.get_mut(rid.index()) {
        *slot = Some(parent);
    }
}
fn push_adj<T>(t: &mut [Vec<T>], idx: usize, item: T) {
    if let Some(list) = t.get_mut(idx) {
        list.push(item);
    }
}

fn build_consumer_graph(module: &ZirModule) -> ConsumerGraph {
    let nv = module.values.len();
    let mut g = ConsumerGraph {
        direct_calls: vec![Vec::new(); module.funcs.len()],
        input_uses: vec![Vec::new(); nv],
        region_parent: vec![None; module.regions.len()],
        value_res_sites: vec![Vec::new(); nv],
        param_loads: vec![Vec::new(); nv],
    };
    for (fid, fdef) in module.funcs.iter_enumerated() {
        set_parent(&mut g.region_parent, fdef.body, RegionParent::Func(fid));
    }
    for (rid, reg) in module.regions.iter_enumerated() {
        for (slot, &rvid) in reg.results.iter().enumerate() {
            push_adj(&mut g.value_res_sites, rvid.index(), (rid, slot));
        }
    }
    for (nid, node) in module.nodes.iter_enumerated() {
        record_node_edges(module, (nid, node.region, node.kind), &mut g);
    }
    g
}

fn record_node_edges(
    m: &ZirModule,
    (nid, rid, kind): (NodeId, RegionId, NodeKind),
    g: &mut ConsumerGraph,
) {
    for (s, &inp) in (0u32..).zip(m.node_inputs(nid).unwrap_or(&[])) {
        push_adj(&mut g.input_uses, inp.index(), (nid, s));
    }
    match kind {
        NodeKind::Apply {
            target: ApplyTarget::Direct(f),
        } => {
            push_adj(&mut g.direct_calls, f.index(), nid);
        }
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. } => {
            for &br in m.gamma_branches(branches).unwrap_or(&[]) {
                set_parent(&mut g.region_parent, br, RegionParent::GammaBranch(nid));
            }
        }
        NodeKind::DagSchedule { .. } => {
            let (ins, outs) = (
                m.node_inputs(nid).unwrap_or(&[]),
                m.node_outputs(nid).unwrap_or(&[]),
            );
            zed_zir::for_each_par_node_dataflow_edge(m, kind, ins, outs, |src, dst| {
                push_adj(&mut g.param_loads, src.index(), dst);
            });
        }
        NodeKind::Theta { body } => {
            set_parent(&mut g.region_parent, body, RegionParent::ThetaBody(nid))
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            set_parent(
                &mut g.region_parent,
                body,
                RegionParent::ElseBody(nid, body, arms, default_arm),
            );
            for arm in m.else_arms(arms).unwrap_or(&[]) {
                set_parent(
                    &mut g.region_parent,
                    arm.handler,
                    RegionParent::ElseHandler(nid),
                );
            }
            if let Some(def) = default_arm {
                set_parent(&mut g.region_parent, def, RegionParent::ElseHandler(nid));
            }
        }
        NodeKind::LoadParam { index } => {
            if let Some(&pvid) = m
                .regions
                .get(rid)
                .and_then(|r| r.params.get(index as usize))
                && let Some(outs) = m.node_outputs(nid)
            {
                for &o in outs {
                    push_adj(&mut g.param_loads, pvid.index(), o);
                }
            }
        }
        _ => {}
    }
}

fn seed_tainted_values(
    m: &ZirModule,
    seeds: &SeedCtx<'_>,
    ab: &mut AtomBits,
    masks: &mut [u64],
    guarded_rets: &mut [bool],
    work: &mut Vec<ValueId>,
) {
    for (fid, fdef) in m.funcs.iter_enumerated() {
        let Some(reg) = m.regions.get(fdef.body) else {
            continue;
        };
        if m.foreign_import_of(fid).is_some() {
            mark_slice(&reg.results, UNTRACKED_BIT, masks, work);
        } else {
            let is_g = seeds.func_guarded[fid.index()];
            for &rvid in &reg.results {
                if is_g && let Some(slot) = guarded_rets.get_mut(rvid.index()) {
                    *slot = true;
                }
                if is_untyped_any(m, rvid) {
                    mark(rvid, UNTRACKED_BIT, masks, work);
                } else if is_atom_union(m, rvid) {
                    let bits = m
                        .edge_fact(rvid)
                        .map_or(UNTRACKED_BIT, |f| ab.mask_for_type(&f.ty));
                    mark(rvid, bits, masks, work);
                }
            }
        }
        for &pvid in &reg.params {
            if is_untyped_any(m, pvid) {
                mark(pvid, UNTRACKED_BIT, masks, work);
            }
        }
    }
    seed_tainted_nodes(m, seeds, ab, masks, work);
}

fn node_seeds_untracked(kind: NodeKind, nid: NodeId, seeds: &SeedCtx<'_>) -> bool {
    match kind {
        NodeKind::Apply { target } => match target {
            ApplyTarget::Indirect => true,
            ApplyTarget::Direct(f) => seeds.is_guarded(f) && !seeds.is_native_intrinsic(nid),
        },
        NodeKind::ParFork { .. } => true,
        NodeKind::ParBool {
            full_scan: false, ..
        } => !seeds.is_inline_par_bool(nid),
        _ => false,
    }
}

fn seed_tainted_nodes(
    m: &ZirModule,
    seeds: &SeedCtx<'_>,
    ab: &mut AtomBits,
    masks: &mut [u64],
    work: &mut Vec<ValueId>,
) {
    for (nid, node) in m.nodes.iter_enumerated() {
        let outs = m.node_outputs(nid).unwrap_or(&[]);
        match node.kind {
            NodeKind::Const(cid) => {
                if let Some(ConstVal::Atom(sym)) = m.const_val(cid) {
                    mark_slice(outs, ab.intern(*sym), masks, work);
                }
            }
            NodeKind::Prim(PrimOp::AtomWrap(sym)) => mark_slice(outs, ab.intern(sym), masks, work),
            NodeKind::Prim(PrimOp::RecordMake) => {
                seed_prim_output_taint(m, outs, ab, masks, work);
                rt::seed_record_make_safety(m, nid, outs, masks, work);
            }
            NodeKind::Prim(_) => seed_prim_output_taint(m, outs, ab, masks, work),
            NodeKind::Lambda {
                body, param_count, ..
            } => {
                seed_lambda_taint(m, seeds.region_calls, (body, param_count), masks, work);
            }
            NodeKind::Apply { .. } | NodeKind::ParFork { .. } | NodeKind::ParBool { .. } => {
                if node_seeds_untracked(node.kind, nid, seeds) {
                    mark_slice(outs, UNTRACKED_BIT, masks, work);
                }
            }
            NodeKind::DagSchedule { chunks, .. } => {
                mark_slice(outs, UNTRACKED_BIT, masks, work);
                crate::par_fork::for_each_tainted_dag_result(m, chunks, |v| {
                    mark(v, UNTRACKED_BIT, masks, work);
                });
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm: None,
            } => {
                let uncaught = else_body_uncaught_fact_mask(m, body, arms, ab);
                if let Some(&o0) = outs.first() {
                    mark(o0, uncaught, masks, work);
                }
            }
            NodeKind::PortCall { .. } => {
                for &ovid in outs {
                    if !m
                        .edge_fact(ovid)
                        .is_some_and(|f| matches!(f.ty, ZirType::State(_)))
                    {
                        mark(ovid, UNTRACKED_BIT, masks, work);
                    }
                }
            }
            NodeKind::Gamma { .. } => {
                if let Some(&sel) = m.node_inputs(nid).and_then(|i| i.first())
                    && !is_static_gamma_selector(m, sel)
                {
                    mark_slice(outs, UNTRACKED_BIT, masks, work);
                }
            }
            NodeKind::Theta { body } => {
                let st = m.regions.get(body).and_then(|r| r.results.first());
                if !st.is_some_and(|&c| is_static_bool(m, c)) {
                    mark_slice(outs, UNTRACKED_BIT, masks, work);
                }
            }
            _ => {}
        }
    }
}

fn propagate_region_result(
    m: &ZirModule,
    g: &ConsumerGraph,
    seeds: &SeedCtx<'_>,
    ab: &AtomBits,
    (rid, slot, bits): (RegionId, usize, u64),
    masks: &mut [u64],
    work: &mut Vec<ValueId>,
) {
    match g.region_parent.get(rid.index()).copied().flatten() {
        Some(RegionParent::Func(fid)) => {
            for &cnid in &g.direct_calls[fid.index()] {
                if !seeds.is_native_intrinsic(cnid)
                    && let Some(&out) = m.node_outputs(cnid).and_then(|o| o.get(slot))
                {
                    mark(out, bits, masks, work);
                }
            }
        }
        Some(RegionParent::GammaBranch(gnid) | RegionParent::ElseHandler(gnid)) => {
            if let Some(&out) = m.node_outputs(gnid).and_then(|o| o.get(slot)) {
                mark(out, bits, masks, work);
            }
        }
        Some(RegionParent::ElseBody(enid, body, arms, default_arm)) => {
            if slot > 0 {
                if let Some(&out) = m.node_outputs(enid).and_then(|o| o.get(slot)) {
                    mark(out, bits, masks, work);
                }
            } else if let Some(def) = default_arm {
                mark_region_param(m, def, 0, bits, masks, work);
            } else if let Some(&out) = m.node_outputs(enid).and_then(|o| o.first()) {
                let esc = else_slot0_escape_mask(m, enid, (body, arms), bits, ab);
                mark(out, esc, masks, work);
            }
        }
        Some(RegionParent::ThetaBody(tnid)) => {
            let outs = m.node_outputs(tnid).unwrap_or(&[]);
            if slot == 0 {
                mark_slice(outs, bits, masks, work);
            } else {
                mark_region_param(m, rid, slot - 1, bits, masks, work);
                if let Some(&out) = outs.get(slot - 1) {
                    mark(out, bits, masks, work);
                }
            }
        }
        None => {}
    }
}

fn propagate_node_consumer(
    m: &ZirModule,
    seeds: &SeedCtx<'_>,
    (nid, input_slot, bits): (NodeId, u32, u64),
    (masks, ftable, work): (&mut [u64], &mut rt::FieldTaintTable, &mut Vec<ValueId>),
) {
    let Some(node) = m.nodes.get(nid) else { return };
    let (slot, outputs) = (input_slot as usize, m.node_outputs(nid).unwrap_or(&[]));
    match node.kind {
        NodeKind::Prim(op) => {
            if !rt::propagate_value_to_record_prim(m, nid, op, slot, bits, (masks, ftable, work))
                && !matches!(
                    op,
                    PrimOp::Eq | PrimOp::Ne | PrimOp::AtomIs(_) | PrimOp::IsAnyAtom
                )
            {
                mark_slice(outputs, bits, masks, work);
            }
        }
        NodeKind::Gamma { branches } => {
            if slot == 0 {
                mark_slice(outputs, bits, masks, work);
            } else {
                for &br in m.gamma_branches(branches).unwrap_or(&[]) {
                    mark_region_param(m, br, slot - 1, bits, masks, work);
                }
            }
        }
        NodeKind::ParBool { branches, .. } | NodeKind::ParFork { branches, .. } => {
            let gd = matches!(
                node.kind,
                NodeKind::ParFork {
                    fork_mode: ForkMode::Guarded,
                    ..
                }
            );
            if !gd || slot > 0 {
                for &br in m.gamma_branches(branches).unwrap_or(&[]) {
                    mark_region_param(m, br, slot - usize::from(gd), bits, masks, work);
                }
            }
        }
        NodeKind::Theta { body } => mark_region_param(m, body, slot, bits, masks, work),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            mark_region_param(m, body, slot, bits, masks, work);
            for arm in m.else_arms(arms).unwrap_or(&[]) {
                mark_region_param(m, arm.handler, slot + 1, bits, masks, work);
            }
            if let Some(def) = default_arm {
                mark_region_param(m, def, slot + 1, bits, masks, work);
            }
        }
        NodeKind::Lambda {
            body, param_count, ..
        } => {
            mark_region_param(m, body, param_count as usize + slot, bits, masks, work);
        }
        NodeKind::Apply {
            target: ApplyTarget::Direct(f),
        } => {
            if let Some(fdef) = m.funcs.get(f) {
                mark_region_param(m, fdef.body, slot, bits, masks, work);
            }
            if seeds.is_native_intrinsic(nid) {
                mark_slice(outputs, bits, masks, work);
            }
        }
        _ => {}
    }
}

/// Runs bottom-up call detection and a single forward monotone `u64` bitmask
/// worklist pass in `O(V + E)` time to determine every value that must remain
/// `BoxedWord`.
pub(crate) fn analyze_taint_and_calls(
    m: &ZirModule,
    rc_plan: &ModuleRcPlan,
    order: &[RegionId],
) -> TaintAnalysis {
    let region_has_calls = compute_region_has_calls(m, order);
    let guarded = compute_func_needs_stack_guard(m, rc_plan, &region_has_calls);
    let par_bool = compute_par_bool_inline(m, order);
    let native = compute_native_intrinsic_calls(m);
    let graph = build_consumer_graph(m);
    let seeds = SeedCtx {
        region_calls: &region_has_calls,
        func_guarded: &guarded,
        par_bool_inline: &par_bool,
        native_intrinsic_calls: &native,
    };
    let nv = m.values.len();
    let (mut ab, mut masks) = (AtomBits::default(), vec![0u64; nv]);
    let (mut ftable, mut guarded_rets, mut work) =
        (rt::FieldTaintTable::new(nv), vec![false; nv], Vec::new());
    seed_tainted_values(m, &seeds, &mut ab, &mut masks, &mut guarded_rets, &mut work);
    while let Some(v) = work.pop() {
        let (vi, bits) = (v.index(), masks[v.index()]);
        if bits != 0 {
            mark_slice(&graph.param_loads[vi], bits, &mut masks, &mut work);
            for &(rid, slot) in &graph.value_res_sites[vi] {
                propagate_region_result(
                    m,
                    &graph,
                    &seeds,
                    &ab,
                    (rid, slot, bits),
                    &mut masks,
                    &mut work,
                );
            }
            for &(nid, slot) in &graph.input_uses[vi] {
                propagate_node_consumer(
                    m,
                    &seeds,
                    (nid, slot, bits),
                    (&mut masks, &mut ftable, &mut work),
                );
            }
        }
        rt::propagate_field_taint_value(m, &graph, &seeds, v, (&mut masks, &mut ftable, &mut work));
    }
    let forced_boxed = masks
        .into_iter()
        .zip(guarded_rets)
        .enumerate()
        .map(|(i, (mk, gr))| {
            (mk != 0 || gr)
                && !is_phantom_state_value(m, ValueId(u32::try_from(i).unwrap_or(u32::MAX)))
        })
        .collect();
    TaintAnalysis {
        forced_boxed,
        region_has_calls,
    }
}

#[cfg(test)]
#[path = "proof_taint_tests.rs"]
mod tests;
