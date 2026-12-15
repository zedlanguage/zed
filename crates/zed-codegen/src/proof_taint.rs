//! Bottom-up call detection and `O(V + E)` forward `BoxedWord` taint analysis
//! for runtime failure-atom propagation across ZIR regions and functions.

#![forbid(unsafe_code)]

#[path = "proof_taint_refine.rs"]
mod refine;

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
enum RegionParent {
    Func(FuncId),
    GammaBranch(NodeId),
    ThetaBody(NodeId),
    ElseBody {
        node: NodeId,
        body: RegionId,
        arms: IdSpan,
        default_arm: Option<RegionId>,
    },
    ElseHandler(NodeId),
}

struct ConsumerGraph {
    direct_calls: Vec<Vec<NodeId>>,
    input_uses: Vec<Vec<(NodeId, u32)>>,
    region_parent: Vec<Option<RegionParent>>,
    value_res_sites: Vec<Vec<(RegionId, usize)>>,
    param_loads: Vec<Vec<ValueId>>,
}

struct SeedCtx<'a> {
    region_calls: &'a [bool],
    func_guarded: &'a [bool],
    par_bool_inline: &'a [bool],
    native_intrinsic_calls: &'a [bool],
}

impl SeedCtx<'_> {
    #[inline]
    fn is_guarded(&self, fid: FuncId) -> bool {
        self.func_guarded.get(fid.index()).copied().unwrap_or(true)
    }
    #[inline]
    fn is_native_intrinsic(&self, nid: NodeId) -> bool {
        self.native_intrinsic_calls
            .get(nid.index())
            .copied()
            .unwrap_or(false)
    }
    #[inline]
    fn is_inline_par_bool(&self, nid: NodeId) -> bool {
        self.par_bool_inline
            .get(nid.index())
            .copied()
            .unwrap_or(false)
    }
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
    module: &ZirModule,
    (nid, rid, kind): (NodeId, RegionId, NodeKind),
    g: &mut ConsumerGraph,
) {
    for (slot_u32, &inp) in (0u32..).zip(module.node_inputs(nid).unwrap_or(&[])) {
        push_adj(&mut g.input_uses, inp.index(), (nid, slot_u32));
    }
    match kind {
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => push_adj(&mut g.direct_calls, fid.index(), nid),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. } => {
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                set_parent(&mut g.region_parent, br, RegionParent::GammaBranch(nid));
            }
        }
        NodeKind::DagSchedule { .. } => {
            let ins = module.node_inputs(nid).unwrap_or(&[]);
            let outs = module.node_outputs(nid).unwrap_or(&[]);
            zed_zir::for_each_par_node_dataflow_edge(module, kind, ins, outs, |src, dst| {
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
            let parent = RegionParent::ElseBody {
                node: nid,
                body,
                arms,
                default_arm,
            };
            set_parent(&mut g.region_parent, body, parent);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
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
            if let Some(&pvid) = module
                .regions
                .get(rid)
                .and_then(|r| r.params.get(index as usize))
                && let Some(outs) = module.node_outputs(nid)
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
    module: &ZirModule,
    seeds: &SeedCtx<'_>,
    atom_bits: &mut AtomBits,
    masks: &mut [u64],
    work: &mut Vec<ValueId>,
) {
    for (fid, fdef) in module.funcs.iter_enumerated() {
        if let Some(reg) = module.regions.get(fdef.body) {
            if seeds.func_guarded[fid.index()] || module.foreign_import_of(fid).is_some() {
                mark_slice(&reg.results, UNTRACKED_BIT, masks, work);
            } else {
                for &rvid in &reg.results {
                    if is_untyped_any(module, rvid) {
                        mark(rvid, UNTRACKED_BIT, masks, work);
                    } else if is_atom_union(module, rvid) {
                        let bits = module
                            .edge_fact(rvid)
                            .map_or(UNTRACKED_BIT, |f| atom_bits.mask_for_type(&f.ty));
                        mark(rvid, bits, masks, work);
                    }
                }
            }
            for &pvid in &reg.params {
                if is_untyped_any(module, pvid) {
                    mark(pvid, UNTRACKED_BIT, masks, work);
                }
            }
        }
    }
    seed_tainted_nodes(module, seeds, atom_bits, masks, work);
}

fn seed_tainted_nodes(
    module: &ZirModule,
    seeds: &SeedCtx<'_>,
    atom_bits: &mut AtomBits,
    masks: &mut [u64],
    work: &mut Vec<ValueId>,
) {
    for (nid, node) in module.nodes.iter_enumerated() {
        let outs = module.node_outputs(nid).unwrap_or(&[]);
        match node.kind {
            NodeKind::Const(cid) => {
                if let Some(ConstVal::Atom(sym)) = module.const_val(cid) {
                    mark_slice(outs, atom_bits.intern(*sym), masks, work);
                }
            }
            NodeKind::Prim(PrimOp::AtomWrap(sym)) => {
                mark_slice(outs, atom_bits.intern(sym), masks, work);
            }
            NodeKind::Prim(_) => seed_prim_output_taint(module, outs, atom_bits, masks, work),
            NodeKind::Lambda {
                body, param_count, ..
            } => {
                seed_lambda_taint(module, seeds.region_calls, (body, param_count), masks, work);
            }
            NodeKind::ParBool {
                full_scan: false, ..
            } if !seeds.is_inline_par_bool(nid) => {
                mark_slice(outs, UNTRACKED_BIT, masks, work);
            }
            NodeKind::Apply {
                target: ApplyTarget::Indirect,
            }
            | NodeKind::ParFork { .. } => {
                mark_slice(outs, UNTRACKED_BIT, masks, work);
            }
            NodeKind::DagSchedule { chunks, .. } => {
                mark_slice(outs, UNTRACKED_BIT, masks, work);
                crate::par_fork::for_each_tainted_dag_result(module, chunks, |v| {
                    mark(v, UNTRACKED_BIT, masks, work);
                });
            }
            NodeKind::Apply {
                target: ApplyTarget::Direct(fid),
            } if seeds.is_guarded(fid) && !seeds.is_native_intrinsic(nid) => {
                mark_slice(outs, UNTRACKED_BIT, masks, work);
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm: None,
            } => {
                let uncaught = else_body_uncaught_fact_mask(module, body, arms, atom_bits);
                if let Some(&o0) = outs.first() {
                    mark(o0, uncaught, masks, work);
                }
            }
            NodeKind::PortCall { .. } => {
                for &ovid in outs {
                    if !module
                        .edge_fact(ovid)
                        .is_some_and(|f| matches!(f.ty, ZirType::State(_)))
                    {
                        mark(ovid, UNTRACKED_BIT, masks, work);
                    }
                }
            }
            NodeKind::Gamma { .. } => {
                if let Some(&sel) = module.node_inputs(nid).and_then(|i| i.first())
                    && !is_static_gamma_selector(module, sel)
                {
                    mark_slice(outs, UNTRACKED_BIT, masks, work);
                }
            }
            NodeKind::Theta { body }
                if !module
                    .regions
                    .get(body)
                    .and_then(|r| r.results.first())
                    .is_some_and(|&c| is_static_bool(module, c)) =>
            {
                mark_slice(outs, UNTRACKED_BIT, masks, work);
            }
            _ => {}
        }
    }
}

fn propagate_region_result(
    module: &ZirModule,
    graph: &ConsumerGraph,
    seeds: &SeedCtx<'_>,
    atom_bits: &AtomBits,
    (rid, slot, bits): (RegionId, usize, u64),
    masks: &mut [u64],
    work: &mut Vec<ValueId>,
) {
    match graph.region_parent.get(rid.index()).copied().flatten() {
        Some(RegionParent::Func(fid)) => {
            for &cnid in &graph.direct_calls[fid.index()] {
                if !seeds.is_native_intrinsic(cnid)
                    && let Some(&out) = module.node_outputs(cnid).and_then(|o| o.get(slot))
                {
                    mark(out, bits, masks, work);
                }
            }
        }
        Some(RegionParent::GammaBranch(gnid) | RegionParent::ElseHandler(gnid)) => {
            if let Some(&out) = module.node_outputs(gnid).and_then(|o| o.get(slot)) {
                mark(out, bits, masks, work);
            }
        }
        Some(RegionParent::ElseBody {
            node: enid,
            body,
            arms,
            default_arm,
        }) => {
            if slot > 0 {
                if let Some(&out) = module.node_outputs(enid).and_then(|o| o.get(slot)) {
                    mark(out, bits, masks, work);
                }
            } else if let Some(def) = default_arm {
                mark_region_param(module, def, 0, bits, masks, work);
            } else if let Some(&out) = module.node_outputs(enid).and_then(|o| o.first()) {
                let esc = else_slot0_escape_mask(module, enid, (body, arms), bits, atom_bits);
                mark(out, esc, masks, work);
            }
        }
        Some(RegionParent::ThetaBody(tnid)) => {
            let outs = module.node_outputs(tnid).unwrap_or(&[]);
            if slot == 0 {
                mark_slice(outs, bits, masks, work);
            } else {
                let pslot = slot - 1;
                mark_region_param(module, rid, pslot, bits, masks, work);
                if let Some(&out) = outs.get(pslot) {
                    mark(out, bits, masks, work);
                }
            }
        }
        None => {}
    }
}

fn propagate_node_consumer(
    module: &ZirModule,
    seeds: &SeedCtx<'_>,
    (nid, input_slot, bits): (NodeId, u32, u64),
    masks: &mut [u64],
    work: &mut Vec<ValueId>,
) {
    let Some(node) = module.nodes.get(nid) else {
        return;
    };
    let slot = input_slot as usize;
    let outputs = module.node_outputs(nid).unwrap_or(&[]);
    match node.kind {
        NodeKind::Prim(PrimOp::RecordMake) => {
            if slot % 2 == 1 {
                mark_slice(outputs, bits, masks, work);
            }
        }
        NodeKind::Prim(op)
            if !matches!(
                op,
                PrimOp::Eq | PrimOp::Ne | PrimOp::AtomIs(_) | PrimOp::IsAnyAtom
            ) =>
        {
            mark_slice(outputs, bits, masks, work);
        }
        NodeKind::Gamma { branches } => {
            if slot == 0 {
                mark_slice(outputs, bits, masks, work);
            } else {
                let param_idx = slot - 1;
                for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                    mark_region_param(module, br, param_idx, bits, masks, work);
                }
            }
        }
        NodeKind::ParBool { branches, .. } | NodeKind::ParFork { branches, .. } => {
            let guarded = matches!(
                node.kind,
                NodeKind::ParFork {
                    fork_mode: ForkMode::Guarded,
                    ..
                }
            );
            if !guarded || slot > 0 {
                let param_idx = slot - usize::from(guarded);
                for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                    mark_region_param(module, br, param_idx, bits, masks, work);
                }
            }
        }
        NodeKind::Theta { body } => mark_region_param(module, body, slot, bits, masks, work),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            mark_region_param(module, body, slot, bits, masks, work);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                mark_region_param(module, arm.handler, slot + 1, bits, masks, work);
            }
            if let Some(def) = default_arm {
                mark_region_param(module, def, slot + 1, bits, masks, work);
            }
        }
        NodeKind::Lambda {
            body, param_count, ..
        } => mark_region_param(module, body, param_count as usize + slot, bits, masks, work),
        NodeKind::Apply {
            target: ApplyTarget::Direct(callee_fid),
        } => {
            if let Some(fdef) = module.funcs.get(callee_fid) {
                mark_region_param(module, fdef.body, slot, bits, masks, work);
            }
            if seeds.is_native_intrinsic(nid) {
                let extra = u64::from(seeds.is_guarded(callee_fid)) * UNTRACKED_BIT;
                mark_slice(outputs, bits | extra, masks, work);
            }
        }
        _ => {}
    }
}

/// Runs bottom-up call detection and a single forward monotone `u64` bitmask
/// worklist pass in `O(V + E)` time to determine every value that must remain
/// `BoxedWord`.
pub(crate) fn analyze_taint_and_calls(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    order: &[RegionId],
) -> TaintAnalysis {
    let region_has_calls = compute_region_has_calls(module, order);
    let func_guarded = compute_func_needs_stack_guard(module, rc_plan, &region_has_calls);
    let par_bool_inline = compute_par_bool_inline(module, order);
    let native_intrinsic_calls = compute_native_intrinsic_calls(module);
    let graph = build_consumer_graph(module);
    let seeds = SeedCtx {
        region_calls: &region_has_calls,
        func_guarded: &func_guarded,
        par_bool_inline: &par_bool_inline,
        native_intrinsic_calls: &native_intrinsic_calls,
    };
    let (mut atom_bits, mut masks, mut work) = (
        AtomBits::default(),
        vec![0u64; module.values.len()],
        Vec::new(),
    );
    seed_tainted_values(module, &seeds, &mut atom_bits, &mut masks, &mut work);
    while let Some(v) = work.pop() {
        let (vi, bits) = (v.index(), masks[v.index()]);
        mark_slice(&graph.param_loads[vi], bits, &mut masks, &mut work);
        for &(rid, slot) in &graph.value_res_sites[vi] {
            let args = (rid, slot, bits);
            propagate_region_result(
                module, &graph, &seeds, &atom_bits, args, &mut masks, &mut work,
            );
        }
        for &(nid, slot) in &graph.input_uses[vi] {
            propagate_node_consumer(module, &seeds, (nid, slot, bits), &mut masks, &mut work);
        }
    }
    let forced_boxed = masks
        .into_iter()
        .enumerate()
        .map(|(i, m)| {
            let vid = ValueId(u32::try_from(i).unwrap_or(u32::MAX));
            m != 0 && !is_phantom_state_value(module, vid)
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
