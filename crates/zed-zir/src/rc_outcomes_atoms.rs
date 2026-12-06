//! Bottom-up region return-atom summary and condensed call-graph SCC computation
//! supporting §2.4.1 outcome-conditioned argument restitution.

use std::collections::{BTreeSet, VecDeque};

use zed_ds::{
    BitSet, DenseMap, DiGraph, DiGraphBuilder, Id, NodeId as DsNodeId, SccResult, tarjan_scc,
};
use zed_intern::SymId;

use crate::ir::{
    ApplyTarget, ConstVal, FuncId, IdSpan, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin,
    ZirModule,
};
use crate::rc_liveness::ModuleLiveness;
use crate::rc_outcomes::{extract_prim_untouched, zir_type_is_non_atom};

/// Possible returned atom tags for a region during `O(V + E)` bottom-up analysis.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub(crate) struct AtomSet {
    pub(crate) atoms: BTreeSet<SymId>,
    pub(crate) unknown: bool,
}

impl AtomSet {
    pub(crate) fn unknown() -> Self {
        Self {
            atoms: BTreeSet::new(),
            unknown: true,
        }
    }

    pub(crate) fn exact(sym: SymId) -> Self {
        let mut atoms = BTreeSet::new();
        atoms.insert(sym);
        Self {
            atoms,
            unknown: false,
        }
    }

    pub(crate) fn merge_from(&mut self, other: &Self) -> bool {
        let mut changed = false;
        if other.unknown && !self.unknown {
            self.unknown = true;
            changed = true;
        }
        for &sym in &other.atoms {
            if self.atoms.insert(sym) {
                changed = true;
            }
        }
        changed
    }
}

/// Condensed direct call graph (`caller -> callee`), transpose (`callee -> caller`),
/// and Tarjan SCCs in reverse topological order (callees strictly before callers).
pub(crate) struct CallGraphSccs {
    pub(crate) graph: DiGraph,
    pub(crate) rev_graph: DiGraph,
    pub(crate) scc: SccResult,
}

impl CallGraphSccs {
    pub(crate) fn is_component_recursive(&self, comp: &[DsNodeId]) -> bool {
        comp.len() > 1
            || comp
                .first()
                .is_some_and(|&u| self.graph.successors(u).contains(&u))
    }

    pub(crate) fn enqueue_intra_scc_callers(
        &self,
        fid: FuncId,
        scc_id: u32,
        worklist: &mut SccWorklist,
    ) {
        for &caller_ds in self.rev_graph.successors(DsNodeId(fid.0)) {
            if self.scc.component_of.get(caller_ds.index()).copied() == Some(scc_id) {
                worklist.push(FuncId(caller_ds.0));
            }
        }
    }
}

/// Reusable deduplicated FIFO worklist for monotone intra-SCC fixpoint iteration.
pub(crate) struct SccWorklist {
    queue: VecDeque<FuncId>,
    in_queue: BitSet,
}

impl SccWorklist {
    pub(crate) fn with_capacity(func_count: usize) -> Self {
        Self {
            queue: VecDeque::new(),
            in_queue: BitSet::with_capacity(func_count),
        }
    }

    pub(crate) fn push(&mut self, fid: FuncId) {
        if self.in_queue.insert(fid.index()) {
            self.queue.push_back(fid);
        }
    }

    pub(crate) fn pop(&mut self) -> Option<FuncId> {
        let fid = self.queue.pop_front()?;
        self.in_queue.remove(fid.index());
        Some(fid)
    }
}

pub(crate) fn build_call_graph_sccs(module: &ZirModule) -> CallGraphSccs {
    let f_count = module.funcs.len();
    let mut builder = DiGraphBuilder::with_nodes(f_count);
    let mut stack: Vec<RegionId> = Vec::new();
    let mut callees: Vec<u32> = Vec::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        stack.clear();
        stack.push(func.body);
        callees.clear();
        while let Some(rid) = stack.pop() {
            for &nid in module.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
                if let Some(node) = module.nodes.get(nid) {
                    if let NodeKind::Apply {
                        target: ApplyTarget::Direct(callee),
                    } = node.kind
                    {
                        if callee.index() < f_count {
                            callees.push(callee.0);
                        }
                    } else {
                        push_control_children(module, node.kind, &mut stack);
                    }
                }
            }
        }
        callees.sort_unstable();
        callees.dedup();
        let src = DsNodeId(fid.0);
        for &dst in &callees {
            builder.add_edge(src, DsNodeId(dst));
        }
    }
    let graph = builder.build();
    let rev_graph = graph.reverse();
    let scc = tarjan_scc(&graph);
    CallGraphSccs {
        graph,
        rev_graph,
        scc,
    }
}

/// Computes exact least-fixed-point return-atom summaries for every region in `module`.
///
/// Processes condensed call-graph SCCs bottom-up (callees strictly before callers)
/// with a single pass per acyclic function and a monotone worklist inside cyclic
/// SCCs. Because `AtomSet` only grows over the finite set of syntactic atoms in
/// `module` plus the single `unknown` bit, every cyclic SCC converges without any
/// iteration cap.
pub(crate) fn compute_region_atom_sets(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    call_sccs: &CallGraphSccs,
) -> DenseMap<RegionId, AtomSet> {
    let mut reg_atoms: DenseMap<RegionId, AtomSet> = DenseMap::with_capacity(module.regions.len());
    for (rid, _) in module.regions.iter_enumerated() {
        reg_atoms.insert(rid, AtomSet::default());
    }
    let mut func_atoms: DenseMap<FuncId, AtomSet> = DenseMap::with_capacity(module.funcs.len());
    for (fid, _) in module.funcs.iter_enumerated() {
        func_atoms.insert(fid, AtomSet::default());
    }

    let (func_regions, non_func_regions) = partition_regions_by_func(module, liveness);
    let mut worklist = SccWorklist::with_capacity(module.funcs.len());

    for (scc_idx, comp) in call_sccs.scc.components.iter().enumerate() {
        if !call_sccs.is_component_recursive(comp) {
            for &u in comp {
                let fid = FuncId(u.0);
                eval_func_atom_regions(
                    module,
                    &func_regions[fid.index()],
                    &mut reg_atoms,
                    &func_atoms,
                );
                let _ = update_func_atom_set(module, fid, &reg_atoms, &mut func_atoms);
            }
            continue;
        }
        let scc_id = u32::try_from(scc_idx).unwrap_or(u32::MAX);
        solve_cyclic_atom_scc(
            module,
            call_sccs,
            scc_id,
            comp,
            &func_regions,
            &mut worklist,
            &mut reg_atoms,
            &mut func_atoms,
        );
    }

    eval_func_atom_regions(module, &non_func_regions, &mut reg_atoms, &func_atoms);
    reg_atoms
}

#[expect(
    clippy::too_many_arguments,
    reason = "cyclic SCC atom solver threads condensed call graph, worklist, and atom tables"
)]
fn solve_cyclic_atom_scc(
    module: &ZirModule,
    call_sccs: &CallGraphSccs,
    scc_id: u32,
    comp: &[DsNodeId],
    func_regions: &[Vec<RegionId>],
    worklist: &mut SccWorklist,
    reg_atoms: &mut DenseMap<RegionId, AtomSet>,
    func_atoms: &mut DenseMap<FuncId, AtomSet>,
) {
    for &u in comp {
        worklist.push(FuncId(u.0));
    }
    while let Some(fid) = worklist.pop() {
        eval_func_atom_regions(module, &func_regions[fid.index()], reg_atoms, func_atoms);
        if update_func_atom_set(module, fid, reg_atoms, func_atoms) {
            call_sccs.enqueue_intra_scc_callers(fid, scc_id, worklist);
        }
    }
}

fn eval_func_atom_regions(
    module: &ZirModule,
    regions: &[RegionId],
    reg_atoms: &mut DenseMap<RegionId, AtomSet>,
    func_atoms: &DenseMap<FuncId, AtomSet>,
) {
    for &rid in regions {
        let next = eval_region_atom_set(module, rid, reg_atoms, func_atoms);
        if let Some(cur) = reg_atoms.get_mut(rid) {
            *cur = next;
        }
    }
}

fn update_func_atom_set(
    module: &ZirModule,
    fid: FuncId,
    reg_atoms: &DenseMap<RegionId, AtomSet>,
    func_atoms: &mut DenseMap<FuncId, AtomSet>,
) -> bool {
    module
        .funcs
        .get(fid)
        .and_then(|func| reg_atoms.get(func.body))
        .is_some_and(|body_a| {
            func_atoms
                .get_mut(fid)
                .is_some_and(|cur| cur.merge_from(body_a))
        })
}

fn partition_regions_by_func(
    module: &ZirModule,
    liveness: &ModuleLiveness,
) -> (Vec<Vec<RegionId>>, Vec<RegionId>) {
    let r_count = module.regions.len();
    let f_count = module.funcs.len();
    let mut owner: Vec<u32> = vec![u32::MAX; r_count];
    let mut stack: Vec<RegionId> = Vec::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        stack.clear();
        stack.push(func.body);
        while let Some(rid) = stack.pop() {
            if let Some(slot) = owner.get_mut(rid.index())
                && *slot == u32::MAX
            {
                *slot = fid.0;
                for &nid in module.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
                    if let Some(node) = module.nodes.get(nid) {
                        push_control_children(module, node.kind, &mut stack);
                    }
                }
            }
        }
    }
    let mut func_regions: Vec<Vec<RegionId>> = vec![Vec::new(); f_count];
    let mut non_func_regions: Vec<RegionId> = Vec::new();
    for &rid in &liveness.region_postorder {
        let idx = rid.index();
        if idx < r_count && owner[idx] != u32::MAX {
            func_regions[owner[idx] as usize].push(rid);
        } else {
            non_func_regions.push(rid);
        }
    }
    (func_regions, non_func_regions)
}

fn push_control_children(module: &ZirModule, kind: NodeKind, stack: &mut Vec<RegionId>) {
    match kind {
        NodeKind::Gamma { branches } => {
            stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
        }
        NodeKind::ParBool { branches, .. } => {
            stack.extend_from_slice(module.par_bool_branches(branches).unwrap_or(&[]));
        }
        NodeKind::Theta { body } => stack.push(body),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            stack.push(body);
            for arm in module.else_arms(arms).unwrap_or(&[]) {
                stack.push(arm.handler);
            }
            if let Some(def) = default_arm {
                stack.push(def);
            }
        }
        _ => {}
    }
}

fn eval_region_atom_set(
    module: &ZirModule,
    rid: RegionId,
    reg_atoms: &DenseMap<RegionId, AtomSet>,
    func_atoms: &DenseMap<FuncId, AtomSet>,
) -> AtomSet {
    let Some(region) = module.regions.get(rid) else {
        return AtomSet::unknown();
    };
    if region.results.len() != 1 {
        return AtomSet::unknown();
    }
    let res = region.results[0];
    let Some(def) = module.values.get(res) else {
        return AtomSet::unknown();
    };
    let ValueOrigin::NodeOutput {
        node: nid,
        index: 0,
    } = def.origin
    else {
        return fallback_value_atom_set(module, res);
    };
    if def.region != rid {
        return fallback_value_atom_set(module, res);
    }
    let Some(node) = module.nodes.get(nid) else {
        return AtomSet::unknown();
    };
    match node.kind {
        NodeKind::Const(cid) => match module.const_val(cid) {
            Some(ConstVal::Atom(sym)) => AtomSet::exact(*sym),
            Some(_) => AtomSet::default(),
            None => AtomSet::unknown(),
        },
        NodeKind::Prim(PrimOp::AtomWrap(sym)) => AtomSet::exact(sym),
        NodeKind::Prim(_) => {
            if let Some((sym, _)) = extract_prim_untouched(module, nid) {
                AtomSet::exact(sym)
            } else {
                fallback_value_atom_set(module, res)
            }
        }
        NodeKind::Lambda { .. } => AtomSet::default(),
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => func_atoms
            .get(fid)
            .cloned()
            .unwrap_or_else(AtomSet::unknown),
        NodeKind::Gamma { branches } => {
            let mut acc = AtomSet::default();
            for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                if let Some(ba) = reg_atoms.get(br) {
                    acc.merge_from(ba);
                } else {
                    acc.unknown = true;
                }
            }
            acc
        }
        NodeKind::ParBool { branches, .. } => {
            let mut acc = AtomSet::default();
            for &br in module.par_bool_branches(branches).unwrap_or(&[]) {
                if let Some(ba) = reg_atoms.get(br) {
                    acc.merge_from(ba);
                } else {
                    acc.unknown = true;
                }
            }
            acc
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => eval_else_atom_set(module, body, arms, default_arm, reg_atoms),
        _ => fallback_value_atom_set(module, res),
    }
}

fn eval_else_atom_set(
    module: &ZirModule,
    body: RegionId,
    arms: IdSpan,
    default_arm: Option<RegionId>,
    reg_atoms: &DenseMap<RegionId, AtomSet>,
) -> AtomSet {
    let mut acc = AtomSet::default();
    let arm_slice = module.else_arms(arms).unwrap_or(&[]);
    if default_arm.is_none() {
        if let Some(ba) = reg_atoms.get(body) {
            if ba.unknown {
                acc.unknown = true;
            }
            for &sym in &ba.atoms {
                if !arm_slice.iter().any(|a| a.atom == sym) {
                    acc.atoms.insert(sym);
                }
            }
        } else {
            acc.unknown = true;
        }
    }
    for arm in arm_slice {
        if let Some(ha) = reg_atoms.get(arm.handler) {
            acc.merge_from(ha);
        } else {
            acc.unknown = true;
        }
    }
    if let Some(def_rid) = default_arm {
        if let Some(da) = reg_atoms.get(def_rid) {
            acc.merge_from(da);
        } else {
            acc.unknown = true;
        }
    }
    acc
}

fn fallback_value_atom_set(module: &ZirModule, vid: ValueId) -> AtomSet {
    if module
        .edge_fact(vid)
        .is_some_and(|f| zir_type_is_non_atom(&f.ty))
    {
        AtomSet::default()
    } else {
        AtomSet::unknown()
    }
}
