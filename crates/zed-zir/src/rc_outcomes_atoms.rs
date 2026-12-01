//! Bottom-up region return-atom summary and iterative call-graph SCC computation
//! supporting §2.4.1 outcome-conditioned argument restitution.

use std::collections::BTreeSet;

use zed_ds::{DenseMap, Id};
use zed_intern::SymId;

use crate::ir::{
    ApplyTarget, ConstVal, FuncId, IdSpan, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin,
    ZirModule,
};
use crate::rc_liveness::ModuleLiveness;
use crate::rc_outcomes::{MAX_SCC_FIXPOINT_ITERS, extract_prim_untouched, zir_type_is_non_atom};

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

pub(crate) fn compute_region_atom_sets(
    module: &ZirModule,
    liveness: &ModuleLiveness,
) -> DenseMap<RegionId, AtomSet> {
    let mut reg_atoms: DenseMap<RegionId, AtomSet> = DenseMap::with_capacity(module.regions.len());
    for (rid, _) in module.regions.iter_enumerated() {
        reg_atoms.insert(rid, AtomSet::default());
    }
    let mut func_atoms: DenseMap<FuncId, AtomSet> = DenseMap::with_capacity(module.funcs.len());
    for (fid, _) in module.funcs.iter_enumerated() {
        func_atoms.insert(fid, AtomSet::default());
    }

    for _ in 0..=MAX_SCC_FIXPOINT_ITERS {
        let mut changed = false;
        for &rid in &liveness.region_postorder {
            let next = eval_region_atom_set(module, rid, &reg_atoms, &func_atoms);
            if let Some(cur) = reg_atoms.get_mut(rid)
                && *cur != next
            {
                *cur = next;
                changed = true;
            }
        }
        for (fid, func) in module.funcs.iter_enumerated() {
            if let Some(body_a) = reg_atoms.get(func.body)
                && let Some(cur) = func_atoms.get_mut(fid)
                && cur.merge_from(body_a)
            {
                changed = true;
            }
        }
        if !changed {
            return reg_atoms;
        }
    }
    for (rid, _) in module.regions.iter_enumerated() {
        if let Some(a) = reg_atoms.get_mut(rid) {
            a.unknown = true;
        }
    }
    reg_atoms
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

pub(crate) fn compute_call_graph_sccs(module: &ZirModule) -> Vec<Vec<FuncId>> {
    let f_count = module.funcs.len();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); f_count];
    for (fid, func) in module.funcs.iter_enumerated() {
        let mut stack = vec![func.body];
        while let Some(rid) = stack.pop() {
            for &nid in module.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
                if let Some(node) = module.nodes.get(nid) {
                    collect_direct_callees(module, node.kind, &mut adj[fid.index()], &mut stack);
                }
            }
        }
        adj[fid.index()].sort_unstable();
        adj[fid.index()].dedup();
    }
    tarjan_scc_iter(&adj)
        .into_iter()
        .map(|comp| {
            comp.into_iter()
                .map(|i| FuncId(u32::try_from(i).unwrap_or(u32::MAX)))
                .collect()
        })
        .collect()
}

fn collect_direct_callees(
    module: &ZirModule,
    kind: NodeKind,
    edges: &mut Vec<usize>,
    stack: &mut Vec<RegionId>,
) {
    match kind {
        NodeKind::Apply {
            target: ApplyTarget::Direct(callee),
        } => edges.push(callee.index()),
        NodeKind::Gamma { branches } => {
            stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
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

/// Iterative Tarjan SCC returning components in reverse topological order
/// (callees strictly before callers).
fn tarjan_scc_iter(adj: &[Vec<usize>]) -> Vec<Vec<usize>> {
    let n = adj.len();
    let mut index = vec![u32::MAX; n];
    let mut low = vec![u32::MAX; n];
    let mut on_stack = vec![false; n];
    let mut tarjan_stack: Vec<usize> = Vec::new();
    let mut next_idx = 0u32;
    let mut sccs: Vec<Vec<usize>> = Vec::new();
    let mut frames: Vec<(usize, usize)> = Vec::new();

    for start in 0..n {
        if index[start] != u32::MAX {
            continue;
        }
        index[start] = next_idx;
        low[start] = next_idx;
        next_idx += 1;
        tarjan_stack.push(start);
        on_stack[start] = true;
        frames.push((start, 0));

        while let Some((u, edge_i)) = frames.pop() {
            if edge_i < adj[u].len() {
                let v = adj[u][edge_i];
                frames.push((u, edge_i + 1));
                if index[v] == u32::MAX {
                    index[v] = next_idx;
                    low[v] = next_idx;
                    next_idx += 1;
                    tarjan_stack.push(v);
                    on_stack[v] = true;
                    frames.push((v, 0));
                } else if on_stack[v] {
                    low[u] = low[u].min(index[v]);
                }
            } else {
                if let Some(&(parent, _)) = frames.last() {
                    low[parent] = low[parent].min(low[u]);
                }
                if low[u] == index[u] {
                    let mut comp = Vec::new();
                    while let Some(w) = tarjan_stack.pop() {
                        on_stack[w] = false;
                        comp.push(w);
                        if w == u {
                            break;
                        }
                    }
                    sccs.push(comp);
                }
            }
        }
    }
    sccs
}

pub(crate) fn func_calls_self(module: &ZirModule, fid: FuncId) -> bool {
    let Some(func) = module.funcs.get(fid) else {
        return false;
    };
    let mut stack = vec![func.body];
    while let Some(rid) = stack.pop() {
        for &nid in module.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            if let Some(node) = module.nodes.get(nid) {
                match node.kind {
                    NodeKind::Apply {
                        target: ApplyTarget::Direct(c),
                    } if c == fid => return true,
                    NodeKind::Gamma { branches } => {
                        stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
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
        }
    }
    false
}
