//! Reached call-DAG graph builders and call-chain reconstruction backing [`crate::grants`].

use std::collections::VecDeque;

use zed_ds::DenseMap;

use crate::grants::{DeclNode, UnitGrantInput};
use crate::model::{DefId, UnitId};

pub(crate) struct ReachedRevGraph {
    pub(crate) rev_decl: Vec<Vec<DefId>>,
    pub(crate) rev_unit: Vec<Vec<UnitId>>,
    pub(crate) has_dep_manifest: bool,
}

pub(crate) struct RevBfsScratch {
    pub(crate) stamp: Vec<u32>,
    pub(crate) next_hop: Vec<Option<DefId>>,
    pub(crate) queue: VecDeque<DefId>,
    pub(crate) cur_stamp: u32,
}

impl RevBfsScratch {
    pub(crate) fn new(def_cap: usize) -> Self {
        Self {
            stamp: vec![0u32; def_cap],
            next_hop: vec![None; def_cap],
            queue: VecDeque::new(),
            cur_stamp: 0,
        }
    }
}

pub(crate) fn build_reached_rev_graph(
    reached_parents: &DenseMap<DefId, Option<DefId>>,
    decl_nodes: &DenseMap<DefId, DeclNode>,
    inputs: &[UnitGrantInput<'_>],
    def_cap: usize,
    unit_count: usize,
) -> ReachedRevGraph {
    let mut rev_decl = vec![Vec::new(); def_cap];
    let mut rev_unit = vec![Vec::new(); unit_count];
    let mut has_dep_manifest = false;
    for (caller, _) in reached_parents.iter() {
        let Some(node) = decl_nodes.get(caller) else {
            continue;
        };
        let inp = &inputs[node.unit_idx];
        if inp.is_dependency && inp.own_manifest.is_some() {
            has_dep_manifest = true;
        }
        for &callee in &node.callees {
            if !reached_parents.contains_key(callee) || callee.index() >= def_cap {
                continue;
            }
            rev_decl[callee.index()].push(caller);
            if let Some(cn) = decl_nodes.get(callee)
                && cn.unit != node.unit
                && cn.unit.index() < unit_count
            {
                rev_unit[cn.unit.index()].push(node.unit);
            }
        }
    }
    ReachedRevGraph {
        rev_decl,
        rev_unit,
        has_dep_manifest,
    }
}

pub(crate) fn collect_entry_roots(
    entry_unit: UnitId,
    decl_nodes: &DenseMap<DefId, DeclNode>,
) -> Vec<DefId> {
    let main_defs: Vec<DefId> = decl_nodes
        .iter()
        .filter(|(_, n)| n.unit == entry_unit && n.name == "main")
        .map(|(d, _)| d)
        .collect();
    if !main_defs.is_empty() {
        return main_defs;
    }
    decl_nodes
        .iter()
        .filter(|(_, n)| n.unit == entry_unit && n.is_public)
        .map(|(d, _)| d)
        .collect()
}

pub(crate) fn bfs_reached_parents(
    roots: &[DefId],
    decl_nodes: &DenseMap<DefId, DeclNode>,
    def_cap: usize,
) -> DenseMap<DefId, Option<DefId>> {
    let mut parents = DenseMap::with_capacity(def_cap);
    let mut queue = VecDeque::new();
    for &root in roots {
        if decl_nodes.contains_key(root) && !parents.contains_key(root) {
            let _ = parents.insert(root, None);
            queue.push_back(root);
        }
    }
    while let Some(cur) = queue.pop_front() {
        let Some(node) = decl_nodes.get(cur) else {
            continue;
        };
        for &callee in &node.callees {
            if !parents.contains_key(callee) && decl_nodes.contains_key(callee) {
                let _ = parents.insert(callee, Some(cur));
                queue.push_back(callee);
            }
        }
    }
    parents
}

pub(crate) fn reconstruct_chain(
    target: DefId,
    parents: &DenseMap<DefId, Option<DefId>>,
    decl_nodes: &DenseMap<DefId, DeclNode>,
) -> Vec<String> {
    let mut rev = Vec::new();
    let mut cur = Some(target);
    while let Some(id) = cur {
        if let Some(node) = decl_nodes.get(id) {
            rev.push(node.qualified_name.clone());
        }
        cur = parents.get(id).copied().flatten();
    }
    rev.reverse();
    rev
}

pub(crate) fn reconstruct_denying_chain(
    denying_def: DefId,
    target: DefId,
    parents: &DenseMap<DefId, Option<DefId>>,
    next_hop: &[Option<DefId>],
    decl_nodes: &DenseMap<DefId, DeclNode>,
) -> Vec<String> {
    let mut chain = reconstruct_chain(denying_def, parents, decl_nodes);
    let mut cur = next_hop.get(denying_def.index()).copied().flatten();
    let mut steps = 0usize;
    while let Some(id) = cur {
        if let Some(node) = decl_nodes.get(id) {
            chain.push(node.qualified_name.clone());
        }
        if id == target || steps > next_hop.len() {
            break;
        }
        steps += 1;
        cur = next_hop.get(id.index()).copied().flatten();
    }
    chain
}
