//! Reached call-DAG graph builder and BFS reachability helpers backing
//! [`crate::grants`] and [`crate::grants_dp`].

use std::collections::VecDeque;

use zed_ds::{DenseMap, DiGraphBuilder, NodeId, SccResult, tarjan_scc};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::StringInterner;

use crate::grants::{DeclNode, DirectCapabilityUse, UnitGrantInput};
use crate::grants_caps::{
    collect_annot_caps, decl_display_name, decl_is_local, unwrap_decl_annots,
};
use crate::grants_scan::collect_decl_subtree;
use crate::lookup::ResolvedWorkspace;
use crate::manifest::{Capability, PackageManifest};
use crate::model::{DefId, UnitId};

/// Lookup-only `O(depth)` prefix grant index over a [`PackageManifest`] (never iterated).
pub(crate) struct ManifestGrantIndex<'a> {
    by_prefix: FastHashMap<&'a [String], FastHashSet<&'a Capability>>,
}

impl<'a> ManifestGrantIndex<'a> {
    pub(crate) fn from_manifest(pm: &'a PackageManifest) -> Self {
        let mut by_prefix: FastHashMap<&'a [String], FastHashSet<&'a Capability>> =
            FastHashMap::default();
        by_prefix.reserve(pm.grants.len());
        for entry in &pm.grants {
            let set = by_prefix.entry(entry.target.as_slice()).or_default();
            for cap in &entry.capabilities {
                set.insert(cap);
            }
        }
        Self { by_prefix }
    }

    pub(crate) fn allows(&self, unit_path: &[String], cap: &Capability) -> bool {
        for len in 1..=unit_path.len() {
            if self
                .by_prefix
                .get(&unit_path[..len])
                .is_some_and(|caps| caps.contains(cap))
            {
                return true;
            }
        }
        false
    }
}

pub(crate) type FallbackCaps = Vec<Vec<(String, DirectCapabilityUse)>>;

pub(crate) fn build_decl_graph(
    entry_unit: UnitId,
    resolved: &ResolvedWorkspace,
    inputs: &[UnitGrantInput<'_>],
    interner: &StringInterner,
) -> (DenseMap<DefId, DeclNode>, FallbackCaps) {
    let mut decl_nodes = DenseMap::with_capacity(resolved.defs.len());
    let mut fallback = vec![Vec::new(); inputs.len()];

    for (u_idx, inp) in inputs.iter().enumerate() {
        let Some(unit_res) = resolved.units.get(inp.unit) else {
            continue;
        };
        let unit_dotted = inp.path.join(".");
        for &raw_id in inp.top_decls {
            let mut annots = Vec::new();
            let inner = unwrap_decl_annots(inp.arena, raw_id, &mut annots);
            let mut caps = Vec::new();
            let mut callees = Vec::new();
            for annot in &annots {
                collect_annot_caps(annot, inp.arena, interner, &mut caps);
            }
            collect_decl_subtree(
                inp.arena,
                inner,
                interner,
                Some(unit_res),
                Some(resolved),
                &mut caps,
                &mut callees,
            );
            let fallback_name = decl_display_name(inp.arena, inner, interner);
            let is_public = !decl_is_local(inp.arena, inner);
            let bound_defs = collect_bound_decl_defs(unit_res, inner, raw_id);
            if !bound_defs.is_empty() {
                insert_decl_nodes(
                    &bound_defs,
                    entry_unit,
                    inp.unit,
                    u_idx,
                    &unit_dotted,
                    &fallback_name,
                    is_public,
                    &caps,
                    &callees,
                    resolved,
                    interner,
                    &mut decl_nodes,
                );
            } else {
                for cap in caps {
                    fallback[u_idx].push((fallback_name.clone(), cap));
                }
            }
        }
    }
    (decl_nodes, fallback)
}

fn collect_bound_decl_defs(
    unit_res: &crate::lookup::UnitResolution,
    inner: zed_syntax::ast::DeclId,
    raw_id: zed_syntax::ast::DeclId,
) -> Vec<DefId> {
    let all_inner = unit_res.decl_all_defs(inner);
    if !all_inner.is_empty() {
        return all_inner.to_vec();
    }
    let all_raw = unit_res.decl_all_defs(raw_id);
    if !all_raw.is_empty() {
        return all_raw.to_vec();
    }
    unit_res
        .decl_def(inner)
        .or_else(|| unit_res.decl_def(raw_id))
        .into_iter()
        .collect()
}

#[expect(
    clippy::too_many_arguments,
    reason = "registers one DeclNode per named target bound by a top-level declaration"
)]
fn insert_decl_nodes(
    bound_defs: &[DefId],
    entry_unit: UnitId,
    unit: UnitId,
    unit_idx: usize,
    unit_dotted: &str,
    fallback_name: &str,
    is_public: bool,
    caps: &[DirectCapabilityUse],
    callees: &[DefId],
    resolved: &ResolvedWorkspace,
    interner: &StringInterner,
    decl_nodes: &mut DenseMap<DefId, DeclNode>,
) {
    for &def_id in bound_defs {
        let def_name = match resolved.defs.get(def_id) {
            Some(info) => interner.resolve_or_empty(info.name).to_owned(),
            None => fallback_name.to_owned(),
        };
        let qualified_name = if unit == entry_unit {
            def_name.clone()
        } else {
            format!("{unit_dotted}.{def_name}")
        };
        let _ = decl_nodes.insert(
            def_id,
            DeclNode {
                unit,
                unit_idx,
                name: def_name,
                qualified_name,
                is_public,
                direct_caps: caps.to_vec(),
                callees: callees.to_vec(),
            },
        );
    }
}

/// Condensed forward reachability graph built once in `O(V + E)` over reached defs/units.
pub(crate) struct ReachedCallDag {
    pub(crate) defs: Vec<DefId>,
    pub(crate) def_to_idx: DenseMap<DefId, u32>,
    pub(crate) adj: Vec<Vec<u32>>,
    pub(crate) scc: SccResult,
    pub(crate) unit_adj: Vec<Vec<usize>>,
    pub(crate) unit_scc: SccResult,
    pub(crate) has_dep_manifest: bool,
}

pub(crate) fn build_reached_call_dag(
    reached_parents: &DenseMap<DefId, Option<DefId>>,
    decl_nodes: &DenseMap<DefId, DeclNode>,
    inputs: &[UnitGrantInput<'_>],
    def_cap: usize,
    unit_count: usize,
) -> ReachedCallDag {
    let mut defs = Vec::new();
    let mut def_to_idx = DenseMap::with_capacity(def_cap);
    let mut has_dep_manifest = false;
    for (caller, _) in reached_parents.iter() {
        if let Some(node) = decl_nodes.get(caller) {
            let idx = u32::try_from(defs.len()).unwrap_or(u32::MAX);
            defs.push(caller);
            let _ = def_to_idx.insert(caller, idx);
            let inp = &inputs[node.unit_idx];
            if inp.is_dependency && inp.own_manifest.is_some() {
                has_dep_manifest = true;
            }
        }
    }

    let mut adj = vec![Vec::new(); defs.len()];
    let mut builder = DiGraphBuilder::with_nodes(defs.len());
    let mut unit_adj = vec![Vec::new(); unit_count];
    let mut unit_seen: FastHashSet<(usize, usize)> = FastHashSet::default();
    let mut u_builder = DiGraphBuilder::with_nodes(unit_count);

    for (u_ridx, &caller) in defs.iter().enumerate() {
        let Some(node) = decl_nodes.get(caller) else {
            continue;
        };
        for &callee in &node.callees {
            let Some(&v_ridx) = def_to_idx.get(callee) else {
                continue;
            };
            adj[u_ridx].push(v_ridx);
            builder.add_edge(
                NodeId(u32::try_from(u_ridx).unwrap_or(u32::MAX)),
                NodeId(v_ridx),
            );
            if let Some(cn) = decl_nodes.get(callee)
                && cn.unit != node.unit
                && node.unit.index() < unit_count
                && cn.unit.index() < unit_count
                && unit_seen.insert((node.unit.index(), cn.unit.index()))
            {
                unit_adj[node.unit.index()].push(cn.unit.index());
                u_builder.add_edge(NodeId(node.unit.0), NodeId(cn.unit.0));
            }
        }
    }

    ReachedCallDag {
        defs,
        def_to_idx,
        adj,
        scc: tarjan_scc(&builder.build()),
        unit_adj,
        unit_scc: tarjan_scc(&u_builder.build()),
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
