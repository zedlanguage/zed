//! Explicit capability extraction and transitive call-DAG grant verification (`R2-03`).
//!
//! Performs `O(V + E)` reachability traversal over `zed_ds::DenseMap` tables
//! from program entry points (`main` or all public exports for a library) and
//! verifies that every reached capability is explicitly granted by both the
//! root manifest and every distinct intermediate dependency package manifest
//! along any reached call path (most restrictive wins; same-package siblings
//! need no self-grant from their own package manifest).

use std::collections::VecDeque;

use zed_ds::DenseMap;
use zed_intern::StringInterner;
use zed_span::Span;
use zed_syntax::ast::{AstArena, DeclId};

use crate::grants_graph::{
    ReachedRevGraph, RevBfsScratch, bfs_reached_parents, build_reached_rev_graph,
    collect_entry_roots, reconstruct_chain, reconstruct_denying_chain,
};
use crate::grants_scan::{
    collect_annot_caps, collect_decl_subtree, decl_display_name, decl_is_local, unwrap_decl_annots,
};
use crate::lookup::ResolvedWorkspace;
use crate::manifest::{Capability, PackageManifest};
use crate::model::{DefId, UnitId};
use crate::units::UnitGraph;

/// Policy governing which units must carry explicit manifest capability grants.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum GrantPolicy {
    /// Only dependency units (units under another package root) require explicit grants.
    DependenciesOnly,
    /// All non-prelude units (root package and dependencies alike) require explicit grants.
    #[default]
    AllNonPrelude,
}

/// Per-unit input bundle supplied to [`check_package_grants`].
#[derive(Clone, Copy, Debug)]
pub struct UnitGrantInput<'a> {
    /// Unit handle inside [`UnitGraph`].
    pub unit: UnitId,
    /// Full dotted unit path segments (`["vendor", "geo"]`).
    pub path: &'a [String],
    /// Parsed AST arena for this unit.
    pub arena: &'a AstArena,
    /// Top-level declarations of this unit.
    pub top_decls: &'a [DeclId],
    /// Owning package manifest (for nested dependencies with their own `zed.manifest`).
    pub own_manifest: Option<&'a PackageManifest>,
    /// Canonical owning package identifier (`0` = root package, `1..` = distinct dependencies).
    pub package_id: u32,
    /// `true` when this unit belongs to a dependency package rather than the root package.
    pub is_dependency: bool,
    /// `true` when this unit is part of the configured prelude (exempt from grant checks).
    pub is_prelude: bool,
}

/// Direct capability demand discovered inside a single declaration.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DirectCapabilityUse {
    /// Capability demanded by the expression, push target, or annotation.
    pub capability: Capability,
    /// Source span of the capability-demanding construct.
    pub span: Span,
}

/// Structured violation reported when reached code uses an ungranted capability.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GrantViolation {
    /// Unit containing the offending capability use.
    pub unit: UnitId,
    /// Dotted path of `unit` (`"vendor.geo"`).
    pub unit_path: String,
    /// Capability that lacked an explicit grant.
    pub capability: Capability,
    /// Enclosing top-level declaration name.
    pub decl_name: String,
    /// Reachability call chain from entry root (`["main", "geo.area"]`).
    pub call_chain: Vec<String>,
    /// Primary source span of the capability use.
    pub span: Span,
    /// Optional name of an intermediate package whose manifest refused the transitive grant.
    pub denying_package: Option<String>,
    /// Verified canonical `grants = "...";` manifest line adding the missing grant.
    pub suggested_grant_line: String,
}

#[derive(Clone, Debug)]
pub(crate) struct DeclNode {
    pub(crate) unit: UnitId,
    pub(crate) unit_idx: usize,
    pub(crate) name: String,
    pub(crate) qualified_name: String,
    pub(crate) is_public: bool,
    pub(crate) direct_caps: Vec<DirectCapabilityUse>,
    pub(crate) callees: Vec<DefId>,
}

pub use crate::grants_scan::scan_unit_direct_capabilities;

/// Verifies explicit capability grants along the multi-unit reached call DAG
/// in `O(V + E)` using dense-table reachability from `entry_unit` roots.
#[must_use]
pub fn check_package_grants(
    entry_unit: UnitId,
    root_manifest: Option<&PackageManifest>,
    policy: GrantPolicy,
    graph: &UnitGraph,
    resolved: &ResolvedWorkspace,
    inputs: &[UnitGrantInput<'_>],
    interner: &StringInterner,
) -> Vec<GrantViolation> {
    let mut unit_index: DenseMap<UnitId, usize> = DenseMap::with_capacity(graph.len());
    for (i, inp) in inputs.iter().enumerate() {
        let _ = unit_index.insert(inp.unit, i);
    }

    let (decl_nodes, unit_fallback_caps) = build_decl_graph(entry_unit, resolved, inputs, interner);
    let roots = collect_entry_roots(entry_unit, &decl_nodes);
    let def_cap = resolved.defs.len();
    let reached_parents = bfs_reached_parents(&roots, &decl_nodes, def_cap);
    let rev = build_reached_rev_graph(&reached_parents, &decl_nodes, inputs, def_cap, graph.len());

    let empty_manifest = PackageManifest::default();
    let active_root = root_manifest.unwrap_or(&empty_manifest);
    let mut violations = Vec::new();
    check_reached_decl_caps(
        policy,
        active_root,
        &reached_parents,
        &decl_nodes,
        &rev,
        inputs,
        def_cap,
        &mut violations,
    );
    check_fallback_caps(
        entry_unit,
        policy,
        active_root,
        &reached_parents,
        &decl_nodes,
        &unit_fallback_caps,
        &rev,
        &unit_index,
        inputs,
        graph.len(),
        &mut violations,
    );
    violations.sort_by(|a, b| {
        (a.span, a.unit_path.as_str(), &a.capability).cmp(&(
            b.span,
            b.unit_path.as_str(),
            &b.capability,
        ))
    });
    violations
        .dedup_by(|a, b| a.unit == b.unit && a.span == b.span && a.capability == b.capability);
    violations
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks capability demands on reached declarations against transitive package manifests"
)]
fn check_reached_decl_caps(
    policy: GrantPolicy,
    active_root: &PackageManifest,
    reached_parents: &DenseMap<DefId, Option<DefId>>,
    decl_nodes: &DenseMap<DefId, DeclNode>,
    rev: &ReachedRevGraph,
    inputs: &[UnitGrantInput<'_>],
    def_cap: usize,
    violations: &mut Vec<GrantViolation>,
) {
    let mut scratch = RevBfsScratch::new(def_cap);
    for (def_id, _) in reached_parents.iter() {
        let Some(node) = decl_nodes.get(def_id) else {
            continue;
        };
        if node.direct_caps.is_empty() {
            continue;
        }
        let inp = &inputs[node.unit_idx];
        if !unit_needs_grant(inp, policy) {
            continue;
        }
        for cap_use in &node.direct_caps {
            if let Some((denying, denying_def)) = check_decl_cap_chain(
                def_id,
                inp,
                &cap_use.capability,
                active_root,
                rev,
                decl_nodes,
                inputs,
                &mut scratch,
            ) {
                let unit_path = inp.path.join(".");
                let call_chain = match denying_def {
                    Some(anc) => reconstruct_denying_chain(
                        anc,
                        def_id,
                        reached_parents,
                        &scratch.next_hop,
                        decl_nodes,
                    ),
                    None => reconstruct_chain(def_id, reached_parents, decl_nodes),
                };
                violations.push(GrantViolation {
                    unit: node.unit,
                    unit_path: unit_path.clone(),
                    capability: cap_use.capability.clone(),
                    decl_name: node.name.clone(),
                    call_chain,
                    span: cap_use.span,
                    denying_package: denying,
                    suggested_grant_line: active_root
                        .format_grant_addition(&unit_path, &cap_use.capability),
                });
            }
        }
    }
}

type FallbackCaps = Vec<Vec<(String, DirectCapabilityUse)>>;

fn build_decl_graph(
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
            let name = decl_display_name(inp.arena, inner, interner);
            let is_public = !decl_is_local(inp.arena, inner);
            if let Some(def_id) = unit_res
                .decl_def(inner)
                .or_else(|| unit_res.decl_def(raw_id))
            {
                let qualified_name = if inp.unit == entry_unit {
                    name.clone()
                } else {
                    format!("{unit_dotted}.{name}")
                };
                let _ = decl_nodes.insert(
                    def_id,
                    DeclNode {
                        unit: inp.unit,
                        unit_idx: u_idx,
                        name,
                        qualified_name,
                        is_public,
                        direct_caps: caps,
                        callees,
                    },
                );
            } else {
                for cap in caps {
                    fallback[u_idx].push((name.clone(), cap));
                }
            }
        }
    }
    (decl_nodes, fallback)
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks unit-level fallback capability demands against the reached call DAG"
)]
fn check_fallback_caps(
    entry_unit: UnitId,
    policy: GrantPolicy,
    active_root: &PackageManifest,
    reached_parents: &DenseMap<DefId, Option<DefId>>,
    decl_nodes: &DenseMap<DefId, DeclNode>,
    unit_fallback_caps: &FallbackCaps,
    rev: &ReachedRevGraph,
    unit_index: &DenseMap<UnitId, usize>,
    inputs: &[UnitGrantInput<'_>],
    unit_count: usize,
    violations: &mut Vec<GrantViolation>,
) {
    if unit_fallback_caps.iter().all(Vec::is_empty) {
        return;
    }
    let mut reached_units = vec![false; unit_count];
    if entry_unit.index() < reached_units.len() {
        reached_units[entry_unit.index()] = true;
    }
    for (d, _) in reached_parents.iter() {
        if let Some(n) = decl_nodes.get(d)
            && n.unit.index() < reached_units.len()
        {
            reached_units[n.unit.index()] = true;
        }
    }
    let mut unit_stamp = vec![0u32; unit_count];
    let mut cur_stamp = 0u32;
    let mut queue = VecDeque::new();

    for (u_idx, caps) in unit_fallback_caps.iter().enumerate() {
        let inp = &inputs[u_idx];
        let is_reached = reached_units
            .get(inp.unit.index())
            .copied()
            .unwrap_or(false);
        if !is_reached || !unit_needs_grant(inp, policy) {
            continue;
        }
        let unit_path = inp.path.join(".");
        for (decl_name, cap_use) in caps {
            cur_stamp = cur_stamp.wrapping_add(1);
            if let Some(denying) = check_unit_cap_chain(
                inp,
                &cap_use.capability,
                active_root,
                rev,
                unit_index,
                inputs,
                &mut unit_stamp,
                cur_stamp,
                &mut queue,
            ) {
                violations.push(GrantViolation {
                    unit: inp.unit,
                    unit_path: unit_path.clone(),
                    capability: cap_use.capability.clone(),
                    decl_name: decl_name.clone(),
                    call_chain: vec![format!("{unit_path}.{decl_name}")],
                    span: cap_use.span,
                    denying_package: denying,
                    suggested_grant_line: active_root
                        .format_grant_addition(&unit_path, &cap_use.capability),
                });
            }
        }
    }
}

fn unit_needs_grant(inp: &UnitGrantInput<'_>, policy: GrantPolicy) -> bool {
    if inp.is_prelude {
        return false;
    }
    match policy {
        GrantPolicy::DependenciesOnly => inp.is_dependency,
        GrantPolicy::AllNonPrelude => true,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks root manifest plus all reached intermediate dependency manifests via stamp BFS"
)]
fn check_decl_cap_chain(
    target_def: DefId,
    target: &UnitGrantInput<'_>,
    cap: &Capability,
    root_manifest: &PackageManifest,
    rev: &ReachedRevGraph,
    decl_nodes: &DenseMap<DefId, DeclNode>,
    inputs: &[UnitGrantInput<'_>],
    scratch: &mut RevBfsScratch,
) -> Option<(Option<String>, Option<DefId>)> {
    if !root_manifest.granted_for_unit(target.path).contains(cap) {
        return Some((None, None));
    }
    if !target.is_dependency || !rev.has_dep_manifest {
        return None;
    }
    scratch.cur_stamp = scratch.cur_stamp.wrapping_add(1);
    let st = scratch.cur_stamp;
    scratch.queue.clear();
    let tidx = target_def.index();
    if tidx < scratch.stamp.len() {
        scratch.stamp[tidx] = st;
        scratch.next_hop[tidx] = None;
    }
    scratch.queue.push_back(target_def);

    let mut best: Option<(String, DefId)> = None;
    while let Some(cur) = scratch.queue.pop_front() {
        let Some(preds) = rev.rev_decl.get(cur.index()) else {
            continue;
        };
        for &anc in preds {
            let aidx = anc.index();
            if aidx >= scratch.stamp.len() || scratch.stamp[aidx] == st {
                continue;
            }
            scratch.stamp[aidx] = st;
            scratch.next_hop[aidx] = Some(cur);
            scratch.queue.push_back(anc);
            if let Some(anc_node) = decl_nodes.get(anc) {
                let parent = &inputs[anc_node.unit_idx];
                if parent.is_dependency
                    && parent.package_id != target.package_id
                    && let Some(pm) = parent.own_manifest
                    && !pm.granted_for_unit(target.path).contains(cap)
                {
                    let name = parent.path.join(".");
                    if best.as_ref().is_none_or(|(b, _)| name < *b) {
                        best = Some((name, anc));
                    }
                }
            }
        }
    }
    best.map(|(name, anc)| (Some(name), Some(anc)))
}

#[expect(
    clippy::too_many_arguments,
    reason = "checks root and reached unit-level intermediate manifests for fallback capabilities"
)]
fn check_unit_cap_chain(
    target: &UnitGrantInput<'_>,
    cap: &Capability,
    root_manifest: &PackageManifest,
    rev: &ReachedRevGraph,
    unit_index: &DenseMap<UnitId, usize>,
    inputs: &[UnitGrantInput<'_>],
    unit_stamp: &mut [u32],
    st: u32,
    queue: &mut VecDeque<UnitId>,
) -> Option<Option<String>> {
    if !root_manifest.granted_for_unit(target.path).contains(cap) {
        return Some(None);
    }
    if !target.is_dependency || !rev.has_dep_manifest {
        return None;
    }
    queue.clear();
    if target.unit.index() < unit_stamp.len() {
        unit_stamp[target.unit.index()] = st;
    }
    queue.push_back(target.unit);
    let mut best: Option<String> = None;
    while let Some(cur) = queue.pop_front() {
        let Some(preds) = rev.rev_unit.get(cur.index()) else {
            continue;
        };
        for &anc in preds {
            let aidx = anc.index();
            if aidx >= unit_stamp.len() || unit_stamp[aidx] == st {
                continue;
            }
            unit_stamp[aidx] = st;
            queue.push_back(anc);
            if let Some(&p_idx) = unit_index.get(anc) {
                let parent = &inputs[p_idx];
                if parent.is_dependency
                    && parent.package_id != target.package_id
                    && let Some(pm) = parent.own_manifest
                    && !pm.granted_for_unit(target.path).contains(cap)
                {
                    let name = parent.path.join(".");
                    if best.as_deref().is_none_or(|b| name.as_str() < b) {
                        best = Some(name);
                    }
                }
            }
        }
    }
    best.map(Some)
}
