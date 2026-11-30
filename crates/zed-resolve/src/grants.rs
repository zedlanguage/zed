//! Explicit capability extraction and transitive call-DAG grant verification (`R2-03`).
//!
//! Performs `O(V + E)` reachability and condensed-SCC forward denier
//! propagation over `zed_ds::DenseMap` tables from program entry points (`main`
//! or all public exports for a library), verifying that every reached capability
//! is explicitly granted by both the root manifest and every distinct
//! intermediate dependency package manifest along any reached call path (most
//! restrictive wins; same-package siblings need no self-grant from their own
//! package manifest).

use std::collections::BTreeMap;

use zed_ds::DenseMap;
use zed_intern::StringInterner;
use zed_span::Span;
use zed_syntax::ast::{AstArena, DeclId};

use crate::grants_dp::{
    DenierPair, check_fallback_caps, collect_mentioned_prefixes, pick_denier_for_pkg,
    propagate_deniers_decl, reconstruct_dp_chain, unit_prefix_signature,
};
use crate::grants_graph::{
    ManifestGrantIndex, ReachedCallDag, bfs_reached_parents, build_decl_graph,
    build_reached_call_dag, collect_entry_roots, reconstruct_chain,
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

pub(crate) struct GrantCheckCtx<'a> {
    pub(crate) policy: GrantPolicy,
    pub(crate) active_root: &'a PackageManifest,
    pub(crate) root_idx: ManifestGrantIndex<'a>,
    pub(crate) dep_indices: Vec<Option<ManifestGrantIndex<'a>>>,
    pub(crate) all_manifest_units: Vec<bool>,
    pub(crate) unit_paths: Vec<String>,
    pub(crate) reached_parents: &'a DenseMap<DefId, Option<DefId>>,
    pub(crate) decl_nodes: &'a DenseMap<DefId, DeclNode>,
    pub(crate) dag: &'a ReachedCallDag,
    pub(crate) unit_index: &'a DenseMap<UnitId, usize>,
    pub(crate) inputs: &'a [UnitGrantInput<'a>],
}

/// Verifies explicit capability grants along the multi-unit reached call DAG
/// in `O(V + E)` using dense-table reachability and forward SCC propagation.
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
    let dag = build_reached_call_dag(&reached_parents, &decl_nodes, inputs, def_cap, graph.len());

    let empty_manifest = PackageManifest::default();
    let active_root = root_manifest.unwrap_or(&empty_manifest);
    let dep_indices: Vec<Option<ManifestGrantIndex<'_>>> = inputs
        .iter()
        .map(|i| {
            (i.is_dependency)
                .then_some(i.own_manifest)
                .flatten()
                .map(ManifestGrantIndex::from_manifest)
        })
        .collect();
    let all_manifest_units: Vec<bool> = dep_indices.iter().map(Option::is_some).collect();
    let unit_paths: Vec<String> = inputs.iter().map(|i| i.path.join(".")).collect();

    let ctx = GrantCheckCtx {
        policy,
        active_root,
        root_idx: ManifestGrantIndex::from_manifest(active_root),
        dep_indices,
        all_manifest_units,
        unit_paths,
        reached_parents: &reached_parents,
        decl_nodes: &decl_nodes,
        dag: &dag,
        unit_index: &unit_index,
        inputs,
    };

    let mut violations = Vec::new();
    check_reached_decl_caps(&ctx, &mut violations);
    check_fallback_caps(
        entry_unit,
        &ctx,
        &unit_fallback_caps,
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

type PrefixSig<'a> = Vec<&'a [String]>;

struct PendingDeclCap {
    def_id: DefId,
    unit_idx: usize,
    spans: Vec<Span>,
}

fn check_reached_decl_caps(ctx: &GrantCheckCtx<'_>, violations: &mut Vec<GrantViolation>) {
    let mut pending: BTreeMap<&Capability, Vec<PendingDeclCap>> = BTreeMap::new();
    for &def_id in &ctx.dag.defs {
        let Some(node) = ctx.decl_nodes.get(def_id) else {
            continue;
        };
        if node.direct_caps.is_empty() {
            continue;
        }
        let inp = &ctx.inputs[node.unit_idx];
        if !unit_needs_grant(inp, ctx.policy) {
            continue;
        }
        let mut spans_by_cap: BTreeMap<&Capability, Vec<Span>> = BTreeMap::new();
        for cap_use in &node.direct_caps {
            spans_by_cap
                .entry(&cap_use.capability)
                .or_default()
                .push(cap_use.span);
        }
        for (cap, spans) in spans_by_cap {
            if !ctx.root_idx.allows(inp.path, cap) {
                let chain = reconstruct_chain(def_id, ctx.reached_parents, ctx.decl_nodes);
                push_decl_violations(ctx, node, cap, &spans, chain, None, violations);
            } else if inp.is_dependency && ctx.dag.has_dep_manifest {
                pending.entry(cap).or_default().push(PendingDeclCap {
                    def_id,
                    unit_idx: node.unit_idx,
                    spans,
                });
            }
        }
    }
    if pending.is_empty() {
        return;
    }

    let global_anc = propagate_deniers_decl(
        ctx.dag,
        &ctx.all_manifest_units,
        ctx.decl_nodes,
        ctx.inputs,
        &ctx.unit_paths,
    );
    for (cap, targets) in pending {
        resolve_cap_targets_with_dp(ctx, cap, &targets, &global_anc, violations);
    }
}

fn resolve_cap_targets_with_dp(
    ctx: &GrantCheckCtx<'_>,
    cap: &Capability,
    targets: &[PendingDeclCap],
    global_anc: &[DenierPair],
    violations: &mut Vec<GrantViolation>,
) {
    let mentioned = collect_mentioned_prefixes(ctx.inputs, &ctx.all_manifest_units, cap);
    let mut buckets: BTreeMap<PrefixSig<'_>, Vec<&PendingDeclCap>> = BTreeMap::new();

    for entry in targets {
        let Some(&ridx) = ctx.dag.def_to_idx.get(entry.def_id) else {
            continue;
        };
        let inp = &ctx.inputs[entry.unit_idx];
        let Some(best) =
            pick_denier_for_pkg(&global_anc[ridx as usize], inp.package_id, ctx.inputs)
        else {
            continue;
        };
        if !dep_allows(ctx, best.unit_idx, inp.path, cap) {
            emit_dp_violation(
                ctx,
                entry.def_id,
                cap,
                &entry.spans,
                best.unit_idx,
                global_anc,
                violations,
            );
            continue;
        }
        buckets
            .entry(unit_prefix_signature(inp.path, &mentioned))
            .or_default()
            .push(entry);
    }

    for bucket_targets in buckets.into_values() {
        let rep_path = ctx.inputs[bucket_targets[0].unit_idx].path;
        let unit_denies: Vec<bool> = (0..ctx.inputs.len())
            .map(|u| ctx.all_manifest_units[u] && !dep_allows(ctx, u, rep_path, cap))
            .collect();
        if !unit_denies.iter().any(|&d| d) {
            continue;
        }
        let state = propagate_deniers_decl(
            ctx.dag,
            &unit_denies,
            ctx.decl_nodes,
            ctx.inputs,
            &ctx.unit_paths,
        );
        for entry in bucket_targets {
            if let Some(&ridx) = ctx.dag.def_to_idx.get(entry.def_id)
                && let Some(hit) = pick_denier_for_pkg(
                    &state[ridx as usize],
                    ctx.inputs[entry.unit_idx].package_id,
                    ctx.inputs,
                )
            {
                emit_dp_violation(
                    ctx,
                    entry.def_id,
                    cap,
                    &entry.spans,
                    hit.unit_idx,
                    &state,
                    violations,
                );
            }
        }
    }
}

fn emit_dp_violation(
    ctx: &GrantCheckCtx<'_>,
    def_id: DefId,
    cap: &Capability,
    spans: &[Span],
    denying_unit_idx: usize,
    state: &[DenierPair],
    violations: &mut Vec<GrantViolation>,
) {
    let Some(node) = ctx.decl_nodes.get(def_id) else {
        return;
    };
    let denying_pkg_id = ctx.inputs[denying_unit_idx].package_id;
    let chain = reconstruct_dp_chain(
        def_id,
        denying_pkg_id,
        state,
        &ctx.dag.def_to_idx,
        ctx.reached_parents,
        ctx.decl_nodes,
        ctx.inputs,
    );
    push_decl_violations(
        ctx,
        node,
        cap,
        spans,
        chain,
        Some(ctx.unit_paths[denying_unit_idx].clone()),
        violations,
    );
}

fn push_decl_violations(
    ctx: &GrantCheckCtx<'_>,
    node: &DeclNode,
    cap: &Capability,
    spans: &[Span],
    call_chain: Vec<String>,
    denying_package: Option<String>,
    violations: &mut Vec<GrantViolation>,
) {
    let unit_path = &ctx.unit_paths[node.unit_idx];
    let suggested = ctx.active_root.format_grant_addition(unit_path, cap);
    for &span in spans {
        violations.push(GrantViolation {
            unit: node.unit,
            unit_path: unit_path.clone(),
            capability: cap.clone(),
            decl_name: node.name.clone(),
            call_chain: call_chain.clone(),
            span,
            denying_package: denying_package.clone(),
            suggested_grant_line: suggested.clone(),
        });
    }
}

pub(crate) fn dep_allows(
    ctx: &GrantCheckCtx<'_>,
    dep_u_idx: usize,
    target_path: &[String],
    cap: &Capability,
) -> bool {
    ctx.dep_indices[dep_u_idx]
        .as_ref()
        .is_some_and(|idx| idx.allows(target_path, cap))
}

pub(crate) fn unit_needs_grant(inp: &UnitGrantInput<'_>, policy: GrantPolicy) -> bool {
    if inp.is_prelude {
        return false;
    }
    match policy {
        GrantPolicy::DependenciesOnly => inp.is_dependency,
        GrantPolicy::AllNonPrelude => true,
    }
}
