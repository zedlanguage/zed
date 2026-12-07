//! `O(V + E)` forward SCC/DAG denier propagation and `O(depth)` manifest grant
//! indexing backing [`crate::grants`].

use std::collections::{BTreeMap, VecDeque};

use zed_ds::{DenseMap, NodeId};
use zed_span::Span;

use crate::grants::{DeclNode, GrantCheckCtx, GrantViolation, UnitGrantInput, unit_needs_grant};
use crate::grants_graph::{CapGrantors, FallbackCaps, ReachedCallDag};
use crate::manifest::Capability;
use crate::model::{DefId, UnitId};

/// Compact `Copy` record of one denying ancestor package reaching a declaration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct DenierHit {
    pub(crate) unit_idx: usize,
    pub(crate) anc_def: DefId,
    pub(crate) via_pred: Option<DefId>,
}

/// Top-2 lexicographically smallest distinct-`package_id` deniers reaching a node.
pub(crate) type DenierPair = [Option<DenierHit>; 2];

pub(crate) fn pick_denier_for_pkg(
    pair: &DenierPair,
    target_pkg: u32,
    inputs: &[UnitGrantInput<'_>],
) -> Option<DenierHit> {
    for hit in pair.iter().flatten() {
        if inputs[hit.unit_idx].package_id != target_pkg {
            return Some(*hit);
        }
    }
    None
}

pub(crate) fn hit_key<'a>(
    h: DenierHit,
    inputs: &[UnitGrantInput<'_>],
    unit_paths: &'a [String],
) -> (&'a str, u32, u32) {
    (
        unit_paths[h.unit_idx].as_str(),
        inputs[h.unit_idx].package_id,
        h.anc_def.0,
    )
}

fn merge_denier_hit(
    pair: &mut DenierPair,
    cand: DenierHit,
    inputs: &[UnitGrantInput<'_>],
    unit_paths: &[String],
) {
    let cand_pkg = inputs[cand.unit_idx].package_id;
    let cand_k = hit_key(cand, inputs, unit_paths);
    for slot in pair.iter_mut() {
        if let Some(existing) = slot
            && inputs[existing.unit_idx].package_id == cand_pkg
        {
            if cand_k < hit_key(*existing, inputs, unit_paths) {
                *existing = cand;
                sort_pair(pair, inputs, unit_paths);
            }
            return;
        }
    }
    if pair[0].is_none() {
        pair[0] = Some(cand);
    } else if pair[1].is_none() {
        pair[1] = Some(cand);
        sort_pair(pair, inputs, unit_paths);
    } else if let Some(s1) = pair[1]
        && cand_k < hit_key(s1, inputs, unit_paths)
    {
        pair[1] = Some(cand);
        sort_pair(pair, inputs, unit_paths);
    }
}

fn sort_pair(pair: &mut DenierPair, inputs: &[UnitGrantInput<'_>], unit_paths: &[String]) {
    if let (Some(a), Some(b)) = (pair[0], pair[1])
        && hit_key(b, inputs, unit_paths) < hit_key(a, inputs, unit_paths)
    {
        pair.swap(0, 1);
    }
}

/// Propagates the 2 lexicographically smallest distinct-package deniers forward
/// through `dag` in `O(V + E)` using topological SCC order and acyclic
/// intra-SCC BFS so `via_pred` chains reconstruct exact witness paths.
pub(crate) fn propagate_deniers_decl(
    dag: &ReachedCallDag,
    unit_denies: &[bool],
    decl_nodes: &DenseMap<DefId, DeclNode>,
    inputs: &[UnitGrantInput<'_>],
    unit_paths: &[String],
) -> Vec<DenierPair> {
    let mut state: Vec<DenierPair> = vec![[None, None]; dag.defs.len()];
    let mut bfs_queue: VecDeque<usize> = VecDeque::new();

    for (comp_idx, comp) in dag.scc.components.iter().enumerate().rev() {
        let comp_u32 = u32::try_from(comp_idx).unwrap_or(u32::MAX);
        for &node in comp {
            let u = node.index();
            let def_u = dag.defs[u];
            if let Some(dn) = decl_nodes.get(def_u)
                && unit_denies[dn.unit_idx]
            {
                let self_hit = DenierHit {
                    unit_idx: dn.unit_idx,
                    anc_def: def_u,
                    via_pred: None,
                };
                merge_denier_hit(&mut state[u], self_hit, inputs, unit_paths);
            }
        }
        if comp.len() > 1 {
            propagate_intra_scc(
                comp,
                comp_u32,
                dag,
                inputs,
                unit_paths,
                &mut state,
                &mut bfs_queue,
            );
        }
        for &node in comp {
            let u = node.index();
            let def_u = dag.defs[u];
            let cur_pair = state[u];
            for &v_raw in &dag.adj[u] {
                let v = v_raw as usize;
                if dag.scc.component_of[v] == comp_u32 {
                    continue;
                }
                for hit in cur_pair.into_iter().flatten() {
                    let forwarded = DenierHit {
                        unit_idx: hit.unit_idx,
                        anc_def: hit.anc_def,
                        via_pred: Some(def_u),
                    };
                    merge_denier_hit(&mut state[v], forwarded, inputs, unit_paths);
                }
            }
        }
    }
    state
}

fn propagate_intra_scc(
    comp: &[NodeId],
    comp_u32: u32,
    dag: &ReachedCallDag,
    inputs: &[UnitGrantInput<'_>],
    unit_paths: &[String],
    state: &mut [DenierPair],
    queue: &mut VecDeque<usize>,
) {
    let mut comp_best: DenierPair = [None, None];
    for &node in comp {
        for hit in state[node.index()].into_iter().flatten() {
            merge_denier_hit(&mut comp_best, hit, inputs, unit_paths);
        }
    }
    for win in comp_best.into_iter().flatten() {
        let win_pkg = inputs[win.unit_idx].package_id;
        queue.clear();
        for &node in comp {
            let u = node.index();
            let holds_exact = state[u]
                .iter()
                .flatten()
                .any(|h| h.unit_idx == win.unit_idx && h.anc_def == win.anc_def);
            if holds_exact {
                queue.push_back(u);
            }
        }
        while let Some(u) = queue.pop_front() {
            let def_u = dag.defs[u];
            for &v_raw in &dag.adj[u] {
                let v = v_raw as usize;
                if dag.scc.component_of[v] != comp_u32 {
                    continue;
                }
                let already = state[v]
                    .iter()
                    .flatten()
                    .any(|h| inputs[h.unit_idx].package_id == win_pkg && h.anc_def == win.anc_def);
                if already {
                    continue;
                }
                let forwarded = DenierHit {
                    unit_idx: win.unit_idx,
                    anc_def: win.anc_def,
                    via_pred: Some(def_u),
                };
                merge_denier_hit(&mut state[v], forwarded, inputs, unit_paths);
                queue.push_back(v);
            }
        }
    }
}

/// Propagates the 2 smallest distinct-package unit deniers forward over the
/// reached unit graph in `O(V_u + E_u)` for unit-level fallback capabilities.
pub(crate) fn propagate_deniers_unit(
    dag: &ReachedCallDag,
    unit_denies: &[bool],
    unit_index: &DenseMap<UnitId, usize>,
    inputs: &[UnitGrantInput<'_>],
    unit_paths: &[String],
) -> Vec<[Option<usize>; 2]> {
    let mut state: Vec<[Option<usize>; 2]> = vec![[None, None]; dag.unit_adj.len()];
    for comp in dag.unit_scc.components.iter().rev() {
        let mut comp_best: [Option<usize>; 2] = [None, None];
        for &node in comp {
            let u = node.index();
            if let Some(&u_idx) = unit_index.get(UnitId(node.0))
                && unit_denies[u_idx]
            {
                merge_unit_denier(&mut state[u], u_idx, inputs, unit_paths);
            }
            for cand in state[u].into_iter().flatten() {
                merge_unit_denier(&mut comp_best, cand, inputs, unit_paths);
            }
        }
        for &node in comp {
            state[node.index()] = comp_best;
        }
        for &node in comp {
            let u = node.index();
            let cur = state[u];
            for &v in &dag.unit_adj[u] {
                for cand in cur.into_iter().flatten() {
                    merge_unit_denier(&mut state[v], cand, inputs, unit_paths);
                }
            }
        }
    }
    state
}

fn merge_unit_denier(
    pair: &mut [Option<usize>; 2],
    cand: usize,
    inputs: &[UnitGrantInput<'_>],
    unit_paths: &[String],
) {
    let cand_pkg = inputs[cand].package_id;
    let cand_k = (unit_paths[cand].as_str(), cand_pkg);
    for slot in pair.iter_mut() {
        if let Some(existing) = slot
            && inputs[*existing].package_id == cand_pkg
        {
            if cand_k < (unit_paths[*existing].as_str(), inputs[*existing].package_id) {
                *existing = cand;
                sort_unit_pair(pair, inputs, unit_paths);
            }
            return;
        }
    }
    if pair[0].is_none() {
        pair[0] = Some(cand);
    } else if pair[1].is_none() {
        pair[1] = Some(cand);
        sort_unit_pair(pair, inputs, unit_paths);
    } else if let Some(s1) = pair[1]
        && cand_k < (unit_paths[s1].as_str(), inputs[s1].package_id)
    {
        pair[1] = Some(cand);
        sort_unit_pair(pair, inputs, unit_paths);
    }
}

fn sort_unit_pair(pair: &mut [Option<usize>; 2], inputs: &[UnitGrantInput<'_>], paths: &[String]) {
    if let (Some(a), Some(b)) = (pair[0], pair[1])
        && (paths[b].as_str(), inputs[b].package_id) < (paths[a].as_str(), inputs[a].package_id)
    {
        pair.swap(0, 1);
    }
}

pub(crate) fn check_fallback_caps(
    entry_unit: UnitId,
    ctx: &GrantCheckCtx<'_>,
    unit_fallback_caps: &FallbackCaps,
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
    for &d in &ctx.dag.defs {
        if let Some(n) = ctx.decl_nodes.get(d)
            && n.unit.index() < reached_units.len()
        {
            reached_units[n.unit.index()] = true;
        }
    }

    let mut pending: BTreeMap<&Capability, Vec<(usize, &str, Span)>> = BTreeMap::new();
    for (u_idx, caps) in unit_fallback_caps.iter().enumerate() {
        let inp = &ctx.inputs[u_idx];
        let is_reached = reached_units
            .get(inp.unit.index())
            .copied()
            .unwrap_or(false);
        if !is_reached || !unit_needs_grant(inp, ctx.policy) {
            continue;
        }
        let unit_path = &ctx.unit_paths[u_idx];
        for (decl_name, cap_use) in caps {
            if !ctx.root_idx.allows(inp.path, &cap_use.capability) {
                violations.push(GrantViolation {
                    unit: inp.unit,
                    unit_path: unit_path.clone(),
                    capability: cap_use.capability.clone(),
                    decl_name: decl_name.clone(),
                    call_chain: vec![format!("{unit_path}.{decl_name}")],
                    span: cap_use.span,
                    denying_package: None,
                    suggested_grant_line: ctx
                        .active_root
                        .format_grant_addition(unit_path, &cap_use.capability),
                });
            } else if inp.is_dependency && ctx.dag.has_dep_manifest {
                pending.entry(&cap_use.capability).or_default().push((
                    u_idx,
                    decl_name.as_str(),
                    cap_use.span,
                ));
            }
        }
    }
    for (cap, entries) in pending {
        resolve_fallback_cap_entries(ctx, cap, entries, violations);
    }
}

fn resolve_fallback_cap_entries(
    ctx: &GrantCheckCtx<'_>,
    cap: &Capability,
    entries: Vec<(usize, &str, Span)>,
    violations: &mut Vec<GrantViolation>,
) {
    let grantors = CapGrantors::from_pkg_manifests(&ctx.pkg_manifests, cap);
    let mut buckets: BTreeMap<Vec<u32>, Vec<(usize, &str, Span)>> = BTreeMap::new();
    for item in entries {
        buckets
            .entry(grantors.allow_key(ctx.inputs[item.0].path))
            .or_default()
            .push(item);
    }
    if buckets.len() > ctx.pkg_indices.len() {
        let all_items: Vec<(usize, &str, Span)> = buckets.into_values().flatten().collect();
        resolve_fallback_per_pkg(ctx, cap, &all_items, violations);
        return;
    }
    for bucket in buckets.into_values() {
        let rep_path = ctx.inputs[bucket[0].0].path;
        let pkg_denies: Vec<bool> = ctx
            .pkg_indices
            .iter()
            .map(|idx| !idx.allows(rep_path, cap))
            .collect();
        if !pkg_denies.iter().any(|&d| d) {
            continue;
        }
        let unit_denies: Vec<bool> = ctx
            .unit_pkg
            .iter()
            .map(|p| p.is_some_and(|slot| pkg_denies[slot]))
            .collect();
        let u_state = propagate_deniers_unit(
            ctx.dag,
            &unit_denies,
            ctx.unit_index,
            ctx.inputs,
            &ctx.unit_paths,
        );
        for (u_idx, decl_name, span) in bucket {
            let inp = &ctx.inputs[u_idx];
            let denying = u_state
                .get(inp.unit.index())
                .into_iter()
                .flatten()
                .flatten()
                .find(|&&d| ctx.inputs[d].package_id != inp.package_id)
                .copied();
            if let Some(d_idx) = denying {
                push_fallback_violation(ctx, u_idx, cap, decl_name, span, d_idx, violations);
            }
        }
    }
}

fn resolve_fallback_per_pkg(
    ctx: &GrantCheckCtx<'_>,
    cap: &Capability,
    entries: &[(usize, &str, Span)],
    violations: &mut Vec<GrantViolation>,
) {
    let mut best_denier: Vec<Option<usize>> = vec![None; entries.len()];
    for (p_slot, idx) in ctx.pkg_indices.iter().enumerate() {
        let any_denied = entries
            .iter()
            .any(|&(u_idx, _, _)| !idx.allows(ctx.inputs[u_idx].path, cap));
        if !any_denied {
            continue;
        }
        let unit_denies: Vec<bool> = ctx.unit_pkg.iter().map(|&p| p == Some(p_slot)).collect();
        let u_state = propagate_deniers_unit(
            ctx.dag,
            &unit_denies,
            ctx.unit_index,
            ctx.inputs,
            &ctx.unit_paths,
        );
        for (i, &(u_idx, _, _)) in entries.iter().enumerate() {
            let inp = &ctx.inputs[u_idx];
            if idx.allows(inp.path, cap) {
                continue;
            }
            if let Some(d_idx) = u_state
                .get(inp.unit.index())
                .into_iter()
                .flatten()
                .flatten()
                .find(|&&d| ctx.inputs[d].package_id != inp.package_id)
                .copied()
            {
                let d_k = (ctx.unit_paths[d_idx].as_str(), ctx.inputs[d_idx].package_id);
                let replace = best_denier[i].is_none_or(|cur| {
                    d_k < (ctx.unit_paths[cur].as_str(), ctx.inputs[cur].package_id)
                });
                if replace {
                    best_denier[i] = Some(d_idx);
                }
            }
        }
    }
    for (i, &(u_idx, decl_name, span)) in entries.iter().enumerate() {
        if let Some(d_idx) = best_denier[i] {
            push_fallback_violation(ctx, u_idx, cap, decl_name, span, d_idx, violations);
        }
    }
}

fn push_fallback_violation(
    ctx: &GrantCheckCtx<'_>,
    u_idx: usize,
    cap: &Capability,
    decl_name: &str,
    span: Span,
    d_idx: usize,
    violations: &mut Vec<GrantViolation>,
) {
    let inp = &ctx.inputs[u_idx];
    let unit_path = &ctx.unit_paths[u_idx];
    violations.push(GrantViolation {
        unit: inp.unit,
        unit_path: unit_path.clone(),
        capability: cap.clone(),
        decl_name: decl_name.to_owned(),
        call_chain: vec![format!("{unit_path}.{decl_name}")],
        span,
        denying_package: Some(ctx.unit_paths[d_idx].clone()),
        suggested_grant_line: ctx.active_root.format_grant_addition(unit_path, cap),
    });
}
