//! Strictly iterative `O(S + D + R)` builder for [`crate::scope_graph::ScopeGraph`].

#![forbid(unsafe_code)]

use std::cmp::Reverse;
use std::collections::BTreeSet;

use zed_ds::Arena;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::{StringInterner, SymId};

use crate::imports::extract_imports_from_ast;
use crate::lookup::{UnitResolution, WorkspaceUnitInput, resolve_single_in_env};
use crate::model::{
    DefId, DefInfo, DefKind, Namespace, Resolution, ResolveError, Scope, ScopeId, ScopeKind, UnitId,
};
use crate::prelude::PreludeConfig;
use crate::prelude_load::UnitPreludeSource;
use crate::scope_graph::{
    ScopeBindingSlot, ScopeDeclEdge, ScopeEdgeKind, ScopeGraph, ScopeImportEdge, ScopeRefRecord,
    ScopeUnitAliasEdge, SymRefEntry, def_namespace,
};
use crate::scopes::LexicalEnv;
use crate::units::UnitGraph;

/// Resolves a single unit in a caller-seeded [`LexicalEnv`] with optional
/// wildcard/prelude [`UnitId`]s, building its immutable [`ScopeGraph`].
#[must_use]
pub fn resolve_unit_in_env(
    input: WorkspaceUnitInput<'_>,
    interner: &StringInterner,
    prelude: &PreludeConfig,
    units: &UnitGraph,
    wildcard_units: &[UnitId],
    mut env: LexicalEnv,
) -> crate::ResolvedUnit {
    let imports = units
        .unit(input.unit)
        .filter(|u| !u.imports.is_empty())
        .map_or_else(
            || extract_imports_from_ast(input.arena, input.top_decls),
            |u| u.imports.clone(),
        );
    let prelude_src = if wildcard_units.is_empty() {
        UnitPreludeSource::Config(prelude)
    } else {
        UnitPreludeSource::Units(wildcard_units)
    };
    let (mut unit_res, ref_records) =
        resolve_single_in_env(input, &imports, interner, units, prelude_src, &mut env);
    unit_res.errors.sort_by_key(ResolveError::sort_key);
    let mut scope_graph = build_scope_graph(
        unit_res.root_scope,
        &env.defs,
        &env.scopes,
        &env.sg_log.import_edges,
        &env.sg_log.unit_alias_edges,
        &ref_records,
    );
    let foreign_nodes = crate::scope_graph_foreign::extract_foreign_scope_nodes(
        input.arena,
        input.top_decls,
        |d| unit_res.decl_def(d),
        &env.defs,
        interner,
    );
    scope_graph.attach_foreign_nodes(foreign_nodes);
    UnitResolution::into_resolved(input.unit, env, scope_graph, unit_res)
}

pub(crate) fn build_scope_graph(
    root_scope: ScopeId,
    defs: &Arena<DefId, DefInfo>,
    scopes: &Arena<ScopeId, Scope>,
    import_edges: &[ScopeImportEdge],
    unit_alias_edges: &[ScopeUnitAliasEdge],
    ref_records: &[ScopeRefRecord],
) -> ScopeGraph {
    let s_len = scopes.len();
    if s_len == 0 {
        return ScopeGraph::default();
    }
    let mut parents = Vec::with_capacity(s_len);
    for (_, sc) in scopes.iter_enumerated() {
        parents.push(sc.parent);
    }
    let (depths, tin, tout, dfs_order) = compute_euler_tour(&parents);
    let span_segments = build_span_segments(root_scope, scopes, &depths);

    let mut graph = ScopeGraph {
        root_scope,
        parents,
        depths,
        tin,
        tout,
        span_segments,
        ..ScopeGraph::default()
    };
    populate_edges_and_indices(
        &mut graph,
        defs,
        scopes,
        &dfs_order,
        import_edges,
        unit_alias_edges,
        ref_records,
    );
    graph
}

fn populate_edges_and_indices(
    graph: &mut ScopeGraph,
    defs: &Arena<DefId, DefInfo>,
    scopes: &Arena<ScopeId, Scope>,
    dfs_order: &[ScopeId],
    import_edges: &[ScopeImportEdge],
    unit_alias_edges: &[ScopeUnitAliasEdge],
    ref_records: &[ScopeRefRecord],
) {
    let s_len = scopes.len();
    let (imp_off, imp_flat) = bucket_by_scope(s_len, import_edges, |e| e.scope);
    let (ua_off, ua_flat) = bucket_by_scope(s_len, unit_alias_edges, |e| e.scope);
    graph.unit_alias_offsets = ua_off;
    graph.unit_aliases = ua_flat.into_iter().map(|e| (e.alias, e.unit)).collect();

    graph.scope_edge_offsets = Vec::with_capacity(s_len + 1);
    graph.scope_edges = Vec::with_capacity(defs.len().saturating_add(imp_flat.len()));
    for (sid, sc) in scopes.iter_enumerated() {
        let s_idx = sid.index();
        let direct_edge = if sc.kind == ScopeKind::Prelude {
            ScopeEdgeKind::Wildcard
        } else {
            ScopeEdgeKind::Decl
        };
        let edge_start = graph.scope_edges.len();
        graph
            .scope_edge_offsets
            .push(u32::try_from(edge_start).unwrap_or(u32::MAX));
        for &def_id in &sc.defs {
            let Some(info) = defs.get(def_id) else {
                continue;
            };
            if let DefKind::Field { owner } = info.kind {
                graph
                    .struct_fields
                    .insert((owner, info.name), (def_id, info.span));
                continue;
            }
            graph.scope_edges.push(ScopeDeclEdge {
                name: info.name,
                namespace: def_namespace(info.kind),
                edge: direct_edge,
                def_id,
            });
        }
        let istart = imp_off[s_idx] as usize;
        let iend = imp_off[s_idx + 1] as usize;
        for imp in &imp_flat[istart..iend] {
            graph.scope_edges.push(ScopeDeclEdge {
                name: imp.name,
                namespace: imp.namespace,
                edge: imp.edge,
                def_id: imp.def_id,
            });
        }
        if istart < iend {
            let slice = &mut graph.scope_edges[edge_start..];
            if !slice.is_sorted_by_key(|e| e.edge.specificity_rank()) {
                slice.sort_by_key(|e| e.edge.specificity_rank());
            }
        }
    }
    graph
        .scope_edge_offsets
        .push(u32::try_from(graph.scope_edges.len()).unwrap_or(u32::MAX));

    build_binding_maps(graph, defs, dfs_order);
    populate_ref_indices(graph, defs, dfs_order, ref_records);
}

type BindingGroup = (ScopeEdgeKind, DefId, Option<Vec<DefId>>);

fn build_binding_maps(graph: &mut ScopeGraph, defs: &Arena<DefId, DefInfo>, dfs_order: &[ScopeId]) {
    let total_edges = graph.scope_edges.len();
    graph.binding_defs.reserve(total_edges);
    graph.scope_bindings.reserve(total_edges);
    let mut grouped: FastHashMap<(Namespace, SymId), BindingGroup> = FastHashMap::default();
    let mut group_order: Vec<(Namespace, SymId)> = Vec::new();
    let mut seen_defs: FastHashSet<(Namespace, SymId, DefId)> = FastHashSet::default();
    for &sid in dfs_order {
        let s_idx = sid.index();
        let s_tin = graph.tin[s_idx];
        let start = graph.scope_edge_offsets[s_idx] as usize;
        let end = graph.scope_edge_offsets[s_idx + 1] as usize;
        if start == end {
            continue;
        }
        grouped.clear();
        group_order.clear();
        seen_defs.clear();
        for e in &graph.scope_edges[start..end] {
            let key = (e.namespace, e.name);
            if let Some(entry) = grouped.get_mut(&key) {
                let overloadable = defs
                    .get(e.def_id)
                    .is_some_and(|info| info.kind.is_overloadable());
                if e.edge.specificity_rank() > entry.0.specificity_rank() && !overloadable {
                    continue;
                }
                if seen_defs.insert((e.namespace, e.name, e.def_id)) {
                    entry.2.get_or_insert_with(Vec::new).push(e.def_id);
                }
            } else {
                group_order.push(key);
                seen_defs.insert((e.namespace, e.name, e.def_id));
                grouped.insert(key, (e.edge, e.def_id, None));
            }
        }
        for key in group_order.drain(..) {
            let Some((edge, first_def, extra)) = grouped.remove(&key) else {
                continue;
            };
            let (ns, name) = key;
            let defs_start = u32::try_from(graph.binding_defs.len()).unwrap_or(u32::MAX);
            let extra_len = extra.as_ref().map_or(0, Vec::len);
            let defs_len = u32::try_from(1usize.saturating_add(extra_len)).unwrap_or(u32::MAX);
            if defs.get(first_def).is_some() {
                graph
                    .bindings_by_sym
                    .entry((ns, name))
                    .or_default()
                    .push((s_tin, sid, first_def));
            }
            graph.binding_defs.push(first_def);
            if let Some(rest) = extra {
                graph.binding_defs.extend(rest);
            }
            graph.scope_bindings.insert(
                (sid, ns, name),
                ScopeBindingSlot {
                    edge,
                    defs_start,
                    defs_len,
                },
            );
        }
    }
}

fn populate_ref_indices(
    graph: &mut ScopeGraph,
    defs: &Arena<DefId, DefInfo>,
    dfs_order: &[ScopeId],
    ref_records: &[ScopeRefRecord],
) {
    if ref_records.is_empty() {
        return;
    }
    let s_len = graph.parents.len();
    let (ref_off, ref_flat) = bucket_by_scope(s_len, ref_records, |r| r.scope);
    for &sid in dfs_order {
        let s_idx = sid.index();
        let r_tin = graph.tin[s_idx];
        let start = ref_off[s_idx] as usize;
        let end = ref_off[s_idx + 1] as usize;
        for r in &ref_flat[start..end] {
            let target_tin = match r.resolution {
                Resolution::Single(def_id) => {
                    let v = graph.refs_by_def.entry(def_id).or_default();
                    if v.last().copied() != Some(r_tin) {
                        v.push(r_tin);
                    }
                    defs.get(def_id)
                        .and_then(|info| graph.tin.get(info.scope.index()).copied())
                        .unwrap_or(0)
                }
                Resolution::Overload(_) | Resolution::Ufcs { .. } => 0,
                Resolution::UnitQual(_) | Resolution::Error => continue,
            };
            graph
                .refs_by_sym
                .entry((r.namespace, r.name))
                .or_default()
                .push(SymRefEntry {
                    ref_tin: r_tin,
                    ref_byte: r.byte_offset,
                    target_tin,
                });
        }
    }
}

fn bucket_by_scope<T: Copy>(
    scope_count: usize,
    items: &[T],
    scope_of: impl Fn(&T) -> ScopeId,
) -> (Vec<u32>, Vec<T>) {
    let mut counts = vec![0u32; scope_count];
    for item in items {
        let idx = scope_of(item).index();
        if idx < scope_count {
            counts[idx] = counts[idx].saturating_add(1);
        }
    }
    let mut offsets = Vec::with_capacity(scope_count + 1);
    let mut total = 0u32;
    for &c in &counts {
        offsets.push(total);
        total = total.saturating_add(c);
    }
    offsets.push(total);
    let mut cursors = offsets[..scope_count].to_vec();
    let mut flat = Vec::with_capacity(total as usize);
    if let Some(&first) = items.first() {
        flat.resize(total as usize, first);
        for item in items {
            let idx = scope_of(item).index();
            if idx < scope_count {
                let pos = cursors[idx] as usize;
                flat[pos] = *item;
                cursors[idx] = cursors[idx].saturating_add(1);
            }
        }
    }
    (offsets, flat)
}

fn compute_euler_tour(parents: &[Option<ScopeId>]) -> (Vec<u32>, Vec<u32>, Vec<u32>, Vec<ScopeId>) {
    let n = parents.len();
    let mut child_counts = vec![0u32; n];
    let mut roots = Vec::new();
    for (idx, &p) in parents.iter().enumerate() {
        if let Some(pid) = p
            && pid.index() < n
        {
            child_counts[pid.index()] += 1;
        } else {
            roots.push(idx);
        }
    }
    let mut child_off = Vec::with_capacity(n + 1);
    let mut sum = 0u32;
    for &c in &child_counts {
        child_off.push(sum);
        sum += c;
    }
    child_off.push(sum);
    let mut cursors = child_off[..n].to_vec();
    let mut children = vec![0usize; sum as usize];
    for (idx, &p) in parents.iter().enumerate() {
        if let Some(pid) = p
            && pid.index() < n
        {
            let pos = cursors[pid.index()] as usize;
            children[pos] = idx;
            cursors[pid.index()] += 1;
        }
    }

    let mut depths = vec![0u32; n];
    let mut tin = vec![0u32; n];
    let mut tout = vec![0u32; n];
    let mut dfs_order = Vec::with_capacity(n);
    let mut stack: Vec<(usize, u32, bool)> = Vec::with_capacity(n.min(256));
    let mut timer = 0u32;

    for root in roots.into_iter().rev() {
        stack.push((root, 0, false));
    }
    while let Some((u, depth, exiting)) = stack.pop() {
        if exiting {
            tout[u] = timer.saturating_sub(1);
            continue;
        }
        depths[u] = depth;
        tin[u] = timer;
        timer = timer.saturating_add(1);
        dfs_order.push(ScopeId(u32::try_from(u).unwrap_or(u32::MAX)));
        stack.push((u, depth, true));
        let cs = child_off[u] as usize;
        let ce = child_off[u + 1] as usize;
        for &ch in children[cs..ce].iter().rev() {
            stack.push((ch, depth.saturating_add(1), false));
        }
    }
    (depths, tin, tout, dfs_order)
}

fn build_span_segments(
    root_scope: ScopeId,
    scopes: &Arena<ScopeId, Scope>,
    depths: &[u32],
) -> Vec<(u64, ScopeId)> {
    let mut items: Vec<(u32, u32, u32, ScopeId)> = Vec::new();
    for (sid, sc) in scopes.iter_enumerated() {
        if !sc.span.is_synthetic() && sc.span.start.0 < sc.span.end.0 {
            let d = depths.get(sid.index()).copied().unwrap_or(0);
            items.push((sc.span.start.0, sc.span.end.0, d, sid));
        }
    }
    if items.is_empty() {
        return Vec::new();
    }
    items.sort_unstable_by_key(|&(s, e, d, sid)| (s, Reverse(e), d, sid.0));
    try_build_nested_segments(root_scope, &items)
        .unwrap_or_else(|| build_overlapping_segments_sweep(root_scope, &items))
}

fn push_seg(segs: &mut Vec<(u64, ScopeId)>, pos: u64, scope: ScopeId) {
    if let Some(last) = segs.last_mut() {
        if last.0 == pos {
            last.1 = scope;
            return;
        }
        if last.1 == scope {
            return;
        }
    }
    segs.push((pos, scope));
}

fn try_build_nested_segments(
    root_scope: ScopeId,
    sorted: &[(u32, u32, u32, ScopeId)],
) -> Option<Vec<(u64, ScopeId)>> {
    let mut stack: Vec<(u32, ScopeId)> = Vec::new();
    let mut segs: Vec<(u64, ScopeId)> = Vec::new();
    push_seg(&mut segs, 0, root_scope);
    for &(s, e, _, sid) in sorted {
        while let Some(&(top_e, _)) = stack.last() {
            if top_e <= s {
                stack.pop();
                let next_scope = stack.last().map_or(root_scope, |&(_, sc)| sc);
                push_seg(&mut segs, u64::from(top_e), next_scope);
            } else {
                break;
            }
        }
        if let Some(&(top_e, _)) = stack.last()
            && e > top_e
        {
            return None;
        }
        push_seg(&mut segs, u64::from(s), sid);
        stack.push((e, sid));
    }
    while let Some((top_e, _)) = stack.pop() {
        let next_scope = stack.last().map_or(root_scope, |&(_, sc)| sc);
        push_seg(&mut segs, u64::from(top_e), next_scope);
    }
    Some(segs)
}

fn build_overlapping_segments_sweep(
    root_scope: ScopeId,
    items: &[(u32, u32, u32, ScopeId)],
) -> Vec<(u64, ScopeId)> {
    let mut events: Vec<(u64, bool, usize)> = Vec::with_capacity(items.len() * 2);
    for (idx, &(s, e, _, _)) in items.iter().enumerate() {
        events.push((u64::from(s), true, idx));
        events.push((u64::from(e), false, idx));
    }
    events.sort_unstable_by_key(|&(pos, _, _)| pos);
    let mut active: BTreeSet<(u32, Reverse<u32>, Reverse<u32>, ScopeId)> = BTreeSet::new();
    let mut segs: Vec<(u64, ScopeId)> = Vec::new();
    push_seg(&mut segs, 0, root_scope);
    let mut i = 0usize;
    while i < events.len() {
        let pos = events[i].0;
        while i < events.len() && events[i].0 == pos {
            let (_, is_add, idx) = events[i];
            let (s, e, d, sid) = items[idx];
            let key = (e.saturating_sub(s), Reverse(d), Reverse(sid.0), sid);
            if is_add {
                active.insert(key);
            } else {
                active.remove(&key);
            }
            i += 1;
        }
        let winner = active.first().map_or(root_scope, |&(_, _, _, sid)| sid);
        push_seg(&mut segs, pos, winner);
    }
    segs
}
