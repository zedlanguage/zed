//! Canonical Tarjan SCC and shortest-cycle diagnostics for multi-unit import graphs.
//!
//! Computes deterministic cycle witnesses independent of unit discovery or
//! insertion order:
//! - Self-imports (`u -> u`) are reported at the unit's first self-import span.
//! - Each strongly connected component with two or more units is reported once,
//!   starting from the lexicographically smallest dotted unit path in the
//!   component, tracing the shortest elementary directed cycle (ties broken by
//!   canonical dotted target unit name, then span).

use std::collections::VecDeque;

use zed_ds::{DiGraphBuilder, NodeId, tarjan_scc};
use zed_intern::{StringInterner, SymId};
use zed_span::Span;

use crate::model::UnitId;
use crate::units::UnitGraph;

/// Canonical directed cycle witness in a multi-unit import graph.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImportCycleReport {
    /// Elementary directed cycle `[u0, u1, ..., uk, u0]` in importer-to-dependency order.
    pub cycle: Vec<UnitId>,
    /// Full dotted symbol paths matching each unit in [`Self::cycle`].
    pub paths: Vec<Vec<SymId>>,
    /// Source spans of each import edge `cycle[i] -> cycle[i + 1]`.
    pub edge_spans: Vec<Span>,
    /// `true` when this witness represents a direct self-import (`u -> u`).
    pub is_self_import: bool,
}

impl ImportCycleReport {
    /// Formats the cycle as `a.b -> c.d -> a.b`.
    #[must_use]
    pub fn format_chain(&self, interner: &StringInterner) -> String {
        self.paths
            .iter()
            .map(|segs| format_dotted_path(segs, interner))
            .collect::<Vec<_>>()
            .join(" -> ")
    }
}

/// Formats a dotted unit path (`["geometry", "shapes"]` -> `"geometry.shapes"`).
#[must_use]
pub fn format_dotted_path(segs: &[SymId], interner: &StringInterner) -> String {
    segs.iter()
        .map(|&sym| interner.resolve(sym).unwrap_or("<unknown>"))
        .collect::<Vec<_>>()
        .join(".")
}

/// Computes canonical shortest-cycle witnesses across all strongly connected
/// components of `graph` in `O(V + E)` for acyclic graphs.
#[must_use]
pub fn canonical_import_cycles(
    graph: &UnitGraph,
    interner: &StringInterner,
) -> Vec<ImportCycleReport> {
    let n = graph.len();
    if n == 0 {
        return Vec::new();
    }
    let (adj, resolved_paths, digraph) = build_cycle_adjacency(graph, interner);
    let mut reports = collect_self_imports(graph, &adj);

    let scc = tarjan_scc(&digraph);
    let mut scc_stamp = vec![0u32; n];
    let mut bfs_stamp = vec![0u32; n];
    let mut prev_node = vec![0usize; n];
    let mut prev_span = vec![Span::synthetic(); n];
    let mut queue = VecDeque::new();

    for (comp_idx, comp) in scc.components.iter().enumerate() {
        if comp.len() < 2 {
            continue;
        }
        let stamp = u32::try_from(comp_idx + 1).unwrap_or(u32::MAX);
        let mut start = comp[0].index();
        for &node in comp {
            let idx = node.index();
            scc_stamp[idx] = stamp;
            if resolved_paths[idx] < resolved_paths[start] {
                start = idx;
            }
        }
        if let Some(report) = shortest_scc_cycle(
            graph,
            &adj,
            start,
            stamp,
            &scc_stamp,
            &mut bfs_stamp,
            &mut prev_node,
            &mut prev_span,
            &mut queue,
        ) {
            reports.push(report);
        }
    }

    let empty_segs: &[&str] = &[];
    reports.sort_by(|a, b| {
        let ka = a
            .cycle
            .first()
            .map_or(empty_segs, |u| resolved_paths[u.index()].as_slice());
        let kb = b
            .cycle
            .first()
            .map_or(empty_segs, |u| resolved_paths[u.index()].as_slice());
        (ka, !a.is_self_import).cmp(&(kb, !b.is_self_import))
    });
    reports
}

type CycleAdjacency<'a> = (Vec<Vec<(UnitId, Span)>>, Vec<Vec<&'a str>>, zed_ds::DiGraph);

fn build_cycle_adjacency<'a>(
    graph: &UnitGraph,
    interner: &'a StringInterner,
) -> CycleAdjacency<'a> {
    let n = graph.len();
    let mut adj: Vec<Vec<(UnitId, Span)>> = vec![Vec::new(); n];
    let mut resolved_paths: Vec<Vec<&'a str>> = vec![Vec::new(); n];
    let mut builder = DiGraphBuilder::with_nodes(n);
    for (uid, info) in graph.iter() {
        resolved_paths[uid.index()] = info
            .path
            .iter()
            .map(|&sym| interner.resolve(sym).unwrap_or("<unknown>"))
            .collect();
    }
    for (uid, info) in graph.iter() {
        let u = uid.index();
        for spec in &info.imports {
            if let Some(dep_id) = graph.lookup_path(&spec.path) {
                adj[u].push((dep_id, spec.span));
            }
        }
        adj[u].sort_by(|&(d1, s1), &(d2, s2)| {
            (resolved_paths[d1.index()].as_slice(), s1)
                .cmp(&(resolved_paths[d2.index()].as_slice(), s2))
        });
        for &(dep_id, _) in &adj[u] {
            builder.add_edge(NodeId(uid.0), NodeId(dep_id.0));
        }
    }
    (adj, resolved_paths, builder.build())
}

fn collect_self_imports(graph: &UnitGraph, adj: &[Vec<(UnitId, Span)>]) -> Vec<ImportCycleReport> {
    let mut reports = Vec::new();
    for (u, edges) in adj.iter().enumerate() {
        let uid = UnitId(u32::try_from(u).unwrap_or(u32::MAX));
        if let Some(&(_, span)) = edges.iter().find(|&&(dst, _)| dst == uid) {
            let path = unit_path(graph, uid);
            reports.push(ImportCycleReport {
                cycle: vec![uid, uid],
                paths: vec![path.clone(), path],
                edge_spans: vec![span],
                is_self_import: true,
            });
        }
    }
    reports
}

#[expect(
    clippy::too_many_arguments,
    reason = "reuses caller-allocated BFS stamp buffers across SCCs to keep work O(V + E)"
)]
fn shortest_scc_cycle(
    graph: &UnitGraph,
    adj: &[Vec<(UnitId, Span)>],
    start: usize,
    stamp: u32,
    scc_stamp: &[u32],
    bfs_stamp: &mut [u32],
    prev_node: &mut [usize],
    prev_span: &mut [Span],
    queue: &mut VecDeque<usize>,
) -> Option<ImportCycleReport> {
    queue.clear();
    bfs_stamp[start] = stamp;
    queue.push_back(start);

    let mut closing: Option<(usize, Span)> = None;
    'bfs: while let Some(u) = queue.pop_front() {
        for &(dst_id, span) in &adj[u] {
            let v = dst_id.index();
            if v == u || scc_stamp[v] != stamp {
                continue;
            }
            if v == start {
                closing = Some((u, span));
                break 'bfs;
            }
            if bfs_stamp[v] != stamp {
                bfs_stamp[v] = stamp;
                prev_node[v] = u;
                prev_span[v] = span;
                queue.push_back(v);
            }
        }
    }

    let (last, closing_span) = closing?;
    let mut rev_nodes = vec![last];
    let mut rev_spans = vec![closing_span];
    let mut cur = last;
    while cur != start {
        let p = prev_node[cur];
        rev_spans.push(prev_span[cur]);
        rev_nodes.push(p);
        cur = p;
    }
    rev_nodes.reverse();
    rev_spans.reverse();

    let mut cycle: Vec<UnitId> = rev_nodes
        .into_iter()
        .map(|idx| UnitId(u32::try_from(idx).unwrap_or(u32::MAX)))
        .collect();
    let start_id = UnitId(u32::try_from(start).unwrap_or(u32::MAX));
    cycle.push(start_id);

    let paths = cycle.iter().map(|&uid| unit_path(graph, uid)).collect();
    Some(ImportCycleReport {
        cycle,
        paths,
        edge_spans: rev_spans,
        is_self_import: false,
    })
}

fn unit_path(graph: &UnitGraph, uid: UnitId) -> Vec<SymId> {
    graph.unit(uid).map_or_else(Vec::new, |u| u.path.clone())
}

#[cfg(test)]
#[path = "cycles_tests.rs"]
mod tests;
