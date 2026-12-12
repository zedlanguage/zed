//! Iterative `O(V + E)` topology construction, source/interface hashing, and
//! `LoadedWorkspace` conversion helpers for [`crate::incremental_session`].

#![forbid(unsafe_code)]

use std::collections::{BTreeSet, VecDeque};

use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::Interner;
use zed_resolve::compute_unit_export_address;
use zed_rt::{FactAddr, FactDomain, FactHasher, MemoError, OwnedWord, RtHeap};
use zed_span::{FileId, SourceMap};
use zed_syntax::{SyntaxMode, parse_module_with_mode};
use zed_zir::VersionRank;

use crate::agent_handles::{extract_decl_entries, module_interface_fingerprint};
use crate::dirty_cone::{
    ConeEdgeSpec, ConeNodeId, ConeNodeSpec, DirtyConeError, DirtyConeGraph, NodeMode,
};
use crate::incremental_session::{CutoffGranularity, IncrementalUnitInput};
use crate::workspace_loader::LoadedWorkspace;

pub(crate) struct EvaluatedUnit {
    pub(crate) source_digest: Digest,
    pub(crate) export_digest: Digest,
    pub(crate) interface_digest: Digest,
    pub(crate) cutoff_digest: Digest,
    pub(crate) syntax_errors: usize,
    pub(crate) decl_count: usize,
}

pub(crate) type BuiltUnitGraph = (
    Vec<String>,
    FastHashMap<String, usize>,
    Vec<String>,
    Vec<VersionRank>,
    DirtyConeGraph,
);

pub(crate) fn evaluate_unit_source(
    name: &str,
    source: &str,
    mode: SyntaxMode,
    cutoff: CutoffGranularity,
) -> EvaluatedUnit {
    let source_digest = hash_source_bytes(source);
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), source, &mut interner, mode);
    let export_digest = compute_unit_export_address(&parsed.arena, &parsed.top_decls, &interner);
    let interface_digest = match cutoff {
        CutoffGranularity::ExportAddress | CutoffGranularity::PerSymbolQuery => export_digest,
        CutoffGranularity::InterfaceOnly => {
            let mut sm = SourceMap::new();
            let iface_str = sm
                .add_file_raw(name, source)
                .ok()
                .and_then(|fid| sm.get(fid))
                .map_or_else(String::new, |sf| {
                    let entries = extract_decl_entries(
                        &parsed.arena,
                        &parsed.top_decls,
                        &interner,
                        sf,
                        source.len(),
                    );
                    module_interface_fingerprint(&entries)
                });
            let mut h = Hasher::new(Domain::Module);
            h.write_tag(0xD2);
            h.write_str(&iface_str);
            h.finish()
        }
    };
    let cutoff_digest = match cutoff {
        CutoffGranularity::ExportAddress | CutoffGranularity::PerSymbolQuery => export_digest,
        CutoffGranularity::InterfaceOnly => interface_digest,
    };
    EvaluatedUnit {
        source_digest,
        export_digest,
        interface_digest,
        cutoff_digest,
        syntax_errors: parsed.errors.len(),
        decl_count: parsed.top_decls.len(),
    }
}

/// Combines `local_digest` with upstream unit-node predecessor digests.
///
/// `DirtyConeGraph::new` sorts CSR predecessor lists by ascending `src.0`:
/// because every source feeder has `src_node(u).0 < n <= unit_node(d).0`,
/// `preds[0]` is mathematically guaranteed to be `src_node(u)` and `preds[1..]`
/// are all upstream `unit_node(d)` dependencies in canonical ascending order.
pub(crate) fn combine_unit_wave_digest(
    local_digest: Digest,
    preds: &[OwnedWord],
    heap: &RtHeap,
) -> Result<Digest, DirtyConeError> {
    let mut h = Hasher::new(Domain::Module);
    h.write_tag(0xD1);
    h.write_digest(local_digest);
    for pred in preds.iter().skip(1) {
        let wref = pred.as_ref(heap).map_err(MemoError::Heap)?;
        let addr = FactHasher::hash_word(heap, wref)?;
        h.write_bytes(addr.as_bytes());
    }
    Ok(h.finish())
}

pub(crate) fn hash_source_bytes(source: &str) -> Digest {
    let mut h = Hasher::new(Domain::Ast);
    h.write_tag(0xD0);
    h.write_str(source);
    h.finish()
}

fn unit_fact_addr(role: u8, name: &str) -> FactAddr {
    let mut h = FactHasher::new(FactDomain::FactAddr);
    h.write_u8(role);
    h.write_str(name);
    h.finish()
}

pub(crate) fn build_unit_cone_graph(
    units: Vec<IncrementalUnitInput>,
) -> Result<BuiltUnitGraph, DirtyConeError> {
    let n = units.len();
    let mut names = Vec::with_capacity(n);
    let mut sources = Vec::with_capacity(n);
    let mut name_to_idx: FastHashMap<String, usize> = FastHashMap::default();
    for (idx, u) in units.iter().enumerate() {
        if name_to_idx.insert(u.name.clone(), idx).is_some() {
            return Err(DirtyConeError::DuplicateNode {
                id: ConeNodeId(u32::try_from(idx).unwrap_or(u32::MAX)),
            });
        }
        names.push(u.name.clone());
        sources.push(u.source.clone());
    }
    let (dep_edges, adj, mut in_deg, out_deg) = collect_dep_edges(&units, &name_to_idx)?;
    let depths = compute_topo_depths(n, &adj, &mut in_deg)?;
    let (nodes, edges, ranks) = build_cone_specs(&names, &depths, &out_deg, &dep_edges);
    let graph = DirtyConeGraph::new(nodes, edges)?;
    Ok((names, name_to_idx, sources, ranks, graph))
}

type DepEdgeTables = (Vec<(usize, usize)>, Vec<Vec<usize>>, Vec<usize>, Vec<usize>);

fn collect_dep_edges(
    units: &[IncrementalUnitInput],
    name_to_idx: &FastHashMap<String, usize>,
) -> Result<DepEdgeTables, DirtyConeError> {
    let n = units.len();
    let mut dep_edges = Vec::new();
    let mut adj: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut in_deg = vec![0usize; n];
    let mut out_deg = vec![0usize; n];
    for (dst, u) in units.iter().enumerate() {
        let mut uniq = BTreeSet::new();
        for dep in &u.deps {
            let Some(&src) = name_to_idx.get(dep) else {
                return Err(DirtyConeError::EvalFailed {
                    id: ConeNodeId(u32::try_from(dst).unwrap_or(u32::MAX)),
                    detail: format!("unit `{}` depends on unknown unit `{dep}`", u.name),
                });
            };
            if src == dst {
                return Err(DirtyConeError::SelfEdge {
                    id: ConeNodeId(u32::try_from(dst).unwrap_or(u32::MAX)),
                });
            }
            if uniq.insert(src) {
                dep_edges.push((src, dst));
                adj[src].push(dst);
                in_deg[dst] += 1;
                out_deg[src] += 1;
            }
        }
    }
    Ok((dep_edges, adj, in_deg, out_deg))
}

fn build_cone_specs(
    names: &[String],
    depths: &[u64],
    out_deg: &[usize],
    dep_edges: &[(usize, usize)],
) -> (Vec<ConeNodeSpec>, Vec<ConeEdgeSpec>, Vec<VersionRank>) {
    let n = names.len();
    let mut nodes = Vec::with_capacity(n * 2);
    let mut edges = Vec::with_capacity(n + dep_edges.len());
    for (idx, name) in names.iter().enumerate() {
        nodes.push(ConeNodeSpec {
            id: ConeNodeId(u32::try_from(idx).unwrap_or(u32::MAX)),
            fact_addr: unit_fact_addr(0, name),
            rank: VersionRank::new(0, idx as u64),
            mode: NodeMode::Monotone,
            zir_value: None,
        });
    }
    let mut ranks = Vec::with_capacity(n);
    for (idx, name) in names.iter().enumerate() {
        let rank = VersionRank::new(1 + depths[idx], idx as u64);
        ranks.push(rank);
        let unit_cid = ConeNodeId(u32::try_from(n + idx).unwrap_or(u32::MAX));
        nodes.push(ConeNodeSpec {
            id: unit_cid,
            fact_addr: unit_fact_addr(1, name),
            rank,
            mode: if out_deg[idx] == 0 {
                NodeMode::CalmBarrier
            } else {
                NodeMode::Monotone
            },
            zir_value: None,
        });
        edges.push(ConeEdgeSpec {
            src: ConeNodeId(u32::try_from(idx).unwrap_or(u32::MAX)),
            dst: unit_cid,
        });
    }
    for &(src, dst) in dep_edges {
        edges.push(ConeEdgeSpec {
            src: ConeNodeId(u32::try_from(n + src).unwrap_or(u32::MAX)),
            dst: ConeNodeId(u32::try_from(n + dst).unwrap_or(u32::MAX)),
        });
    }
    (nodes, edges, ranks)
}

fn compute_topo_depths(
    n: usize,
    adj: &[Vec<usize>],
    in_deg: &mut [usize],
) -> Result<Vec<u64>, DirtyConeError> {
    let mut q = VecDeque::new();
    for (idx, &d) in in_deg.iter().enumerate() {
        if d == 0 {
            q.push_back(idx);
        }
    }
    let mut depths = vec![0u64; n];
    let mut visited = 0usize;
    while let Some(u) = q.pop_front() {
        visited += 1;
        let next_d = depths[u].saturating_add(1);
        for &v in &adj[u] {
            if next_d > depths[v] {
                depths[v] = next_d;
            }
            in_deg[v] -= 1;
            if in_deg[v] == 0 {
                q.push_back(v);
            }
        }
    }
    if visited < n {
        let cyc = in_deg.iter().position(|&d| d > 0).unwrap_or(0);
        let cid = ConeNodeId(u32::try_from(cyc).unwrap_or(u32::MAX));
        return Err(DirtyConeError::RankViolation {
            src: cid,
            src_rank: VersionRank::new(1, cyc as u64),
            dst: cid,
            dst_rank: VersionRank::new(1, cyc as u64),
        });
    }
    Ok(depths)
}

pub(crate) fn workspace_to_unit_inputs(ws: &LoadedWorkspace) -> Vec<IncrementalUnitInput> {
    let mut out = Vec::with_capacity(ws.units.len());
    for u in &ws.units {
        let mut deps = Vec::new();
        if let Some(info) = ws.graph.unit(u.id) {
            for spec in &info.imports {
                if let Some(dep_uid) = ws.graph.lookup_path(&spec.path)
                    && let Some(dep_u) = ws.units.get(dep_uid.index())
                    && dep_u.dotted != u.dotted
                {
                    deps.push(dep_u.dotted.clone());
                }
            }
        }
        out.push(IncrementalUnitInput {
            name: u.dotted.clone(),
            source: u.source.clone(),
            deps,
        });
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::incremental_session::{IncrementalSessionConfig, IncrementalWorkspaceSession};

    #[test]
    fn incremental_session_diamond_cutoff_interface_and_error_edges() {
        let units = vec![
            IncrementalUnitInput {
                name: "leaf".to_owned(),
                source: "f(x: int) -> int = x + 1;\n".to_owned(),
                deps: vec![],
            },
            IncrementalUnitInput {
                name: "left".to_owned(),
                source: "l(x: int) -> int = x + 2;\n".to_owned(),
                deps: vec!["leaf".to_owned()],
            },
            IncrementalUnitInput {
                name: "right".to_owned(),
                source: "r(x: int) -> int = x + 3;\n".to_owned(),
                deps: vec!["leaf".to_owned()],
            },
            IncrementalUnitInput {
                name: "app".to_owned(),
                source: "main() -> int = 10;\n".to_owned(),
                deps: vec!["left".to_owned(), "right".to_owned()],
            },
        ];
        let (mut sess, w1) = IncrementalWorkspaceSession::from_units(
            units.clone(),
            IncrementalSessionConfig::default(),
        )
        .expect("valid diamond");
        assert!(sess.verify_rank_consistency());
        assert_eq!(sess.unit_count(), 4);
        assert_eq!(sess.snapshots().len(), 4);
        assert_eq!(w1.evaluated_units, vec!["leaf", "left", "right", "app"]);
        assert_eq!(w1.calm_barriers_fired, vec!["app"]);
        assert_eq!(w1.total_syntax_errors, 0);

        // No-op edit cuts off at source feeder (0 units re-evaluated).
        let w_noop = sess
            .apply_edits(&[("leaf", "f(x: int) -> int = x + 1;\n")])
            .expect("noop edit");
        assert!(w_noop.evaluated_units.is_empty());

        // Comment-only edit cuts off at `leaf` without re-evaluating left/right/app.
        let w2 = sess
            .apply_edits(&[("leaf", "// comment\nf(x: int) -> int = x + 1;\n")])
            .expect("comment edit");
        assert_eq!(w2.evaluated_units, vec!["leaf"]);
        assert_eq!(w2.cutoff_units, vec!["leaf"]);

        // Semantic export edit propagates glitch-free across diamond (`app` evaluated once).
        let w3 = sess
            .apply_edits(&[("leaf", "f(x: int) -> int = x + 99;\n")])
            .expect("semantic edit");
        assert_eq!(w3.evaluated_units, vec!["leaf", "left", "right", "app"]);
        assert_eq!(sess.snapshot("app").map(|s| s.eval_count), Some(2));
        assert!(sess.stats().wave_count >= 4);

        // Unknown / duplicate edits fail closed atomically.
        assert!(sess.apply_edits(&[("missing", "x = 1;\n")]).is_err());
        assert!(sess.apply_edits(&[("leaf", "a"), ("leaf", "b")]).is_err());
        assert!(sess.live_heap_objects() > 0);
        assert!(sess.close().expect("clean close") >= 8);

        // InterfaceOnly cuts off even when exported body changes while signature stays identical.
        let (mut iface_sess, _) = IncrementalWorkspaceSession::from_units(
            units,
            IncrementalSessionConfig {
                cutoff: CutoffGranularity::InterfaceOnly,
                ..IncrementalSessionConfig::default()
            },
        )
        .expect("iface session");
        let wi = iface_sess
            .apply_edits(&[("leaf", "f(x: int) -> int = x * 42;\n")])
            .expect("body edit");
        assert_eq!(wi.evaluated_units, vec!["leaf"]);
        assert_eq!(wi.cutoff_units, vec!["leaf"]);
        let _ = iface_sess.close().expect("iface close");

        // Fail-closed validation: duplicate unit, self-dep, unknown dep, cycle.
        let dup = vec![
            IncrementalUnitInput {
                name: "a".to_owned(),
                source: "a() -> int = 1;\n".to_owned(),
                deps: vec![],
            },
            IncrementalUnitInput {
                name: "a".to_owned(),
                source: "a() -> int = 2;\n".to_owned(),
                deps: vec![],
            },
        ];
        assert!(matches!(
            IncrementalWorkspaceSession::from_units(dup, IncrementalSessionConfig::default()),
            Err(DirtyConeError::DuplicateNode { .. })
        ));
        let self_dep = vec![IncrementalUnitInput {
            name: "a".to_owned(),
            source: "a() -> int = 1;\n".to_owned(),
            deps: vec!["a".to_owned()],
        }];
        assert!(matches!(
            IncrementalWorkspaceSession::from_units(self_dep, IncrementalSessionConfig::default()),
            Err(DirtyConeError::SelfEdge { .. })
        ));
        let bad_dep = vec![IncrementalUnitInput {
            name: "a".to_owned(),
            source: "a() -> int = 1;\n".to_owned(),
            deps: vec!["ghost".to_owned()],
        }];
        assert!(matches!(
            IncrementalWorkspaceSession::from_units(bad_dep, IncrementalSessionConfig::default()),
            Err(DirtyConeError::EvalFailed { .. })
        ));
        let cyc = vec![
            IncrementalUnitInput {
                name: "a".to_owned(),
                source: "a() -> int = 1;\n".to_owned(),
                deps: vec!["b".to_owned()],
            },
            IncrementalUnitInput {
                name: "b".to_owned(),
                source: "b() -> int = 2;\n".to_owned(),
                deps: vec!["a".to_owned()],
            },
        ];
        assert!(matches!(
            IncrementalWorkspaceSession::from_units(cyc, IncrementalSessionConfig::default()),
            Err(DirtyConeError::RankViolation { .. })
        ));
    }
}
