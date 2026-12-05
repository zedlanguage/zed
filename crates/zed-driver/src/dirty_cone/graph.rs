//! Validated CSR dependency graph and fail-closed `TraceOrderCert` binding
//! for [`super::DirtyConeEngine`].

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_rt::{FactAddr, FactDomain, FactHasher};
use zed_verify::{TraceOrderCert, TraceOrderReport, verify_trace_order_cert};
use zed_zir::{ValueId, VersionRank, ZirModule};

use crate::dirty_cone::{
    ConeEdgeSpec, ConeNodeId, ConeNodeSpec, DirtyConeError, NodeMode, check_edge_version_rank,
};

/// Immutable validated incremental dependency DAG with strict lexicographic
/// [`VersionRank`] ordering on every edge and optional [`TraceOrderCert`] binding.
#[derive(Clone, Debug)]
pub struct DirtyConeGraph {
    nodes: Vec<ConeNodeSpec>,
    succ_offsets: Vec<usize>,
    succ_targets: Vec<ConeNodeId>,
    pred_offsets: Vec<usize>,
    pred_targets: Vec<ConeNodeId>,
    sinks: Vec<ConeNodeId>,
    certified_report: Option<TraceOrderReport>,
}

impl DirtyConeGraph {
    /// Builds and validates a [`DirtyConeGraph`] from dense node and edge specs.
    ///
    /// Enforces unique dense `ConeNodeId(0..N)`, unique [`FactAddr`] keys, no
    /// self-edges or duplicate edges, and strict [`VersionRank`] precedence
    /// (`check_edge_version_rank(src.rank, dst.rank)`) on every edge — which
    /// mathematically guarantees acyclicity.
    pub fn new(nodes: Vec<ConeNodeSpec>, edges: Vec<ConeEdgeSpec>) -> Result<Self, DirtyConeError> {
        let dense_nodes = validate_dense_nodes(nodes)?;
        let n = dense_nodes.len();
        let mut norm_edges = validate_and_sort_edges(&dense_nodes, edges)?;
        let (succ_offsets, succ_targets) = build_csr_succ(n, &norm_edges);
        norm_edges.sort_unstable_by_key(|e| (e.dst.0, e.src.0));
        let (pred_offsets, pred_targets) = build_csr_pred(n, &norm_edges);

        let mut sinks = Vec::new();
        for idx in 0..n {
            if succ_offsets[idx] == succ_offsets[idx + 1] {
                sinks.push(ConeNodeId(idx as u32));
            }
        }
        Ok(Self {
            nodes: dense_nodes,
            succ_offsets,
            succ_targets,
            pred_offsets,
            pred_targets,
            sinks,
            certified_report: None,
        })
    }

    /// Independently verifies `cert` against `module` via
    /// [`zed_verify::verify_trace_order_cert`] and constructs a certified
    /// [`DirtyConeGraph`] from `module.ddg_ranks`.
    pub fn from_certified_zir(
        module: &ZirModule,
        cert: &TraceOrderCert,
        interner: &Interner,
    ) -> Result<Self, DirtyConeError> {
        let report = verify_trace_order_cert(module, cert, interner)?;
        let mut ranked = module.ddg_ranks.clone();
        ranked.sort_unstable_by_key(|r| (r.version_rank, r.value.0));

        let mut val_to_node: BTreeMap<ValueId, ConeNodeId> = BTreeMap::new();
        let mut nodes = Vec::with_capacity(ranked.len());
        for (idx, entry) in ranked.iter().enumerate() {
            let id = ConeNodeId(idx as u32);
            val_to_node.insert(entry.value, id);
            let mut h = FactHasher::new(FactDomain::FactAddr);
            h.write_bytes(report.module_alpha_hash.as_bytes());
            h.write_u32(entry.value.0);
            h.write_u64(entry.version_rank.epoch);
            h.write_u64(entry.version_rank.step);
            nodes.push(ConeNodeSpec {
                id,
                fact_addr: h.finish(),
                rank: entry.version_rank,
                mode: NodeMode::Monotone,
                zir_value: Some(entry.value),
            });
        }

        let mut edges = Vec::new();
        for entry in &ranked {
            if let Some(src_val) = entry.source
                && let (Some(&src), Some(&dst)) =
                    (val_to_node.get(&src_val), val_to_node.get(&entry.value))
            {
                edges.push(ConeEdgeSpec { src, dst });
            }
        }

        let mut graph = Self::new(nodes, edges)?;
        graph.certified_report = Some(report);
        Ok(graph)
    }

    /// Independently verifies `cert` against `module` and binds it to `self`.
    ///
    /// Fails closed if `verify_trace_order_cert` rejects `cert`, if any node
    /// lacks a unique `zir_value` present in `module.ddg_ranks` with matching
    /// [`VersionRank`], or if any ranked ZIR dependency feeding a mapped node
    /// is missing from `self`.
    pub fn attach_trace_order_cert(
        &mut self,
        module: &ZirModule,
        cert: &TraceOrderCert,
        interner: &Interner,
    ) -> Result<TraceOrderReport, DirtyConeError> {
        let report = verify_trace_order_cert(module, cert, interner)?;
        let mut zir_ranks: BTreeMap<ValueId, VersionRank> = BTreeMap::new();
        for entry in &module.ddg_ranks {
            zir_ranks.insert(entry.value, entry.version_rank);
        }
        let mut zir_to_node: BTreeMap<ValueId, ConeNodeId> = BTreeMap::new();
        for node in &self.nodes {
            let Some(vid) = node.zir_value else {
                return Err(DirtyConeError::CertRankMismatch {
                    id: node.id,
                    expected: node.rank,
                    found: None,
                });
            };
            match zir_ranks.get(&vid).copied() {
                Some(found) if found == node.rank => {
                    if zir_to_node.insert(vid, node.id).is_some() {
                        return Err(DirtyConeError::CertRankMismatch {
                            id: node.id,
                            expected: node.rank,
                            found: Some(found),
                        });
                    }
                }
                other => {
                    return Err(DirtyConeError::CertRankMismatch {
                        id: node.id,
                        expected: node.rank,
                        found: other,
                    });
                }
            }
        }
        for entry in &module.ddg_ranks {
            if let Some(src_vid) = entry.source
                && zir_ranks.contains_key(&src_vid)
                && let Some(&v) = zir_to_node.get(&entry.value)
            {
                let edge_ok = zir_to_node
                    .get(&src_vid)
                    .is_some_and(|&u| self.succs(u).binary_search(&v).is_ok());
                if !edge_ok {
                    return Err(DirtyConeError::CertRankMismatch {
                        id: v,
                        expected: self.nodes[v.index()].rank,
                        found: Some(entry.version_rank),
                    });
                }
            }
        }
        self.certified_report = Some(report);
        Ok(report)
    }

    /// Returns the total number of static nodes.
    #[inline]
    #[must_use]
    pub fn node_count(&self) -> usize {
        self.nodes.len()
    }

    /// Returns the total number of static directed edges.
    #[inline]
    #[must_use]
    pub fn edge_count(&self) -> usize {
        self.succ_targets.len()
    }

    /// Returns the specification for `id` if in bounds.
    #[inline]
    #[must_use]
    pub fn get_node(&self, id: ConeNodeId) -> Option<&ConeNodeSpec> {
        self.nodes.get(id.index())
    }

    /// Returns all nodes in dense ID order.
    #[inline]
    #[must_use]
    pub fn nodes(&self) -> &[ConeNodeSpec] {
        &self.nodes
    }

    /// Returns direct outgoing successors of `id` (empty if out-of-bounds).
    #[inline]
    #[must_use]
    pub fn succs(&self, id: ConeNodeId) -> &[ConeNodeId] {
        let idx = id.index();
        if idx >= self.nodes.len() {
            return &[];
        }
        &self.succ_targets[self.succ_offsets[idx]..self.succ_offsets[idx + 1]]
    }

    /// Returns direct incoming predecessors of `id` (empty if out-of-bounds).
    #[inline]
    #[must_use]
    pub fn preds(&self, id: ConeNodeId) -> &[ConeNodeId] {
        let idx = id.index();
        if idx >= self.nodes.len() {
            return &[];
        }
        &self.pred_targets[self.pred_offsets[idx]..self.pred_offsets[idx + 1]]
    }

    /// Returns all output sink nodes (`out_degree == 0`) in ascending node-ID order.
    #[inline]
    #[must_use]
    pub fn sinks(&self) -> &[ConeNodeId] {
        &self.sinks
    }

    /// Returns `true` iff `id` is a sink node (`out_degree == 0`).
    #[inline]
    #[must_use]
    pub fn is_sink(&self, id: ConeNodeId) -> bool {
        let idx = id.index();
        idx < self.nodes.len() && self.succ_offsets[idx] == self.succ_offsets[idx + 1]
    }

    /// Returns the attached verified [`TraceOrderReport`], if certified.
    #[inline]
    #[must_use]
    pub const fn certified_report(&self) -> Option<TraceOrderReport> {
        self.certified_report
    }

    /// `O(1)` zero-allocation version-rank check between two nodes in this graph.
    #[inline]
    #[must_use]
    pub fn check_pair_rank(&self, src: ConeNodeId, dst: ConeNodeId) -> bool {
        let Some(s) = self.nodes.get(src.index()) else {
            return false;
        };
        let Some(d) = self.nodes.get(dst.index()) else {
            return false;
        };
        check_edge_version_rank(s.rank, d.rank)
    }

    /// Zero-allocation `O(V + E)` consistency check verifying every CSR edge
    /// obeys strict [`VersionRank`] precedence.
    #[must_use]
    pub fn verify_all_edge_ranks(&self) -> bool {
        self.nodes.iter().enumerate().all(|(src_idx, src_node)| {
            let range = self.succ_offsets[src_idx]..self.succ_offsets[src_idx + 1];
            self.succ_targets[range].iter().all(|&dst_id| {
                check_edge_version_rank(src_node.rank, self.nodes[dst_id.index()].rank)
            })
        })
    }

    /// Computes a deterministic framed BLAKE3 digest over the full graph
    /// topology, node `FactAddr`s, `VersionRank`s, modes, and attached cert digest.
    #[must_use]
    pub fn graph_digest(&self) -> FactAddr {
        let mut h = FactHasher::new(FactDomain::Custom("zed.dirty_cone.graph.v1"));
        h.write_u64(self.nodes.len() as u64);
        for node in &self.nodes {
            h.write_u32(node.id.0);
            h.write_addr(node.fact_addr);
            h.write_u64(node.rank.epoch);
            h.write_u64(node.rank.step);
            h.write_u8(match node.mode {
                NodeMode::Monotone => 0,
                NodeMode::CalmBarrier => 1,
            });
        }
        h.write_u64(self.succ_targets.len() as u64);
        for src_idx in 0..self.nodes.len() {
            let range = self.succ_offsets[src_idx]..self.succ_offsets[src_idx + 1];
            for &dst in &self.succ_targets[range] {
                h.write_u32(src_idx as u32);
                h.write_u32(dst.0);
            }
        }
        if let Some(rep) = self.certified_report {
            h.write_bool(true);
            h.write_bytes(rep.cert_digest.as_bytes());
        } else {
            h.write_bool(false);
        }
        h.finish()
    }
}

fn validate_dense_nodes(nodes: Vec<ConeNodeSpec>) -> Result<Vec<ConeNodeSpec>, DirtyConeError> {
    let n = nodes.len();
    let mut dense: Vec<Option<ConeNodeSpec>> = vec![None; n];
    for spec in nodes {
        let idx = spec.id.index();
        if idx >= n {
            return Err(DirtyConeError::OutOfBoundsNode {
                id: spec.id,
                node_count: n,
            });
        }
        if dense[idx].is_some() {
            return Err(DirtyConeError::DuplicateNode { id: spec.id });
        }
        dense[idx] = Some(spec);
    }
    let mut out = Vec::with_capacity(n);
    let mut fact_pairs: Vec<(FactAddr, ConeNodeId)> = Vec::with_capacity(n);
    for slot in dense.into_iter().flatten() {
        fact_pairs.push((slot.fact_addr, slot.id));
        out.push(slot);
    }
    fact_pairs.sort_unstable_by_key(|&(addr, id)| (addr, id));
    for pair in fact_pairs.windows(2) {
        if pair[0].0 == pair[1].0 {
            return Err(DirtyConeError::DuplicateFactAddr {
                first: pair[0].1,
                second: pair[1].1,
            });
        }
    }
    Ok(out)
}

fn validate_and_sort_edges(
    nodes: &[ConeNodeSpec],
    mut edges: Vec<ConeEdgeSpec>,
) -> Result<Vec<ConeEdgeSpec>, DirtyConeError> {
    let n = nodes.len();
    for edge in &edges {
        if edge.src.index() >= n {
            return Err(DirtyConeError::OutOfBoundsNode {
                id: edge.src,
                node_count: n,
            });
        }
        if edge.dst.index() >= n {
            return Err(DirtyConeError::OutOfBoundsNode {
                id: edge.dst,
                node_count: n,
            });
        }
        if edge.src == edge.dst {
            return Err(DirtyConeError::SelfEdge { id: edge.src });
        }
        let src_rank = nodes[edge.src.index()].rank;
        let dst_rank = nodes[edge.dst.index()].rank;
        if !check_edge_version_rank(src_rank, dst_rank) {
            return Err(DirtyConeError::RankViolation {
                src: edge.src,
                src_rank,
                dst: edge.dst,
                dst_rank,
            });
        }
    }
    edges.sort_unstable_by_key(|e| (e.src.0, e.dst.0));
    for pair in edges.windows(2) {
        if pair[0] == pair[1] {
            return Err(DirtyConeError::DuplicateEdge {
                src: pair[0].src,
                dst: pair[0].dst,
            });
        }
    }
    Ok(edges)
}

fn build_csr_succ(n: usize, sorted_by_src: &[ConeEdgeSpec]) -> (Vec<usize>, Vec<ConeNodeId>) {
    let mut offsets = vec![0usize; n + 1];
    for e in sorted_by_src {
        offsets[e.src.index() + 1] += 1;
    }
    for i in 0..n {
        offsets[i + 1] += offsets[i];
    }
    let targets: Vec<ConeNodeId> = sorted_by_src.iter().map(|e| e.dst).collect();
    (offsets, targets)
}

fn build_csr_pred(n: usize, sorted_by_dst: &[ConeEdgeSpec]) -> (Vec<usize>, Vec<ConeNodeId>) {
    let mut offsets = vec![0usize; n + 1];
    for e in sorted_by_dst {
        offsets[e.dst.index() + 1] += 1;
    }
    for i in 0..n {
        offsets[i + 1] += offsets[i];
    }
    let targets: Vec<ConeNodeId> = sorted_by_dst.iter().map(|e| e.src).collect();
    (offsets, targets)
}
