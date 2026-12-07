//! Incremental early-cutoff bridge connecting
//! [`zed_stage::fact_wave::FactWaveCache`] / [`FactConeTopology`] directly into
//! [`crate::dirty_cone::DirtyConeEngine`] (`design/05-02 §2.10(5)(3), §4.5`).

#![forbid(unsafe_code)]

use zed_hash::{Domain, Hasher};
use zed_rt::{FactAddr, FactDomain, FactHasher, MemoError, OwnedWord, RtHeap};
use zed_stage::fact_wave::{FactConeTopology, FactWaveCache};
use zed_stage::spec_dedup::CanonicalSpecId;
use zed_zir::VersionRank;

use crate::dirty_cone::{
    ConeEdgeSpec, ConeNodeId, ConeNodeSpec, DirtyConeEngine, DirtyConeError, DirtyConeGraph,
    DirtyConeStats, NodeMode, WaveReport,
};

/// Bridges an acyclic condensed [`FactConeTopology`] exported by
/// [`FactWaveCache::export_dirty_cone_topology`] into a [`DirtyConeEngine`]
/// with Adapton/BSalaC early cutoff and single-point RC teardown (`live_objects() == 0`).
pub struct InterleavedDirtyBridge {
    engine: DirtyConeEngine,
    /// `(dirty_cone_input_id, topology_scc_index)` covering EVERY SCC (both
    /// root SCCs directly and interior SCCs via dedicated rank-0 feeder nodes).
    input_nodes: Vec<(ConeNodeId, usize)>,
    node_count: usize,
}

impl InterleavedDirtyBridge {
    /// Builds a validated [`InterleavedDirtyBridge`] directly from a settled
    /// [`FactWaveCache`].
    pub fn from_fact_cache(cache: &FactWaveCache) -> Result<Self, DirtyConeError> {
        let topology = cache.export_dirty_cone_topology();
        Self::from_topology(&topology)
    }

    /// Builds a validated [`InterleavedDirtyBridge`] directly from a condensed
    /// acyclic [`FactConeTopology`].
    pub fn from_topology(topology: &FactConeTopology) -> Result<Self, DirtyConeError> {
        let n = topology.nodes.len();
        let mut has_incoming = vec![false; n];
        let mut nodes = Vec::with_capacity(n.saturating_mul(2));
        for node in &topology.nodes {
            nodes.push(ConeNodeSpec {
                id: ConeNodeId(node.scc_id),
                fact_addr: hash_scc_fact_addr(0, node.scc_id, &node.members),
                rank: VersionRank::new(1, u64::from(node.rank)),
                mode: NodeMode::Monotone,
                zir_value: None,
            });
        }
        let mut edges = Vec::with_capacity(topology.edges.len().saturating_add(n));
        for e in &topology.edges {
            if let Some(slot) = has_incoming.get_mut(e.dst as usize) {
                *slot = true;
            }
            edges.push(ConeEdgeSpec {
                src: ConeNodeId(e.src),
                dst: ConeNodeId(e.dst),
            });
        }
        let mut input_nodes = Vec::with_capacity(n);
        for (idx, node) in topology.nodes.iter().enumerate() {
            if !has_incoming[idx] {
                input_nodes.push((ConeNodeId(node.scc_id), idx));
            } else {
                let feeder_id = ConeNodeId(u32::try_from(nodes.len()).unwrap_or(u32::MAX));
                nodes.push(ConeNodeSpec {
                    id: feeder_id,
                    fact_addr: hash_scc_fact_addr(1, node.scc_id, &node.members),
                    rank: VersionRank::new(0, 0),
                    mode: NodeMode::Monotone,
                    zir_value: None,
                });
                edges.push(ConeEdgeSpec {
                    src: feeder_id,
                    dst: ConeNodeId(node.scc_id),
                });
                input_nodes.push((feeder_id, idx));
            }
        }
        let graph = DirtyConeGraph::new(nodes, edges)?;
        Ok(Self {
            engine: DirtyConeEngine::new(graph),
            input_nodes,
            node_count: n,
        })
    }

    /// Returns cumulative [`DirtyConeStats`] across all committed fact waves.
    #[inline]
    #[must_use]
    pub const fn stats(&self) -> DirtyConeStats {
        self.engine.stats()
    }

    /// Commits one monotonic fact-topology wave (`epoch`) into the backing
    /// [`DirtyConeEngine`]. Unchanged root and interior SCC digests short-circuit
    /// in `O(1)` (`WaveReport::cutoff_nodes`), while edits to ANY root or
    /// interior SCC propagate cleanly to its downstream dependent cone.
    pub fn commit_topology_wave(
        &mut self,
        heap: &mut RtHeap,
        epoch: u64,
        topology: &FactConeTopology,
    ) -> Result<WaveReport, DirtyConeError> {
        if topology.nodes.len() != self.node_count {
            return Err(DirtyConeError::OutOfBoundsNode {
                id: ConeNodeId(topology.nodes.len() as u32),
                node_count: self.node_count,
            });
        }
        let mut deltas = Vec::with_capacity(self.input_nodes.len());
        for &(in_id, scc_idx) in &self.input_nodes {
            let digest = topology.nodes[scc_idx].digest;
            match heap.alloc_bytes_owned(digest.as_bytes()) {
                Ok(word) => deltas.push((in_id, word)),
                Err(err) => {
                    for (_, owned) in deltas {
                        let _ = heap.release(owned);
                    }
                    return Err(DirtyConeError::Memo(MemoError::Heap(err)));
                }
            }
        }
        self.engine
            .commit_wave(heap, epoch, deltas, |node_id, preds, h| {
                let local_digest = topology.nodes[node_id.index()].digest;
                let mut hasher = Hasher::new(Domain::Zir);
                hasher.write_digest(local_digest);
                for pred in preds {
                    let wref = pred.as_ref(h).map_err(MemoError::Heap)?;
                    let pred_addr: FactAddr = FactHasher::hash_word(h, wref)?;
                    hasher.write_bytes(pred_addr.as_bytes());
                }
                let combined = hasher.finish();
                let word: OwnedWord = h
                    .alloc_bytes_owned(combined.as_bytes())
                    .map_err(MemoError::Heap)?;
                Ok(word)
            })
    }

    /// Reclaims every cached [`OwnedWord`] on `heap` (`heap.live_objects() == 0`).
    pub fn release_all(&mut self, heap: &mut RtHeap) -> Result<usize, DirtyConeError> {
        self.engine.release_all(heap)
    }
}

fn hash_scc_fact_addr(role_tag: u8, scc_id: u32, members: &[CanonicalSpecId]) -> FactAddr {
    let mut fh = FactHasher::new(FactDomain::FactAddr);
    fh.write_u8(role_tag);
    fh.write_u32(scc_id);
    fh.write_u64(members.len() as u64);
    for &m in members {
        match m {
            CanonicalSpecId::Base(d) => {
                fh.write_u8(0);
                fh.write_u32(d.0);
            }
            CanonicalSpecId::Shared(s) => {
                fh.write_u8(1);
                fh.write_u32(s);
            }
        }
    }
    fh.finish()
}
