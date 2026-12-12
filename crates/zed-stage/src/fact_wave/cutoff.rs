//! `O(1)` zero-allocation incremental early-cutoff reuse cache and
//! `O(V_dirty + E_dirty)` forward dirty-cone propagation for settled
//! specialization facts (`design/05-02 §2.10(5)(3)`).

#![forbid(unsafe_code)]

use std::collections::VecDeque;
use std::collections::hash_map::Entry;

use zed_check::effects::FactSummary;
use zed_ds::{DiGraphBuilder, NodeId};
use zed_hash::{Digest, FastHashMap, FastHashSet};
use zed_intern::Interner;

use crate::StageLimits;
use crate::fact_wave::dag_wave::solve_dirty_subgraph_sccs;
use crate::fact_wave::scc_linear::{rebuild_edge_maps, solve_scc_facts_linear, tick_work};
use crate::fact_wave::{
    FactWaveError, FactWaveInput, FactWaveReport, SpecFactSeed, hash_settled_facts,
};
use crate::spec::SpecKey;
use crate::spec_dedup::{CanonicalSpecHash, CanonicalSpecId};

/// Result of an `O(1)` zero-allocation incremental early-cutoff check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EarlyCutoffOutcome {
    /// `(CanonicalSpecHash, local_fact_digest)` matched cached state; downstream
    /// callers reuse the cached settled fact digest in `O(1)` with zero recompute.
    ReuseUnchanged(Digest),
    /// Specialization body or local facts changed and requires dirty-cone recompute.
    DirtyRecompute,
}

#[derive(Clone, Debug)]
struct CachedSpecEntry {
    canonical_hash: CanonicalSpecHash,
    local_fact_digest: Digest,
    local_facts: FactSummary,
    settled_facts: FactSummary,
    settled_digest: Digest,
    is_cryptosafe: bool,
    clears_taints: bool,
}

/// Incremental early-cutoff report produced by [`FactWaveCache::apply_incremental_wave`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IncrementalWaveReport {
    /// Edited seeds whose `(CanonicalSpecHash, local_fact_digest)` matched cache in `O(1)`.
    pub seed_early_cutoffs: usize,
    /// Downstream callers whose recomputed settled fact digest matched cache (Adapton cutoff).
    pub caller_early_cutoffs: usize,
    /// Unique nodes actually recomputed in the minimal dirty forward cone.
    pub dirty_cone_recomputed: usize,
    /// Specializations whose settled fact digest actually changed in this wave.
    pub changed_settled: Vec<CanonicalSpecId>,
}

/// Condensed acyclic SCC node exported for `zed-driver::dirty_cone::DirtyConeEngine`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FactConeNode {
    /// Dense acyclic SCC index (`0..nodes.len()`).
    pub scc_id: u32,
    /// Strictly monotone topological rank (`rank(src) < rank(dst)` along all edges).
    pub rank: u32,
    /// Canonical specialization members belonging to this SCC.
    pub members: Vec<CanonicalSpecId>,
    /// Combined canonical digest of all members' settled facts.
    pub digest: Digest,
}

/// Directed edge between condensed acyclic SCCs (`callee_scc -> caller_scc`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FactConeEdge {
    /// Upstream callee SCC index (`rank(src) < rank(dst)`).
    pub src: u32,
    /// Downstream caller SCC index.
    pub dst: u32,
}

/// Acyclic condensed topology ready to feed into `DirtyConeEngine`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FactConeTopology {
    /// Condensed SCC nodes sorted by ascending topological rank.
    pub nodes: Vec<FactConeNode>,
    /// Acyclic dependency edges between condensed SCCs (`callee -> caller`).
    pub edges: Vec<FactConeEdge>,
}

/// Persistent incremental cache enabling `O(1)` zero-allocation early-cutoff
/// checks and `O(V_dirty + E_dirty)` forward dirty-cone fact recomputation.
#[derive(Clone, Debug, Default)]
pub struct FactWaveCache {
    entries: FastHashMap<CanonicalSpecId, CachedSpecEntry>,
    key_index: FastHashMap<SpecKey, CanonicalSpecId>,
    callees: FastHashMap<CanonicalSpecId, Vec<CanonicalSpecId>>,
    callers: FastHashMap<CanonicalSpecId, Vec<CanonicalSpecId>>,
}

impl FactWaveCache {
    /// Populates a fresh cache from an initial [`FactWaveInput`] and its
    /// quiescent [`FactWaveReport`].
    #[must_use]
    pub fn from_wave(input: &FactWaveInput, report: &FactWaveReport) -> Self {
        let mut cache = Self::default();
        for seed in &input.seeds {
            if let Some(settled) = report.get(seed.id) {
                cache.entries.insert(
                    seed.id,
                    CachedSpecEntry {
                        canonical_hash: seed.canonical_hash,
                        local_fact_digest: seed.local_fact_digest,
                        local_facts: seed.local_facts.clone(),
                        settled_facts: settled.facts.clone(),
                        settled_digest: settled.settled_digest,
                        is_cryptosafe: seed.is_cryptosafe,
                        clears_taints: seed.clears_taints,
                    },
                );
                for &key in &seed.merged_keys {
                    cache.key_index.insert(key, seed.id);
                }
            }
        }
        let _ = rebuild_edge_maps(&mut cache.callees, &mut cache.callers, &input.live_edges);
        cache
    }

    /// Returns the number of cached canonical specializations.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when the cache holds zero entries.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Strictly `O(1)` zero-allocation early-cutoff check for a canonical
    /// specialization (`design/05-02 §2.10(5)(3)`).
    #[inline]
    #[must_use]
    pub fn check_early_cutoff(
        &self,
        id: CanonicalSpecId,
        next_hash: CanonicalSpecHash,
        next_local_fact_digest: Digest,
    ) -> EarlyCutoffOutcome {
        if let Some(prev) = self.entries.get(&id)
            && prev.canonical_hash == next_hash
            && prev.local_fact_digest == next_local_fact_digest
        {
            return EarlyCutoffOutcome::ReuseUnchanged(prev.settled_digest);
        }
        EarlyCutoffOutcome::DirtyRecompute
    }

    /// Strictly `O(1)` zero-allocation early-cutoff check keyed by Level-1 [`SpecKey`].
    #[inline]
    #[must_use]
    pub fn check_key_early_cutoff(
        &self,
        key: SpecKey,
        next_hash: CanonicalSpecHash,
        next_local_fact_digest: Digest,
    ) -> EarlyCutoffOutcome {
        let Some(&id) = self.key_index.get(&key) else {
            return EarlyCutoffOutcome::DirtyRecompute;
        };
        self.check_early_cutoff(id, next_hash, next_local_fact_digest)
    }

    /// Zero-allocation `O(1)` lookup of the cached settled fact summary for `id`.
    #[must_use]
    pub fn settled_facts(&self, id: CanonicalSpecId) -> Option<&FactSummary> {
        self.entries.get(&id).map(|e| &e.settled_facts)
    }

    /// Zero-allocation `O(1)` lookup of the cached settled digest for `id`.
    #[must_use]
    pub fn settled_digest(&self, id: CanonicalSpecId) -> Option<Digest> {
        self.entries.get(&id).map(|e| e.settled_digest)
    }

    /// Applies an incremental batch of updated specialization seeds, cutting off
    /// unchanged edits in `O(1)` and recomputing strictly the minimal dirty
    /// forward caller cone `O(V_dirty + E_dirty)` with intermediate early cutoff.
    pub fn apply_incremental_wave(
        &mut self,
        edited_seeds: &[SpecFactSeed],
        updated_edges: Option<&[(CanonicalSpecId, CanonicalSpecId)]>,
        interner: &Interner,
        limits: StageLimits,
    ) -> Result<IncrementalWaveReport, FactWaveError> {
        let mut dirty_roots = Vec::new();
        let mut dirty_set = FastHashSet::default();
        if let Some(edges) = updated_edges {
            for cid in rebuild_edge_maps(&mut self.callees, &mut self.callers, edges) {
                if self.entries.contains_key(&cid) && dirty_set.insert(cid) {
                    dirty_roots.push(cid);
                }
            }
        }
        let mut seed_early_cutoffs = 0usize;
        for seed in edited_seeds {
            if !dirty_set.contains(&seed.id)
                && matches!(
                    self.check_early_cutoff(seed.id, seed.canonical_hash, seed.local_fact_digest),
                    EarlyCutoffOutcome::ReuseUnchanged(_)
                )
            {
                seed_early_cutoffs = seed_early_cutoffs.saturating_add(1);
                continue;
            }
            let prev = self.entries.get(&seed.id);
            let prev_settled = prev.map_or_else(FactSummary::empty, |e| e.settled_facts.clone());
            let prev_digest = prev.map_or(Digest::ZERO, |e| e.settled_digest);
            self.entries.insert(
                seed.id,
                CachedSpecEntry {
                    canonical_hash: seed.canonical_hash,
                    local_fact_digest: seed.local_fact_digest,
                    local_facts: seed.local_facts.clone(),
                    settled_facts: prev_settled,
                    settled_digest: prev_digest,
                    is_cryptosafe: seed.is_cryptosafe,
                    clears_taints: seed.clears_taints,
                },
            );
            for &key in &seed.merged_keys {
                self.key_index.insert(key, seed.id);
            }
            if dirty_set.insert(seed.id) {
                dirty_roots.push(seed.id);
            }
        }
        if dirty_roots.is_empty() {
            return Ok(IncrementalWaveReport {
                seed_early_cutoffs,
                caller_early_cutoffs: 0,
                dirty_cone_recomputed: 0,
                changed_settled: Vec::new(),
            });
        }
        self.propagate_dirty_cone(&dirty_roots, seed_early_cutoffs, interner, limits)
    }

    /// Exports the cached specialization call graph as an acyclic condensed
    /// [`FactConeTopology`] (`rank(callee_scc) < rank(caller_scc)`), ready to
    /// drive `zed-driver::dirty_cone::DirtyConeEngine`.
    #[must_use]
    pub fn export_dirty_cone_topology(&self) -> FactConeTopology {
        let mut ids: Vec<CanonicalSpecId> = self.entries.keys().copied().collect();
        ids.sort_unstable();
        let mut idx_map = FastHashMap::default();
        for (i, &id) in ids.iter().enumerate() {
            idx_map.insert(id, i);
        }
        let mut gb = DiGraphBuilder::with_nodes(ids.len());
        for (ci, &caller) in ids.iter().enumerate() {
            if let Some(adj) = self.callees.get(&caller) {
                for &callee in adj {
                    if let Some(&ti) = idx_map.get(&callee) {
                        gb.add_edge(NodeId(ti as u32), NodeId(ci as u32));
                    }
                }
            }
        }
        let g = gb.build();
        let (comps, node_ranks, _) = solve_dirty_subgraph_sccs(&g);
        let mut member_to_scc = vec![0u32; ids.len()];
        let mut nodes = Vec::with_capacity(comps.len());
        for (si, comp) in comps.iter().enumerate() {
            let scc_id = u32::try_from(si).unwrap_or(u32::MAX);
            let mut members = Vec::with_capacity(comp.len());
            let mut rank = 0u32;
            let mut h = zed_hash::Hasher::new(zed_hash::Domain::Zir);
            for &mi in comp {
                member_to_scc[mi] = scc_id;
                rank = node_ranks[mi];
                let cid = ids[mi];
                members.push(cid);
                if let Some(e) = self.entries.get(&cid) {
                    h.write_digest(e.settled_digest);
                }
            }
            nodes.push(FactConeNode {
                scc_id,
                rank,
                members,
                digest: h.finish(),
            });
        }
        let mut edge_set = FastHashSet::default();
        let mut edges = Vec::new();
        for (ci, &caller) in ids.iter().enumerate() {
            if let Some(adj) = self.callees.get(&caller) {
                let dst = member_to_scc[ci];
                for &callee in adj {
                    if let Some(&ti) = idx_map.get(&callee) {
                        let src = member_to_scc[ti];
                        if src != dst && edge_set.insert((src, dst)) {
                            edges.push(FactConeEdge { src, dst });
                        }
                    }
                }
            }
        }
        edges.sort_unstable_by_key(|e| (e.src, e.dst));
        FactConeTopology { nodes, edges }
    }

    fn collect_dirty_cone(
        &self,
        dirty_roots: &[CanonicalSpecId],
        work: &mut u64,
        limits: StageLimits,
    ) -> Result<(Vec<CanonicalSpecId>, FastHashMap<CanonicalSpecId, usize>), FactWaveError> {
        let mut cone_ids = Vec::new();
        let mut in_cone = FastHashMap::default();
        let mut q = VecDeque::new();
        for &r in dirty_roots {
            if let Entry::Vacant(slot) = in_cone.entry(r) {
                slot.insert(cone_ids.len());
                cone_ids.push(r);
                q.push_back(r);
            }
        }
        while let Some(u) = q.pop_front() {
            tick_work(work, 1, limits)?;
            if let Some(cs) = self.callers.get(&u) {
                for &caller in cs {
                    if self.entries.contains_key(&caller)
                        && let Entry::Vacant(slot) = in_cone.entry(caller)
                    {
                        slot.insert(cone_ids.len());
                        cone_ids.push(caller);
                        q.push_back(caller);
                    }
                }
            }
        }
        Ok((cone_ids, in_cone))
    }

    fn propagate_dirty_cone(
        &mut self,
        dirty_roots: &[CanonicalSpecId],
        seed_early_cutoffs: usize,
        interner: &Interner,
        limits: StageLimits,
    ) -> Result<IncrementalWaveReport, FactWaveError> {
        let mut work = 0u64;
        let (cone_ids, in_cone) = self.collect_dirty_cone(dirty_roots, &mut work, limits)?;
        let mut gb = DiGraphBuilder::with_nodes(cone_ids.len());
        for (ci, &caller) in cone_ids.iter().enumerate() {
            if let Some(adj) = self.callees.get(&caller) {
                for &callee in adj {
                    if let Some(&ti) = in_cone.get(&callee) {
                        gb.add_edge(NodeId(ti as u32), NodeId(ci as u32));
                    }
                }
            }
        }
        let (comps, _, _) = solve_dirty_subgraph_sccs(&gb.build());
        let root_set: FastHashSet<CanonicalSpecId> = dirty_roots.iter().copied().collect();
        let mut changed_set = FastHashSet::default();
        let mut changed_settled = Vec::new();
        let mut caller_early_cutoffs = 0usize;
        let mut recomputed = 0usize;

        for comp in comps {
            let needs_eval = comp.iter().any(|&li| {
                let cid = cone_ids[li];
                root_set.contains(&cid)
                    || self
                        .callees
                        .get(&cid)
                        .is_some_and(|adj| adj.iter().any(|c| changed_set.contains(c)))
            });
            if !needs_eval {
                continue;
            }
            let comp_ids: Vec<CanonicalSpecId> = comp.iter().map(|&li| cone_ids[li]).collect();
            let comp_changed = self.recompute_dirty_scc(&comp_ids, interner, &mut work, limits)?;
            recomputed = recomputed.saturating_add(comp_ids.len());
            for (cid, did_change) in comp_changed {
                if did_change {
                    changed_set.insert(cid);
                    changed_settled.push(cid);
                } else if !root_set.contains(&cid) {
                    caller_early_cutoffs = caller_early_cutoffs.saturating_add(1);
                }
            }
        }
        changed_settled.sort_unstable();
        Ok(IncrementalWaveReport {
            seed_early_cutoffs,
            caller_early_cutoffs,
            dirty_cone_recomputed: recomputed,
            changed_settled,
        })
    }

    fn recompute_dirty_scc(
        &mut self,
        members: &[CanonicalSpecId],
        interner: &Interner,
        work: &mut u64,
        limits: StageLimits,
    ) -> Result<Vec<(CanonicalSpecId, bool)>, FactWaveError> {
        let idx_local: FastHashMap<CanonicalSpecId, usize> =
            members.iter().enumerate().map(|(i, &m)| (m, i)).collect();
        let mut prev_digests = Vec::with_capacity(members.len());
        let mut locals = Vec::with_capacity(members.len());
        let mut clears = Vec::with_capacity(members.len());
        let mut intra = vec![Vec::new(); members.len()];
        let mut ext_joined = vec![FactSummary::empty(); members.len()];
        for (li, &m) in members.iter().enumerate() {
            tick_work(work, 1, limits)?;
            let Some(e) = self.entries.get(&m) else {
                prev_digests.push(Digest::ZERO);
                locals.push(FactSummary::empty());
                clears.push(false);
                continue;
            };
            prev_digests.push(e.settled_digest);
            locals.push(e.local_facts.clone());
            clears.push(e.clears_taints);
            if let Some(adj) = self.callees.get(&m) {
                for &callee in adj {
                    tick_work(work, 1, limits)?;
                    if let Some(&cl) = idx_local.get(&callee) {
                        intra[li].push(cl);
                    } else if let Some(ce) = self.entries.get(&callee) {
                        ext_joined[li].join_in_place(&ce.settled_facts);
                    }
                }
            }
        }
        let solved = solve_scc_facts_linear(&locals, &clears, &intra, &ext_joined);
        let mut out = Vec::with_capacity(members.len());
        for (li, (&m, new_facts)) in members.iter().zip(solved).enumerate() {
            if let Some(e) = self.entries.get_mut(&m) {
                let new_digest = hash_settled_facts(
                    m,
                    e.canonical_hash,
                    &new_facts,
                    e.is_cryptosafe,
                    e.clears_taints,
                    interner,
                );
                let did_change = new_digest != prev_digests[li];
                e.settled_facts = new_facts;
                e.settled_digest = new_digest;
                out.push((m, did_change));
            }
        }
        Ok(out)
    }
}
