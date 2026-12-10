//! `@nonblocking` contract verification and stamped `O(V + E)` capability-policy
//! witness reconstruction (`PB22 P1-8 (2)`, `design/03-06 §6.7`, `design/04-04 §6.2`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, VecDeque};

use zed_diag::DiagDoc;
use zed_ds::DiGraph;
use zed_resolve::Capability;
use zed_span::Span;

use super::analyze::{
    CapNodeKey, CapNodeMeta, OrderCapBuilder, build_reverse_adj, reverse_bfs_witness,
    trace_next_hop_chain,
};
use super::capability::{CapabilityViolation, make_capability_violation};
use super::nonblocking::{NonblockingViolation, make_nonblocking_violation};
use super::{E_CAPABILITY_DENIED, OrderCapSummary};

impl OrderCapBuilder<'_> {
    pub(super) fn check_nonblocking_contracts(
        &self,
        graph: &DiGraph,
        summaries: &[OrderCapSummary],
    ) -> Vec<NonblockingViolation> {
        let mut violating = Vec::new();
        for (nid, meta) in self.nodes.iter().enumerate() {
            if !meta.declared_nonblocking || meta.body.is_none() {
                continue;
            }
            let status = &summaries[nid].nonblocking;
            if status.is_blocking() || (self.config.strict_nonblocking && status.is_assumed()) {
                violating.push(nid);
            }
        }
        if violating.is_empty() {
            return Vec::new();
        }
        let rev = build_reverse_adj(graph, self.nodes.len());
        let (next_hop, _) = reverse_bfs_witness(&rev, self.nodes.len(), |k| {
            if self.direct_nb_sites[k].is_blocking()
                || (self.config.strict_nonblocking && self.direct_nb_sites[k].is_assumed())
            {
                Some(self.nodes[k].span)
            } else {
                None
            }
        });
        violating
            .into_iter()
            .map(|nid| {
                let meta = &self.nodes[nid];
                let chain = trace_next_hop_chain(nid, &next_hop, &self.nodes);
                make_nonblocking_violation(
                    &meta.name,
                    meta.span,
                    chain,
                    summaries[nid].nonblocking.clone(),
                )
            })
            .collect()
    }

    pub(super) fn check_capability_policy(
        &self,
        graph: &DiGraph,
        summaries: &[OrderCapSummary],
    ) -> Vec<CapabilityViolation> {
        if !self.config.capability_policy.enforce {
            return Vec::new();
        }
        let mut denied_by_cap: BTreeMap<Capability, Vec<usize>> = BTreeMap::new();
        for (nid, meta) in self.nodes.iter().enumerate() {
            if matches!(meta.key, CapNodeKey::Lambda(_)) {
                continue;
            }
            for cap in &summaries[nid].capabilities.required {
                if !self.config.capability_policy.allows(cap) {
                    denied_by_cap.entry(cap.clone()).or_default().push(nid);
                }
            }
        }
        if denied_by_cap.is_empty() {
            return Vec::new();
        }
        let n = self.nodes.len();
        let rev = build_reverse_adj(graph, n);
        let cap_sources = self.index_denied_cap_sources();
        let mut bfs = StampedBfsScratch::new(n);
        let mut out = Vec::new();
        for (cap, callers) in denied_by_cap {
            let sources = cap_sources.get(&cap).map_or(&[][..], Vec::as_slice);
            bfs.run_reverse(&rev, sources);
            for nid in callers {
                let meta = &self.nodes[nid];
                let chain = bfs.trace_chain(nid, &self.nodes);
                let site_span = bfs.span_of(nid).unwrap_or(meta.span);
                out.push(make_capability_violation(
                    &meta.name,
                    cap.clone(),
                    chain,
                    site_span,
                    &self.config.capability_policy,
                ));
            }
        }
        out
    }

    /// Rejects any `@pure` or `@cryptosafe` declaration that directly or transitively
    /// reaches `port(Pmu)` (`R8-00/pmu-port`: PMU telemetry is never granted to
    /// `@pure` or `@cryptosafe` code).
    pub(super) fn check_pmu_forbidden_scopes(
        &self,
        graph: &DiGraph,
        summaries: &[OrderCapSummary],
    ) -> Vec<CapabilityViolation> {
        let pmu_cap = Capability::Port("Pmu".to_owned());
        let callers: Vec<usize> = self
            .nodes
            .iter()
            .enumerate()
            .filter(|(nid, meta)| {
                (meta.declared_pure || meta.declared_cryptosafe)
                    && summaries[*nid].capabilities.has_capability(&pmu_cap)
            })
            .map(|(nid, _)| nid)
            .collect();
        if callers.is_empty() {
            return Vec::new();
        }
        let n = self.nodes.len();
        let rev = build_reverse_adj(graph, n);
        let mut sources = Vec::new();
        for (k, sites) in self.direct_cap_sites.iter().enumerate() {
            if let Some((_, sp)) = sites.iter().find(|(c, _)| *c == pmu_cap) {
                sources.push((k, *sp));
            }
        }
        let mut bfs = StampedBfsScratch::new(n);
        bfs.run_reverse(&rev, &sources);
        callers
            .into_iter()
            .map(|nid| {
                let meta = &self.nodes[nid];
                let scope = if meta.declared_cryptosafe {
                    "@cryptosafe"
                } else {
                    "@pure"
                };
                let chain = bfs.trace_chain(nid, &self.nodes);
                let site_span = bfs.span_of(nid).unwrap_or(meta.span);
                let chain_txt = chain.join(" -> ");
                let diag = DiagDoc::error(
                    E_CAPABILITY_DENIED,
                    site_span,
                    format!(
                        "capability `port(Pmu)` is forbidden inside `{scope}` declaration `{}` along live call path `{chain_txt}`",
                        meta.name
                    ),
                )
                .with_note("remove PMU/heap telemetry from `@pure` and `@cryptosafe` scopes");
                CapabilityViolation {
                    decl_name: meta.name.clone(),
                    capability: pmu_cap.clone(),
                    call_chain: chain,
                    span: site_span,
                    suggested_grant_line: String::new(),
                    diag,
                }
            })
            .collect()
    }

    fn index_denied_cap_sources(&self) -> BTreeMap<Capability, Vec<(usize, Span)>> {
        let mut cap_sources: BTreeMap<Capability, Vec<(usize, Span)>> = BTreeMap::new();
        for (k, sites) in self.direct_cap_sites.iter().enumerate() {
            for (cap, sp) in sites {
                if !self.config.capability_policy.allows(cap) {
                    let entry = cap_sources.entry(cap.clone()).or_default();
                    if entry.last().is_none_or(|&(prev_k, _)| prev_k != k) {
                        entry.push((k, *sp));
                    }
                }
            }
        }
        cap_sources
    }
}

/// Reusable stamped reverse-BFS workspace avoiding `O(n)` zeroing per capability.
struct StampedBfsScratch {
    stamp: Vec<u32>,
    cur_stamp: u32,
    next_hop: Vec<Option<usize>>,
    spans: Vec<Option<Span>>,
    queue: VecDeque<usize>,
}

impl StampedBfsScratch {
    fn new(n: usize) -> Self {
        Self {
            stamp: vec![0u32; n],
            cur_stamp: 0,
            next_hop: vec![None; n],
            spans: vec![None; n],
            queue: VecDeque::new(),
        }
    }

    fn run_reverse(&mut self, rev: &[Vec<usize>], sources: &[(usize, Span)]) {
        if self.cur_stamp == u32::MAX {
            self.stamp.fill(0);
            self.cur_stamp = 0;
        }
        self.cur_stamp += 1;
        let mark = self.cur_stamp;
        self.queue.clear();
        for &(src, sp) in sources {
            if self.stamp[src] != mark {
                self.stamp[src] = mark;
                self.next_hop[src] = None;
                self.spans[src] = Some(sp);
                self.queue.push_back(src);
            }
        }
        while let Some(cur) = self.queue.pop_front() {
            let sp = self.spans[cur];
            for &pred in &rev[cur] {
                if self.stamp[pred] != mark {
                    self.stamp[pred] = mark;
                    self.next_hop[pred] = Some(cur);
                    self.spans[pred] = sp;
                    self.queue.push_back(pred);
                }
            }
        }
    }

    fn span_of(&self, nid: usize) -> Option<Span> {
        (self.stamp[nid] == self.cur_stamp)
            .then(|| self.spans[nid])
            .flatten()
    }

    fn trace_chain(&self, start: usize, nodes: &[CapNodeMeta]) -> Vec<String> {
        let mark = self.cur_stamp;
        let mut chain = Vec::new();
        let mut cur = Some(start);
        let mut steps = 0usize;
        while let Some(i) = cur {
            chain.push(nodes[i].name.clone());
            cur = if self.stamp[i] == mark {
                self.next_hop[i]
            } else {
                None
            };
            steps += 1;
            if steps > nodes.len() {
                break;
            }
        }
        chain
    }
}
