//! Quiescent barrier-gated dirty-node fact-wave orchestration, input
//! normalization, and guard-arm assembly (`design/05-02 §2.10(5)`).

#![forbid(unsafe_code)]

use std::mem::size_of;

use zed_check::effects::FactSummary;
use zed_hash::FastHashMap;
use zed_intern::Interner;

use crate::fact_wave::dag_wave::{evaluate_pending_guards, run_single_quiescent_wave};
use crate::fact_wave::{
    FactWaveError, FactWaveGuard, FactWaveInput, FactWaveReport, SettledSpecFacts, SpecFactSeed,
    compute_wave_digest, hash_settled_facts,
};
use crate::spec_dedup::CanonicalSpecId;
use crate::{StageError, StageLimits};

pub(crate) struct WaveBudget {
    limits: StageLimits,
    work: u64,
    mem: usize,
}

impl WaveBudget {
    pub(crate) const fn new(limits: StageLimits) -> Self {
        Self {
            limits,
            work: 0,
            mem: 0,
        }
    }

    pub(crate) fn tick(&mut self, steps: u64) -> Result<(), FactWaveError> {
        self.work = self.work.saturating_add(steps);
        if self.work > self.limits.work_limit {
            return Err(StageError::WorkLimitExceeded {
                limit: self.limits.work_limit,
            }
            .into());
        }
        Ok(())
    }

    pub(crate) fn charge_bytes(&mut self, bytes: usize) -> Result<(), FactWaveError> {
        self.mem = self.mem.saturating_add(bytes);
        if self.mem > self.limits.mem_limit_bytes {
            return Err(StageError::MemoryLimitExceeded {
                limit: self.limits.mem_limit_bytes,
            }
            .into());
        }
        Ok(())
    }
}

pub(crate) struct NormalizedWave<'a> {
    pub(crate) seeds: Vec<&'a SpecFactSeed>,
    pub(crate) idx_by_id: FastHashMap<CanonicalSpecId, usize>,
    pub(crate) base_callees: Vec<Vec<usize>>,
    pub(crate) guards: Vec<IndexedGuard<'a>>,
    pub(crate) has_pe_barriers: bool,
}

pub(crate) struct IndexedGuard<'a> {
    pub(crate) spec: &'a FactWaveGuard,
    pub(crate) owner: usize,
    pub(crate) subject: usize,
    pub(crate) then_callees: Vec<usize>,
    pub(crate) else_callees: Vec<usize>,
}

struct WaveTotals {
    waves_run: usize,
    barriers_drained: usize,
    sccs_solved: usize,
    nodes_propagated: usize,
    pruned_edges_severed: usize,
    guard_decisions: Vec<(u32, bool)>,
    quiescence_ok: bool,
}

/// Executes quiescent dirty-node fact-wave propagation gated behind `PeOutcome`
/// barriers in [`crate::CompileDag`] until global fixpoint (`O(V + E)` per wave).
pub fn run_fact_waves(
    input: &FactWaveInput,
    interner: &Interner,
    limits: StageLimits,
) -> Result<FactWaveReport, FactWaveError> {
    let mut budget = WaveBudget::new(limits);
    let norm = normalize_input(input, &mut budget)?;
    if norm.seeds.is_empty() {
        return Ok(empty_report(input.upstream_pruned_edges));
    }
    if !norm.has_pe_barriers && norm.guards.is_empty() && input.live_edges.is_empty() {
        return build_fast_path_report(&norm, input.upstream_pruned_edges, interner, &mut budget);
    }

    let mut guard_state: Vec<Option<bool>> = vec![None; norm.guards.len()];
    let mut totals = WaveTotals {
        waves_run: 0,
        barriers_drained: 0,
        sccs_solved: 0,
        nodes_propagated: 0,
        pruned_edges_severed: input.upstream_pruned_edges,
        guard_decisions: Vec::with_capacity(norm.guards.len()),
        quiescence_ok: true,
    };
    let mut facts: Vec<FactSummary>;
    let mut scc_ranks: Vec<u32>;

    loop {
        totals.waves_run = totals.waves_run.saturating_add(1);
        budget.tick(1)?;
        let (local_facts, active_callees) = assemble_wave_graph(&norm, &guard_state, &mut budget)?;
        let (solved_facts, ranks, stats) =
            run_single_quiescent_wave(&norm, &local_facts, &active_callees, &mut budget)?;
        facts = solved_facts;
        scc_ranks = ranks;
        totals.barriers_drained = totals
            .barriers_drained
            .saturating_add(stats.barriers_drained);
        totals.sccs_solved = totals.sccs_solved.saturating_add(stats.sccs_solved);
        totals.nodes_propagated = totals
            .nodes_propagated
            .saturating_add(stats.nodes_propagated);
        totals.quiescence_ok &= stats.quiescence_ok;

        let changed = evaluate_pending_guards(
            &norm,
            &active_callees,
            &facts,
            &mut guard_state,
            &mut totals.guard_decisions,
            &mut totals.pruned_edges_severed,
            &mut budget,
        )?;
        if !changed {
            break;
        }
    }
    Ok(finalize_wave_report(
        norm, facts, &scc_ranks, totals, interner,
    ))
}

fn empty_report(upstream_pruned_edges: usize) -> FactWaveReport {
    FactWaveReport {
        settled: Vec::new(),
        index_by_id: FastHashMap::default(),
        waves_run: 0,
        pe_barriers_drained: 0,
        iterable_sccs_solved: 0,
        nodes_propagated: 0,
        pruned_edges_severed: upstream_pruned_edges,
        guard_decisions: Vec::new(),
        zero_overhead_fast_path: true,
        barrier_quiescence_verified: true,
        wave_digest: compute_wave_digest(&[]),
    }
}

fn finalize_wave_report(
    norm: NormalizedWave<'_>,
    mut facts: Vec<FactSummary>,
    scc_ranks: &[u32],
    totals: WaveTotals,
    interner: &Interner,
) -> FactWaveReport {
    let mut settled = Vec::with_capacity(norm.seeds.len());
    for (i, seed) in norm.seeds.iter().enumerate() {
        let mut f = std::mem::take(&mut facts[i]);
        if seed.clears_taints {
            f.taints.clear();
        }
        let digest = hash_settled_facts(
            seed.id,
            seed.canonical_hash,
            &f,
            seed.is_cryptosafe,
            seed.clears_taints,
            interner,
        );
        settled.push(SettledSpecFacts {
            id: seed.id,
            canonical_hash: seed.canonical_hash,
            local_fact_digest: seed.local_fact_digest,
            effects: f.effects,
            facts: f,
            settled_digest: digest,
            scc_rank: scc_ranks[i],
        });
    }
    let wave_digest = compute_wave_digest(&settled);
    FactWaveReport {
        settled,
        index_by_id: norm.idx_by_id,
        waves_run: totals.waves_run,
        pe_barriers_drained: totals.barriers_drained,
        iterable_sccs_solved: totals.sccs_solved,
        nodes_propagated: totals.nodes_propagated,
        pruned_edges_severed: totals.pruned_edges_severed,
        guard_decisions: totals.guard_decisions,
        zero_overhead_fast_path: false,
        barrier_quiescence_verified: totals.quiescence_ok,
        wave_digest,
    }
}

fn normalize_input<'a>(
    input: &'a FactWaveInput,
    budget: &mut WaveBudget,
) -> Result<NormalizedWave<'a>, FactWaveError> {
    let mut seeds: Vec<&'a SpecFactSeed> = input.seeds.iter().collect();
    seeds.sort_unstable_by_key(|s| s.id);
    budget.charge_bytes(seeds.len().saturating_mul(size_of::<usize>() * 4))?;

    let mut idx_by_id = FastHashMap::default();
    let mut has_pe_barriers = false;
    for (i, seed) in seeds.iter().enumerate() {
        if idx_by_id.insert(seed.id, i).is_some() {
            return Err(FactWaveError::DuplicateSeed { id: seed.id });
        }
        has_pe_barriers |= seed.has_pe_barrier;
    }

    let mut base_callees = vec![Vec::new(); seeds.len()];
    for &(caller, callee) in &input.live_edges {
        budget.tick(1)?;
        let Some(&ci) = idx_by_id.get(&caller) else {
            return Err(FactWaveError::UnknownSpec { id: caller });
        };
        let Some(&ti) = idx_by_id.get(&callee) else {
            return Err(FactWaveError::UnknownSpec { id: callee });
        };
        base_callees[ci].push(ti);
    }
    for adj in &mut base_callees {
        adj.sort_unstable();
        adj.dedup();
    }

    let guards = index_guards(&input.guards, &idx_by_id)?;
    Ok(NormalizedWave {
        seeds,
        idx_by_id,
        base_callees,
        guards,
        has_pe_barriers,
    })
}

fn index_guards<'a>(
    raw_guards: &'a [FactWaveGuard],
    idx_by_id: &FastHashMap<CanonicalSpecId, usize>,
) -> Result<Vec<IndexedGuard<'a>>, FactWaveError> {
    let mut sorted: Vec<&'a FactWaveGuard> = raw_guards.iter().collect();
    sorted.sort_unstable_by_key(|g| (g.owner, g.id));
    let mut out = Vec::with_capacity(sorted.len());
    for g in sorted {
        let Some(&owner) = idx_by_id.get(&g.owner) else {
            return Err(FactWaveError::UnknownSpec { id: g.owner });
        };
        let Some(&subject) = idx_by_id.get(&g.subject) else {
            return Err(FactWaveError::UnknownSpec { id: g.subject });
        };
        let then_callees = map_callee_ids(&g.then_arm.callees, idx_by_id)?;
        let else_callees = map_callee_ids(&g.else_arm.callees, idx_by_id)?;
        out.push(IndexedGuard {
            spec: g,
            owner,
            subject,
            then_callees,
            else_callees,
        });
    }
    Ok(out)
}

fn map_callee_ids(
    ids: &[CanonicalSpecId],
    idx_by_id: &FastHashMap<CanonicalSpecId, usize>,
) -> Result<Vec<usize>, FactWaveError> {
    let mut out = Vec::with_capacity(ids.len());
    for &c in ids {
        let Some(&ci) = idx_by_id.get(&c) else {
            return Err(FactWaveError::UnknownSpec { id: c });
        };
        out.push(ci);
    }
    Ok(out)
}

fn build_fast_path_report(
    norm: &NormalizedWave<'_>,
    upstream_pruned_edges: usize,
    interner: &Interner,
    budget: &mut WaveBudget,
) -> Result<FactWaveReport, FactWaveError> {
    let mut settled = Vec::with_capacity(norm.seeds.len());
    for seed in &norm.seeds {
        budget.tick(1)?;
        let mut f = seed.local_facts.clone();
        if seed.clears_taints {
            f.taints.clear();
        }
        let digest = hash_settled_facts(
            seed.id,
            seed.canonical_hash,
            &f,
            seed.is_cryptosafe,
            seed.clears_taints,
            interner,
        );
        settled.push(SettledSpecFacts {
            id: seed.id,
            canonical_hash: seed.canonical_hash,
            local_fact_digest: seed.local_fact_digest,
            effects: f.effects,
            facts: f,
            settled_digest: digest,
            scc_rank: 0,
        });
    }
    let wave_digest = compute_wave_digest(&settled);
    Ok(FactWaveReport {
        settled,
        index_by_id: norm.idx_by_id.clone(),
        waves_run: 0,
        pe_barriers_drained: 0,
        iterable_sccs_solved: 0,
        nodes_propagated: 0,
        pruned_edges_severed: upstream_pruned_edges,
        guard_decisions: Vec::new(),
        zero_overhead_fast_path: true,
        barrier_quiescence_verified: true,
        wave_digest,
    })
}

fn assemble_wave_graph(
    norm: &NormalizedWave<'_>,
    guard_state: &[Option<bool>],
    budget: &mut WaveBudget,
) -> Result<(Vec<FactSummary>, Vec<Vec<usize>>), FactWaveError> {
    let n = norm.seeds.len();
    let mut local_facts: Vec<FactSummary> =
        norm.seeds.iter().map(|s| s.local_facts.clone()).collect();
    let mut callees = norm.base_callees.clone();
    for (gi, g) in norm.guards.iter().enumerate() {
        budget.tick(1)?;
        let owner = g.owner;
        let keep_both = norm.seeds[owner].is_cryptosafe;
        let include_then = guard_state[gi].is_none_or(|b| b || keep_both);
        let include_else = guard_state[gi].is_none_or(|b| !b || keep_both);
        if include_then {
            local_facts[owner].join_in_place(&g.spec.then_arm.local_facts);
            callees[owner].extend_from_slice(&g.then_callees);
        }
        if include_else {
            local_facts[owner].join_in_place(&g.spec.else_arm.local_facts);
            callees[owner].extend_from_slice(&g.else_callees);
        }
    }
    for adj in &mut callees {
        adj.sort_unstable();
        adj.dedup();
    }
    budget.charge_bytes(n.saturating_mul(size_of::<usize>() * 2))?;
    Ok((local_facts, callees))
}
