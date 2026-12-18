//! Quiescent dirty-node fact-wave propagation and incremental early-cutoff
//! reuse for per-specialization `Effects`, `TaintSummary`, `CapabilitySummary`,
//! and `FacetSummary` `Iterable` SCCs gated behind `PeOutcome` barriers in
//! [`crate::CompileDag`] (`design/05-02 §2.10(5)`).
//!
//! Guarantees:
//! - Every `Iterable` fact SCC solves strictly after all upstream
//!   `PeSpecialize` and `GuardSelect` barriers in its cone reach quiescence
//!   (`pe_dirty_preds == 0`).
//! - Pruned dead-branch arms (`NodeStatus::Pruned`) contribute zero live call
//!   edges, external effects, taints, capability grants, or facets.
//! - Self-referential fact-dependent guards (`Once` cycle through a settled
//!   fact summary) are rejected deterministically with an exact
//!   [`CycleWitness`].
//! - All-dynamic units with zero `PeSpecialize` nodes take the zero-overhead
//!   fast path (`waves_run == 0`, zero clone wave overhead).
//! - Incremental edits whose `(CanonicalSpecHash, local_fact_digest)` match
//!   the cached entry cut off in `O(1)` with zero heap allocation.

#![forbid(unsafe_code)]

mod cutoff;
mod dag_wave;
mod scc_linear;
mod solve;

use thiserror::Error;
use zed_check::effects::{ExternalEffects, FactSummary};
use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::{Interner, SymId};
use zed_resolve::DefId;
use zed_span::Span;
use zed_zir::{ApplyTarget, FuncId, NodeKind, ZirModule};

use crate::dag::CycleWitness;
use crate::spec::SpecKey;
use crate::spec_dedup::{CanonicalSpecHash, CanonicalSpecId, hash_canonical_facts};
use crate::{StageError, StageLimits, StagedUnit};

pub use self::cutoff::{
    EarlyCutoffOutcome, FactConeEdge, FactConeNode, FactConeTopology, FactWaveCache,
    IncrementalWaveReport,
};
pub use self::solve::run_fact_waves;

/// Explicit domain-separation prefix for settled fact-wave digests.
pub const DOM_FACT_WAVE_V1: &[u8] = b"zed.stage.fact_wave.v1";

const TAG_SETTLED_FACTS: u8 = 0x81;
const TAG_WAVE_DIGEST: u8 = 0x82;

/// Normative per-specialization `Iterable` fact summary category (`design/05-02 §2.10(5)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FactKind {
    /// Implicit external effects (`readsExternal`, `writesExternal`, order-dependent reads).
    Effects,
    /// Security taint label propagation (`#clean < #untrusted`, sanitizer boundaries).
    TaintSummary,
    /// Capability grant propagation across live calls.
    CapabilitySummary,
    /// User and prelude facet summary propagation.
    FacetSummary,
}

/// Compile-time fact predicate evaluated by a downstream [`FactWaveGuard`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FactGuardPred {
    /// True iff `subject` settles with `writesExternal == true`.
    WritesExternal,
    /// True iff `subject` settles with `readsExternal == true`.
    ReadsExternal,
    /// True iff `subject` settles with `!readsExternal && !writesExternal`.
    IsPure,
    /// True iff `subject`'s settled `TaintSummary` contains `SymId`.
    HasTaint(SymId),
    /// True iff `subject`'s settled `CapabilitySummary` contains `SymId`.
    HasCapabilityGrant(SymId),
    /// True iff `subject`'s settled `FacetSummary` contains `SymId`.
    HasFacet(SymId),
}

impl FactGuardPred {
    /// Evaluates this predicate against a settled [`FactSummary`].
    #[must_use]
    pub fn matches(self, facts: &FactSummary) -> bool {
        match self {
            Self::WritesExternal => facts.effects.writes_external,
            Self::ReadsExternal => facts.effects.reads_external,
            Self::IsPure => facts.effects.is_pure(),
            Self::HasTaint(sym) => facts.has_taint(sym),
            Self::HasCapabilityGrant(sym) => facts.has_capability_grant(sym),
            Self::HasFacet(sym) => facts.has_facet(sym),
        }
    }
}

/// Conditional arm attached to a downstream fact-dependent [`FactWaveGuard`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct GuardArmSpec {
    /// Direct local facts contributed only when this arm survives pruning.
    pub local_facts: FactSummary,
    /// Direct live specialized callees invoked only when this arm survives pruning.
    pub callees: Vec<CanonicalSpecId>,
}

/// Downstream compile-time guard branching on a specialization's settled fact
/// summary (`design/05-02 §2.10(5)(2)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FactWaveGuard {
    /// Stable deterministic guard identifier.
    pub id: u32,
    /// Specialization owning the conditional expression.
    pub owner: CanonicalSpecId,
    /// Specialization whose settled fact summary is queried by `predicate`.
    pub subject: CanonicalSpecId,
    /// Fact predicate deciding which arm survives.
    pub predicate: FactGuardPred,
    /// Facts and callees reachable when `predicate` evaluates to `true`.
    pub then_arm: GuardArmSpec,
    /// Facts and callees reachable when `predicate` evaluates to `false`.
    pub else_arm: GuardArmSpec,
    /// Source span for cycle-witness diagnostics.
    pub span: Span,
}

/// Per-specialization local seed entering quiescent fact-wave propagation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpecFactSeed {
    /// Post-deduplication canonical specialization handle (`Base(def)` or `Shared(idx)`).
    pub id: CanonicalSpecId,
    /// Representative source definition.
    pub source_def: DefId,
    /// Level-2 post-fold `CanonicalSpecHash(R)`.
    pub canonical_hash: CanonicalSpecHash,
    /// Local (pre-call-propagation) fact digest used for `O(1)` early-cutoff checks.
    pub local_fact_digest: Digest,
    /// Local facts arising directly inside `id`'s live (non-pruned) body.
    pub local_facts: FactSummary,
    /// All Level-1 [`SpecKey`]s unified onto `id`.
    pub merged_keys: Vec<SpecKey>,
    /// Whether `id` is annotated `@cryptosafe` (secret arms never pruned).
    pub is_cryptosafe: bool,
    /// Whether `id` is a `@sanitizer` clearing incoming taint labels on return.
    pub clears_taints: bool,
    /// Whether `id` originated from an active `PeSpecialize` barrier node.
    pub has_pe_barrier: bool,
    /// Optional source span for diagnostics.
    pub span: Span,
}

/// Complete input bundle for [`run_fact_waves`].
#[derive(Clone, Debug, Default)]
pub struct FactWaveInput {
    /// Per-specialization local fact seeds.
    pub seeds: Vec<SpecFactSeed>,
    /// Live (post-pruning, post-deduplication) call edges `(caller, callee)`.
    pub live_edges: Vec<(CanonicalSpecId, CanonicalSpecId)>,
    /// Number of dead-branch call edges already pruned upstream by `GuardSelect`.
    pub upstream_pruned_edges: usize,
    /// Optional downstream guards branching on settled fact summaries.
    pub guards: Vec<FactWaveGuard>,
}

/// Settled quiescent fact summary for one canonical specialization.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SettledSpecFacts {
    /// Canonical specialization handle.
    pub id: CanonicalSpecId,
    /// Post-fold `CanonicalSpecHash(R)`.
    pub canonical_hash: CanonicalSpecHash,
    /// Local pre-propagation fact digest.
    pub local_fact_digest: Digest,
    /// Settled live-path external effects.
    pub effects: ExternalEffects,
    /// Settled live-path unified fact summary (`Effects`, `Taint`, `Capability`, `Facet`).
    pub facts: FactSummary,
    /// Deterministic BLAKE3 digest of `(DOM_FACT_WAVE_V1 || canonical_hash || settled_facts)`.
    pub settled_digest: Digest,
    /// SCC topological rank in the quiescent specialized call graph.
    pub scc_rank: u32,
}

/// Deterministic report produced by [`run_fact_waves`] and [`verify_staged_fact_waves`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FactWaveReport {
    /// Settled facts indexed in deterministic ascending [`CanonicalSpecId`] order.
    pub settled: Vec<SettledSpecFacts>,
    /// `O(1)` lookup index from [`CanonicalSpecId`] to slot in [`Self::settled`].
    pub index_by_id: FastHashMap<CanonicalSpecId, usize>,
    /// Number of monotone dirty-node waves executed until global quiescence.
    pub waves_run: usize,
    /// Number of `PeSpecialize` and `GuardSelect` barriers drained before SCC solving.
    pub pe_barriers_drained: usize,
    /// Number of `Iterable` fact SCCs solved after cone quiescence (`pe_dirty_preds == 0`).
    pub iterable_sccs_solved: usize,
    /// Total live nodes propagated across all waves.
    pub nodes_propagated: usize,
    /// Total dead-branch edges severed (upstream + guard-promoted waves).
    pub pruned_edges_severed: usize,
    /// Guard decisions recorded as `(guard_id, predicate_was_true)`.
    pub guard_decisions: Vec<(u32, bool)>,
    /// True iff zero `PeSpecialize` barriers and zero guards allowed the all-dynamic fast path.
    pub zero_overhead_fast_path: bool,
    /// True iff every `Iterable` fact SCC executed with `pe_dirty_preds == 0` verified.
    pub barrier_quiescence_verified: bool,
    /// Canonical BLAKE3 digest over all settled specialization facts (thread-count invariant).
    pub wave_digest: Digest,
}

impl FactWaveReport {
    /// Zero-allocation `O(1)` lookup of settled facts for `id`.
    #[must_use]
    pub fn get(&self, id: CanonicalSpecId) -> Option<&SettledSpecFacts> {
        self.index_by_id.get(&id).and_then(|&i| self.settled.get(i))
    }

    /// Zero-allocation `O(1)` lookup of settled [`ExternalEffects`] for `id`.
    #[must_use]
    pub fn effects_of(&self, id: CanonicalSpecId) -> ExternalEffects {
        self.get(id).map_or(ExternalEffects::PURE, |s| s.effects)
    }

    /// Zero-allocation `O(1)` lookup of settled [`FactSummary`] for `id`.
    #[must_use]
    pub fn facts_of(&self, id: CanonicalSpecId) -> Option<&FactSummary> {
        self.get(id).map(|s| &s.facts)
    }
}

/// Fail-closed errors returned by [`run_fact_waves`] and [`FactWaveCache`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum FactWaveError {
    /// Explicit staging resource limit (`W` or `M`) exceeded during wave propagation.
    #[error(transparent)]
    Stage(#[from] StageError),
    /// A `Once` fact-dependent guard formed a self-referential paradox cycle.
    #[error("self-referential fact guard {guard_id} forms a Wait-SCC cycle through Once node")]
    SelfReferentialFactGuard {
        /// Identifier of the offending [`FactWaveGuard`].
        guard_id: u32,
        /// Exact shortest-cycle witness from [`crate::CompileDag`].
        witness: CycleWitness,
    },
    /// Duplicate [`CanonicalSpecId`] seed supplied to [`run_fact_waves`].
    #[error("duplicate canonical specialization seed {id:?}")]
    DuplicateSeed {
        /// Duplicated canonical handle.
        id: CanonicalSpecId,
    },
    /// An edge or guard referenced a specialization absent from `seeds`.
    #[error("fact-wave reference to unknown canonical specialization {id:?}")]
    UnknownSpec {
        /// Missing canonical handle.
        id: CanonicalSpecId,
    },
    /// Settled wave summary drifted from a pre-certified `SpecDedupTable` entry.
    #[error("fact-wave summary mismatch for {id:?}")]
    SummaryDrift {
        /// Specialization whose recomputed summary failed verification.
        id: CanonicalSpecId,
    },
}

/// Computes the canonical BLAKE3 digest for one settled specialization entry.
#[must_use]
pub fn hash_settled_facts(
    id: CanonicalSpecId,
    canonical_hash: CanonicalSpecHash,
    facts: &FactSummary,
    is_cryptosafe: bool,
    clears_taints: bool,
    interner: &Interner,
) -> Digest {
    let fact_digest = hash_canonical_facts(
        facts.effects,
        facts,
        is_cryptosafe,
        clears_taints,
        None,
        interner,
    );
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(TAG_SETTLED_FACTS);
    h.write_bytes(DOM_FACT_WAVE_V1);
    write_canonical_id(&mut h, id);
    h.write_digest(canonical_hash.as_digest());
    h.write_digest(fact_digest);
    h.finish()
}

/// Extracts the live post-deduplication specialized call graph from a compiled
/// [`StagedUnit`], executes quiescent dirty-node fact-wave propagation gated
/// behind `PeOutcome` barriers, and certifies consistency with
/// [`crate::SpecDedupTable`].
pub fn verify_staged_fact_waves(
    unit: &StagedUnit,
    interner: &Interner,
    limits: StageLimits,
) -> Result<FactWaveReport, FactWaveError> {
    let input = extract_staged_fact_wave_input(unit);
    let report = run_fact_waves(&input, interner, limits)?;
    for entry in &report.settled {
        if let Some(dedup_entry) = unit.spec_dedup.table.entry(entry.id)
            && (!entry.effects.reads_external && dedup_entry.effects.reads_external
                || !entry.effects.writes_external && dedup_entry.effects.writes_external)
        {
            return Err(FactWaveError::SummaryDrift { id: entry.id });
        }
    }
    Ok(report)
}

/// Builds a [`FactWaveInput`] directly from a compiled [`StagedUnit`]'s
/// post-deduplication [`crate::ResidualZir`] and [`crate::SpecDedupTable`].
#[must_use]
pub fn extract_staged_fact_wave_input(unit: &StagedUnit) -> FactWaveInput {
    let mut func_to_canon: FastHashMap<FuncId, CanonicalSpecId> = FastHashMap::default();
    let mut seeds = Vec::new();
    let mut base_defs: Vec<DefId> = unit.spec_dedup.table.base_entries.keys().copied().collect();
    base_defs.sort_unstable_by_key(|d| d.0);
    for def in base_defs {
        if let Some(entry) = unit.spec_dedup.table.entry(CanonicalSpecId::Base(def)) {
            if let Some(fid) = entry.zir_func {
                func_to_canon.insert(fid, entry.id);
            }
            seeds.push(seed_from_dedup_entry(entry, false));
        }
    }
    for entry in unit.spec_dedup.table.shared_entries() {
        if let Some(fid) = entry.zir_func {
            func_to_canon.insert(fid, entry.id);
        }
        seeds.push(seed_from_dedup_entry(entry, true));
    }

    let mut live_edges = Vec::new();
    let mut edge_seen = FastHashSet::default();
    if let Some(residual) = &unit.residual {
        collect_live_residual_calls(
            &residual.residual_module,
            &func_to_canon,
            &mut edge_seen,
            &mut live_edges,
        );
    }

    let upstream_pruned_edges = unit.spec.specs.iter().map(|s| s.dead_branches.len()).sum();
    FactWaveInput {
        seeds,
        live_edges,
        upstream_pruned_edges,
        guards: Vec::new(),
    }
}

fn seed_from_dedup_entry(
    entry: &crate::spec_dedup::SpecDedupEntry,
    has_pe_barrier: bool,
) -> SpecFactSeed {
    let mut local_facts = entry.facts.clone();
    local_facts.effects |= entry.effects;
    SpecFactSeed {
        id: entry.id,
        source_def: entry.source_def,
        canonical_hash: entry.hash,
        local_fact_digest: entry.fact_digest,
        local_facts,
        merged_keys: entry.merged_keys.clone(),
        is_cryptosafe: entry.is_cryptosafe,
        clears_taints: entry.is_sanitizer,
        has_pe_barrier,
        span: Span::synthetic(),
    }
}

fn collect_live_residual_calls(
    module: &ZirModule,
    func_to_canon: &FastHashMap<FuncId, CanonicalSpecId>,
    edge_seen: &mut FastHashSet<(CanonicalSpecId, CanonicalSpecId)>,
    out: &mut Vec<(CanonicalSpecId, CanonicalSpecId)>,
) {
    let mut rstack = Vec::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        let Some(&caller) = func_to_canon.get(&fid) else {
            continue;
        };
        rstack.clear();
        rstack.push(func.body);
        while let Some(rid) = rstack.pop() {
            let Some(reg) = module.regions.get(rid) else {
                continue;
            };
            for &nid in &reg.nodes {
                let Some(node) = module.nodes.get(nid) else {
                    continue;
                };
                match node.kind {
                    NodeKind::Apply {
                        target: ApplyTarget::Direct(callee_fid),
                    } => {
                        if let Some(&callee) = func_to_canon.get(&callee_fid)
                            && edge_seen.insert((caller, callee))
                        {
                            out.push((caller, callee));
                        }
                    }
                    NodeKind::Gamma { branches }
                    | NodeKind::ParFork { branches, .. }
                    | NodeKind::DagSchedule {
                        chunks: branches, ..
                    } => {
                        rstack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                    }
                    NodeKind::ParBool { branches, .. } => {
                        rstack.extend_from_slice(module.par_bool_branches(branches).unwrap_or(&[]));
                    }
                    NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => rstack.push(body),
                    NodeKind::ElseHandle {
                        body,
                        arms,
                        default_arm,
                    } => {
                        rstack.push(body);
                        for arm in module.else_arms(arms).unwrap_or(&[]) {
                            rstack.push(arm.handler);
                        }
                        if let Some(d) = default_arm {
                            rstack.push(d);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
}

pub(crate) fn write_canonical_id(h: &mut Hasher, id: CanonicalSpecId) {
    match id {
        CanonicalSpecId::Base(def) => {
            h.write_u8(0);
            h.write_u32(def.0);
        }
        CanonicalSpecId::Shared(idx) => {
            h.write_u8(1);
            h.write_u32(idx);
        }
    }
}

pub(crate) fn compute_wave_digest(settled: &[SettledSpecFacts]) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(TAG_WAVE_DIGEST);
    h.write_bytes(DOM_FACT_WAVE_V1);
    h.write_u64(settled.len() as u64);
    for s in settled {
        write_canonical_id(&mut h, s.id);
        h.write_digest(s.settled_digest);
    }
    h.finish()
}

#[cfg(test)]
mod tests {
    use zed_check::effects::{ExternalEffects, FactSummary};
    use zed_intern::Interner;

    use super::FactGuardPred;

    #[test]
    fn fact_guard_pred_matches_all_variants() {
        let mut interner = Interner::new();
        let cap = interner.intern("net.read");
        let facet = interner.intern("pure");
        let taint = interner.intern("untrusted");
        let mut facts = FactSummary::empty();
        facts.effects = ExternalEffects::READ_WRITE;
        facts.capability_grants.push(cap);
        facts.facets.push(facet);
        facts.taints.push(taint);
        assert!(FactGuardPred::WritesExternal.matches(&facts));
        assert!(FactGuardPred::ReadsExternal.matches(&facts));
        assert!(!FactGuardPred::IsPure.matches(&facts));
        assert!(FactGuardPred::HasCapabilityGrant(cap).matches(&facts));
        assert!(FactGuardPred::HasFacet(facet).matches(&facts));
        assert!(FactGuardPred::HasTaint(taint).matches(&facts));
    }
}
