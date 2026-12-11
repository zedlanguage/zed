//! Multi-layer `Check <-> mix <-> Spec <-> FactWave` quiescent driver and
//! deterministic parallel workspace unit orchestration
//! (`R7-01/interleave-sched`, `design/05-02 §2.1–§2.10, §3.7, §4.5`).

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_diag::DiagDoc;
use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_span::{FileId, Span};
use zed_syntax::ast::DeclId;
use zed_zir::alpha_hash_module;

use crate::bta::{BtaSeeds, analyze_bta};
use crate::dag::{CompileDag, CompileNodeId, CompileNodeKind, CycleWitness, EdgeKind};
use crate::fact_wave::{
    FactWaveCache, FactWaveError, FactWaveGuard, FactWaveReport, extract_staged_fact_wave_input,
    run_fact_waves,
};
use crate::interleave::cone_batch::ParallelConeRunner;
use crate::interleave::residual_query::{
    CallableResidualView, ResidualQueryError, inspect_unit_residual_reads,
};
use crate::interleave::waiter::InterleaveDagScheduler;
use crate::interleave::{InterleaveOutcome, InterleaveScheduleMetrics, NoopSettleHooks};
use crate::intrinsics_stage::parse_resolve;
use crate::memo::MixResidualCache;
use crate::mix::{DEFAULT_MIX_D_SPEC, MixConfig, MixError, MixOutput, mix_staged_unit};
use crate::spec::DEFAULT_K_SPEC;
use crate::{StageError, StageLimits, StagedUnit};

/// Explicit domain-separation prefix for canonical interleaved unit digests.
pub const DOM_INTERLEAVE_UNIT_V1: &[u8] = b"zed.stage.interleave_unit.v1";

/// Explicit domain-separation prefix for canonical workspace digests.
pub const DOM_INTERLEAVE_WS_V1: &[u8] = b"zed.stage.interleave_ws.v1";

/// Default deterministic upper bound on quiescent multi-layer waves per unit.
pub const DEFAULT_MAX_INTERLEAVE_WAVES: usize = 64;

/// Deterministic configuration for multi-layer `Check <-> mix <-> Spec <-> FactWave`
/// orchestration (`design/05-02 §2.10, §3.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct InterleaveConfig {
    /// Explicit partial-evaluation work (`W`) and memory (`M`) bounds.
    pub limits: StageLimits,
    /// Direct memoized partial evaluation (`mix`) configuration.
    pub mix_config: MixConfig,
    /// Per-function specialization clone cap `K_spec`.
    pub k_spec: usize,
    /// Recursive varying-argument specialization depth `D_spec`.
    pub d_spec: usize,
    /// Enforce compile-time `#hint` ceiling on surface `f::residual` reads (`§3.7`).
    pub enforce_residual_hint_ceiling: bool,
    /// Explicit upper bound on quiescent multi-layer refinement waves.
    pub max_waves: usize,
}

impl Default for InterleaveConfig {
    fn default() -> Self {
        let limits = StageLimits::default();
        Self {
            limits,
            mix_config: MixConfig::default().with_limits(limits),
            k_spec: DEFAULT_K_SPEC,
            d_spec: DEFAULT_MIX_D_SPEC,
            enforce_residual_hint_ceiling: true,
            max_waves: DEFAULT_MAX_INTERLEAVE_WAVES,
        }
    }
}

impl InterleaveConfig {
    /// Synchronizes `limits` across both scheduling and nested `mix` / `bta` configs.
    #[must_use]
    pub const fn with_limits(mut self, limits: StageLimits) -> Self {
        self.limits = limits;
        self.mix_config = self.mix_config.with_limits(limits);
        self
    }

    /// Sets explicit specialization caps `K_spec` and `D_spec`.
    #[must_use]
    pub const fn with_spec_caps(mut self, k_spec: usize, d_spec: usize) -> Self {
        self.k_spec = k_spec;
        self.d_spec = d_spec;
        self.mix_config.max_spec_clones = k_spec;
        self.mix_config.max_spec_depth = d_spec;
        self
    }
}

/// Source unit descriptor entering [`interleave_unit_source`] or
/// [`interleave_workspace_units`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnitSource {
    /// Stable canonical compilation-unit identifier for topological merge ordering.
    pub unit_id: u32,
    /// Source-map file handle.
    pub file_id: FileId,
    /// Logical unit name for diagnostics and introspection metadata.
    pub name: String,
    /// Zed source text for this unit.
    pub source: String,
}

/// Fail-closed errors returned by the multi-layer interleaved orchestrator.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum InterleaveError {
    /// Underlying staging or resource-limit failure (`W` or `M`).
    #[error(transparent)]
    Stage(#[from] StageError),
    /// Direct `mix` partial-evaluation failure.
    #[error(transparent)]
    Mix(#[from] MixError),
    /// Quiescent dirty-node fact-wave failure (including self-referential fact guard).
    #[error(transparent)]
    FactWave(#[from] FactWaveError),
    /// `f::residual` introspection or `#hint`-ceiling failure.
    #[error(transparent)]
    ResidualQuery(#[from] ResidualQueryError),
    /// Deadlock-free Wait-SCC cycle detected through one or more `Once` nodes.
    #[error("interleaved DAG refused {} Wait-SCC Once cycle(s)", witnesses.len())]
    WaitSccCycle {
        /// Exact deterministic Tarjan + BFS shortest-cycle witnesses.
        witnesses: Vec<CycleWitness>,
    },
    /// Zero-duplication barrier invariant (`max_check_executions <= 1`) violated.
    #[error("zero-duplication barrier violated: max_check_executions = {max_executions}")]
    DuplicateCheckExecution {
        /// Observed check count (`> 1`).
        max_executions: u32,
    },
    /// Invalid or duplicate unit ID supplied to workspace orchestration.
    #[error("invalid workspace unit specification: {detail}")]
    InvalidWorkspace {
        /// Reason for rejection.
        detail: String,
    },
    /// Quiescent fact-wave refinement exceeded configured [`InterleaveConfig::max_waves`].
    #[error("interleaved wave count exceeded explicit cap ({max_waves})")]
    WaveBudgetExceeded {
        /// Configured wave cap.
        max_waves: usize,
    },
}

/// Complete quiescent output for one unit compiled through
/// `Check <-> mix <-> Spec <-> FactWave` + `f::residual` auditing.
#[derive(Debug)]
pub struct InterleavedUnitOutput {
    /// Canonical unit identifier.
    pub unit_id: u32,
    /// Logical unit name.
    pub name: String,
    /// Settled interleaved staged unit (`PreSpecZir`, `ResidualZir`, `SpecDedupTable`, metrics).
    pub staged: StagedUnit,
    /// Direct memoized `mix` output (when unit parsed & checked without errors).
    pub mix: Option<MixOutput>,
    /// Quiescent dirty-node fact-wave report (`barrier_quiescence_verified == true`).
    pub fact_wave: FactWaveReport,
    /// Persistent incremental cache enabling `O(1)` early cutoff and `DirtyConeEngine` export.
    pub fact_cache: FactWaveCache,
    /// Settled compile-time `f::residual` introspection views in canonical order.
    pub residual_views: Vec<CallableResidualView>,
    /// Sorted diagnostics emitted by `f::residual` `#hint`-ceiling / decl-restriction checks.
    pub residual_diags: Vec<DiagDoc>,
    /// Canonical α-invariant digest of `PreSpecZir`.
    pub pre_spec_digest: Digest,
    /// Canonical α-invariant digest of post-`mix` `ResidualZir`.
    pub residual_digest: Digest,
    /// Combined canonical commitment over all artifacts (thread-count invariant).
    pub canonical_digest: Digest,
}

/// Multi-unit parallel orchestration report produced by [`interleave_workspace_units`].
#[derive(Debug)]
pub struct InterleavedWorkspaceOutput {
    /// Settled unit outputs sorted in strict ascending `unit_id` order.
    pub units: Vec<InterleavedUnitOutput>,
    /// Unit-level [`InterleaveDagScheduler`] metrics (`batches_run`, `max_parallel_batch_width`).
    pub schedule: InterleaveScheduleMetrics,
    /// Combined BLAKE3 digest across all units in canonical `unit_id` order
    /// (bit-for-bit identical across `1` vs `N` worker threads).
    pub workspace_digest: Digest,
}

fn compile_interleave_base(
    unit: &UnitSource,
    limits: StageLimits,
    interner: &mut Interner,
) -> Result<StagedUnit, InterleaveError> {
    let (parsed, resolved) = parse_resolve(
        unit.file_id,
        &unit.source,
        interner,
        zed_syntax::SyntaxMode::DotAssign,
    );
    Ok(crate::pipeline::compile_parsed_unit_with_intrinsics(
        parsed,
        resolved,
        Some(&unit.source),
        (Default::default(), limits, false),
        interner,
        None,
        None,
    )?)
}

/// Runs the full multi-layer `Check <-> mix <-> Spec <-> FactWave` quiescent
/// pipeline for a single [`UnitSource`] with zero-duplication barrier
/// verification, `MixResidualCache` absorption, and `f::residual` auditing.
pub fn interleave_unit_source(
    unit: &UnitSource,
    config: InterleaveConfig,
    guards: &[FactWaveGuard],
    compile_time_defs: &FastHashSet<DefId>,
    mix_cache: &mut MixResidualCache,
    interner: &mut Interner,
) -> Result<InterleavedUnitOutput, InterleaveError> {
    let mut staged = compile_interleave_base(unit, config.limits, interner)?;
    if staged.metrics.max_check_executions > 1 {
        return Err(InterleaveError::DuplicateCheckExecution {
            max_executions: staged.metrics.max_check_executions,
        });
    }
    if !staged.metrics.refused_cycles.is_empty() {
        return Err(InterleaveError::WaitSccCycle {
            witnesses: staged.metrics.refused_cycles.clone(),
        });
    }

    let mix = run_mix_layer(&mut staged, config, mix_cache, interner)?;
    let mut fw_input = extract_staged_fact_wave_input(&staged);
    fw_input.guards.extend(guards.iter().cloned());
    let fact_wave = run_fact_waves(&fw_input, interner, config.limits)?;
    if fact_wave.waves_run > config.max_waves {
        return Err(InterleaveError::WaveBudgetExceeded {
            max_waves: config.max_waves,
        });
    }
    let fact_cache = FactWaveCache::from_wave(&fw_input, &fact_wave);

    let (residual_views, residual_diags) =
        audit_unit_residuals(&staged, config, mix_cache, compile_time_defs, interner);

    let pre_spec_digest = staged
        .elaborated
        .as_ref()
        .and_then(|e| alpha_hash_module(&e.module, interner).ok())
        .unwrap_or(Digest::ZERO);
    let residual_digest = staged
        .residual
        .as_ref()
        .and_then(|r| alpha_hash_module(&r.residual_module, interner).ok())
        .unwrap_or(Digest::ZERO);
    let canonical_digest = compute_unit_canonical_digest(
        unit.unit_id,
        pre_spec_digest,
        residual_digest,
        fact_wave.wave_digest,
        &residual_views,
        &residual_diags,
    );

    Ok(InterleavedUnitOutput {
        unit_id: unit.unit_id,
        name: unit.name.clone(),
        staged,
        mix,
        fact_wave,
        fact_cache,
        residual_views,
        residual_diags,
        pre_spec_digest,
        residual_digest,
        canonical_digest,
    })
}

fn audit_unit_residuals(
    staged: &StagedUnit,
    config: InterleaveConfig,
    mix_cache: &MixResidualCache,
    compile_time_defs: &FastHashSet<DefId>,
    interner: &Interner,
) -> (Vec<CallableResidualView>, Vec<DiagDoc>) {
    if !config.enforce_residual_hint_ceiling {
        return (Vec::new(), Vec::new());
    }
    let Some(res) = staged.residual.as_ref() else {
        return (Vec::new(), Vec::new());
    };
    let mut bta_cfg = config.mix_config.bta;
    bta_cfg.limits = config.limits;
    let res_bta = analyze_bta(
        &res.residual_module,
        &BtaSeeds::default(),
        interner,
        bta_cfg,
    )
    .ok();
    inspect_unit_residual_reads(
        staged,
        res,
        Some(mix_cache),
        res_bta.as_ref(),
        compile_time_defs,
        interner,
    )
}

fn run_mix_layer(
    staged: &mut StagedUnit,
    config: InterleaveConfig,
    mix_cache: &mut MixResidualCache,
    interner: &mut Interner,
) -> Result<Option<MixOutput>, InterleaveError> {
    if !staged.parsed.errors.is_empty()
        || !staged.resolved.errors.is_empty()
        || staged.typed.has_errors()
    {
        return Ok(None);
    }
    let mut mix_cfg = config.mix_config.with_limits(config.limits);
    mix_cfg.max_spec_clones = config.k_spec;
    mix_cfg.max_spec_depth = config.d_spec;
    let Some(mix_out) = mix_staged_unit(staged, interner, mix_cfg, mix_cache)? else {
        return Ok(None);
    };
    let _ = mix_cache.absorb_spec_dedup(
        &staged.spec_dedup.table,
        mix_out.bta.digest(),
        config.limits,
    )?;
    if staged.spec_dedup.shared_after == 0 {
        staged.residual = Some(mix_out.residual.clone());
    }
    Ok(Some(mix_out))
}

/// Orchestrates multiple compilation units across disjoint ready `Once` cones
/// using `runner` (`SerialConeRunner` or Layer-4 `HeartbeatConeRunner`),
/// executing each disjoint frontier wave concurrently and merging settled
/// outputs strictly in ascending `unit_id` topological order.
///
/// `unit_deps` carries directed prerequisite edges `(upstream_unit_id, downstream_unit_id)`.
/// Any cycle among `Once` unit nodes is refused deterministically with
/// [`InterleaveError::WaitSccCycle`] without thread deadlock.
pub fn interleave_workspace_units(
    units: &[UnitSource],
    unit_deps: &[(u32, u32)],
    config: InterleaveConfig,
    runner: &impl ParallelConeRunner,
) -> Result<InterleavedWorkspaceOutput, InterleaveError> {
    let mut sorted_units: Vec<UnitSource> = units.to_vec();
    sorted_units.sort_by_key(|u| u.unit_id);
    let (mut dag, unit_ids) = build_workspace_unit_dag(&sorted_units, unit_deps)?;

    let mut sched = InterleaveDagScheduler::new(&dag, Some(&unit_ids), config.limits);
    let mut hooks = NoopSettleHooks;
    let mut outputs: Vec<InterleavedUnitOutput> = Vec::with_capacity(sorted_units.len());

    loop {
        if let Some(batch) = sched.next_once_batch(&dag)? {
            let compiled = runner.run_batch(&batch.items, &|item| {
                let u = &sorted_units[item.node_id().0 as usize];
                let mut interner = Interner::new();
                let mut cache = MixResidualCache::with_limits(config.limits);
                let empty_ct = FastHashSet::default();
                interleave_unit_source(u, config, &[], &empty_ct, &mut cache, &mut interner)
            });
            let mut outcomes = Vec::with_capacity(compiled.len());
            for res in compiled {
                outputs.push(res?);
                outcomes.push(InterleaveOutcome::SettledDynamic);
            }
            sched.commit_once_batch(&mut dag, &batch, outcomes, &mut hooks)?;
            continue;
        }
        if !sched.step_non_once(&dag, &mut hooks)? {
            break;
        }
    }

    let schedule = sched.finish_metrics();
    if !schedule.base.refused_cycles.is_empty() {
        return Err(InterleaveError::WaitSccCycle {
            witnesses: schedule.base.refused_cycles,
        });
    }
    outputs.sort_by_key(|o| o.unit_id);
    let workspace_digest = compute_workspace_digest(&outputs, schedule.canonical_digest);
    Ok(InterleavedWorkspaceOutput {
        units: outputs,
        schedule,
        workspace_digest,
    })
}

/// Builds the unit-level dependency [`CompileDag`] and parallel unit-ID index
/// for workspace-wide interleaved orchestration.
pub fn build_workspace_unit_dag(
    sorted_units: &[UnitSource],
    unit_deps: &[(u32, u32)],
) -> Result<(CompileDag, Vec<u32>), InterleaveError> {
    let mut id_to_node: FastHashMap<u32, CompileNodeId> = FastHashMap::default();
    let mut dag = CompileDag::new();
    let mut unit_ids = Vec::with_capacity(sorted_units.len());
    for (idx, u) in sorted_units.iter().enumerate() {
        let nid = dag.add_node(
            CompileNodeKind::CheckDecl {
                decl: DeclId(u32::try_from(idx).unwrap_or(u32::MAX)),
                def: None,
            },
            format!("unit::{}", u.name),
            Span::synthetic(),
        );
        if id_to_node.insert(u.unit_id, nid).is_some() {
            return Err(InterleaveError::InvalidWorkspace {
                detail: format!("duplicate unit_id {}", u.unit_id),
            });
        }
        unit_ids.push(u.unit_id);
    }
    for &(src_uid, dst_uid) in unit_deps {
        let Some(&src_n) = id_to_node.get(&src_uid) else {
            return Err(InterleaveError::InvalidWorkspace {
                detail: format!("unknown dependency source unit_id {src_uid}"),
            });
        };
        let Some(&dst_n) = id_to_node.get(&dst_uid) else {
            return Err(InterleaveError::InvalidWorkspace {
                detail: format!("unknown dependency target unit_id {dst_uid}"),
            });
        };
        dag.add_edge(src_n, dst_n, EdgeKind::HardDep);
    }
    Ok((dag, unit_ids))
}

/// Computes the canonical BLAKE3 commitment over a settled interleaved unit's
/// `PreSpecZir`, `ResidualZir`, `FactWaveReport`, `f::residual` views, and
/// sorted residual diagnostics.
#[must_use]
pub fn compute_unit_canonical_digest(
    unit_id: u32,
    pre_spec: Digest,
    residual: Digest,
    fact_wave: Digest,
    views: &[CallableResidualView],
    diags: &[DiagDoc],
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_bytes(DOM_INTERLEAVE_UNIT_V1);
    h.write_u32(unit_id);
    h.write_digest(pre_spec);
    h.write_digest(residual);
    h.write_digest(fact_wave);
    h.write_u64(views.len() as u64);
    for v in views {
        h.write_u32(v.func_id.0);
        h.write_u32(v.body.0);
        h.write_digest(v.residual_digest);
        h.write_u64(v.folded_nodes as u64);
        h.write_u64(v.residual_nodes as u64);
        h.write_u64(v.pruned_nodes as u64);
    }
    h.write_u64(diags.len() as u64);
    for d in diags {
        h.write_bytes(d.code.0.as_bytes());
        h.write_bytes(d.headline.as_bytes());
        if let Some(lbl) = d.labels.first() {
            h.write_u32(lbl.span.start.0);
            h.write_u32(lbl.span.end.0);
        }
    }
    h.finish()
}

fn compute_workspace_digest(units: &[InterleavedUnitOutput], sched_digest: Digest) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_bytes(DOM_INTERLEAVE_WS_V1);
    h.write_digest(sched_digest);
    h.write_u64(units.len() as u64);
    for u in units {
        h.write_u32(u.unit_id);
        h.write_digest(u.canonical_digest);
    }
    h.finish()
}
