//! Layer-4 parallel interleaved compilation runtime over `R3-04` `zed-rt`
//! heartbeat work-stealing workers (`R7-01/interleave-sched`,
//! `design/05-02 §2.9, §4.5`).
//!
//! Connects [`zed_rt::HeartbeatScheduler`] to Layer-3
//! [`zed_stage::interleave::ParallelConeRunner`] via [`HeartbeatConeRunner`],
//! executes disjoint ready `Once` cones concurrently across `1..=256` workers,
//! merges compiled artifacts (`PreSpecZir`, `ResidualZir`, `FactWaveReport`,
//! `DiagBag`, and BLAKE3 digests) in strict canonical topological order so
//! `1`-thread == `N`-thread outputs are bit-for-bit identical, and bridges
//! [`zed_stage::fact_wave::FactWaveCache`] incremental early cutoff directly
//! into [`crate::dirty_cone::DirtyConeEngine`].

#![forbid(unsafe_code)]

mod dirty_bridge;

use zed_codegen::AtomTable;
use zed_diag::{DiagBag, DiagDoc};
use zed_hash::{Digest, Domain, FastHashSet, Hasher};
use zed_intern::Interner;
use zed_kernel::BuiltinAtoms;
use zed_rt::{HeartbeatConfig, HeartbeatError, HeartbeatMode, HeartbeatScheduler, HeartbeatStats};
use zed_span::SourceMap;
use zed_stage::fact_wave::{FactWaveCache, FactWaveReport};
use zed_stage::interleave::{
    CallableResidualView, InterleaveConfig, InterleaveDagScheduler, InterleaveOutcome,
    InterleaveScheduleMetrics, NoopSettleHooks, ParallelConeRunner, UnitSource,
    build_workspace_unit_dag, interleave_unit_source,
};
use zed_stage::{MixOutput, MixResidualCache};

use crate::ddg_emit::attach_compiled_ddg_certs;
use crate::diag_bridge::collect_unit_diagnostics;
use crate::pipeline::{CompileConfig, CompiledUnit};
use crate::prelude::prepare_source_with_prelude;
use crate::{DriverError, io_err, rt_err};

pub use self::dirty_bridge::InterleavedDirtyBridge;

/// Domain-separation prefix for canonical Layer-4 parallel workspace digests.
pub const DOM_DRIVER_PARALLEL_WS_V1: &[u8] = b"zed.driver.interleave_ws.v1";

/// Layer-4 [`ParallelConeRunner`] executing disjoint ready `Once` cones over an
/// explicitly owned `R3-04` [`HeartbeatScheduler`] (`design/05-02 §2.9`).
///
/// Zero process globals and zero `unsafe`: dropping this runner wakes and joins
/// every background heartbeat worker cleanly.
pub struct HeartbeatConeRunner {
    scheduler: HeartbeatScheduler,
}

impl HeartbeatConeRunner {
    /// Creates a deterministic heartbeat cone runner with `worker_count` total
    /// workers (`1` = inline single-threaded; `P >= 2` = `P - 1` background
    /// heartbeat workers using [`HeartbeatMode::DeterministicTicks`]).
    pub fn new(worker_count: usize) -> Result<Self, HeartbeatError> {
        let cfg = HeartbeatConfig {
            worker_count,
            mode: HeartbeatMode::DeterministicTicks { ticks_per_pulse: 1 },
            ..HeartbeatConfig::default()
        };
        Self::with_config(cfg)
    }

    /// Creates a heartbeat cone runner from an explicit validated [`HeartbeatConfig`].
    pub fn with_config(config: HeartbeatConfig) -> Result<Self, HeartbeatError> {
        let scheduler = HeartbeatScheduler::new(config)?;
        Ok(Self { scheduler })
    }

    /// Returns total configured worker concurrency (`>= 1`).
    #[inline]
    #[must_use]
    pub fn worker_count(&self) -> usize {
        self.scheduler.worker_count()
    }

    /// Returns a snapshot of `R3-04` heartbeat promotion and steal statistics.
    #[must_use]
    pub fn stats(&self) -> HeartbeatStats {
        self.scheduler.stats()
    }
}

impl ParallelConeRunner for HeartbeatConeRunner {
    fn run_batch<I, O, F>(&self, inputs: &[I], f: &F) -> Vec<O>
    where
        I: Sync,
        O: Send,
        F: Fn(&I) -> O + Sync,
    {
        if inputs.len() <= 1 || self.scheduler.worker_count() <= 1 {
            return inputs.iter().map(f).collect();
        }
        let mut slots: Vec<(usize, Option<O>)> = (0..inputs.len()).map(|i| (i, None)).collect();
        self.scheduler.scope(|ctx| {
            ctx.par_for_each_mut(&mut slots, &|(idx, out)| {
                *out = Some(f(&inputs[*idx]));
            });
        });
        slots.into_iter().filter_map(|(_, o)| o).collect()
    }

    fn worker_count(&self) -> usize {
        self.scheduler.worker_count()
    }
}

/// Complete Layer-4 compiled unit produced inside [`compile_units_interleaved_parallel`].
#[derive(Debug)]
pub struct ParallelCompiledUnit {
    /// Stable canonical unit identifier.
    pub unit_id: u32,
    /// Logical unit name.
    pub name: String,
    /// Full driver [`CompiledUnit`] ready for JIT, AOT ELF, and 4-way differential parity.
    pub compiled: CompiledUnit,
    /// Direct memoized `mix` output (when compilation succeeded without errors).
    pub mix: Option<MixOutput>,
    /// Quiescent dirty-node fact-wave report (`barrier_quiescence_verified == true`).
    pub fact_wave: FactWaveReport,
    /// Persistent incremental cache for `O(1)` early cutoff & [`InterleavedDirtyBridge`].
    pub fact_cache: FactWaveCache,
    /// Settled compile-time `f::residual` introspection views in canonical order.
    pub residual_views: Vec<CallableResidualView>,
    /// Sorted diagnostics emitted by `f::residual` `#hint`-ceiling validation.
    pub residual_diags: Vec<DiagDoc>,
    /// Canonical α-invariant digest of `PreSpecZir`.
    pub pre_spec_digest: Digest,
    /// Canonical α-invariant digest of post-`mix` `ResidualZir`.
    pub residual_digest: Digest,
    /// Canonical unit commitment (bit-for-bit identical across `1` vs `N` workers).
    pub canonical_digest: Digest,
}

/// Complete Layer-4 parallel workspace compilation report.
#[derive(Debug)]
pub struct ParallelWorkspaceReport {
    /// Compiled units sorted in strict ascending `unit_id` order.
    pub units: Vec<ParallelCompiledUnit>,
    /// Unit-level [`InterleaveDagScheduler`] metrics (`max_check_executions <= 1`).
    pub schedule: InterleaveScheduleMetrics,
    /// Canonically sorted & deduplicated [`DiagBag`] across all units.
    pub diagnostics: DiagBag,
    /// Canonical BLAKE3 commitment over schedule, units, digests, and sorted `DiagBag`.
    pub workspace_digest: Digest,
    /// Worker concurrency reported by the runner.
    pub worker_count: usize,
}

/// Compiles a dependency DAG of independent and dependent Zed units over
/// disjoint ready `Once` cones using `runner` (such as [`HeartbeatConeRunner`]),
/// merging `PreSpecZir`, `ResidualZir`, BLAKE3 digests, and sorted `DiagBag` in
/// strict canonical `(unit_id, def_id, node_id)` topological order.
///
/// Guarantees bit-for-bit identical [`ParallelWorkspaceReport::workspace_digest`]
/// and per-unit artifacts across `1` and `N` worker threads (`design/05-02 §2.9`).
pub fn compile_units_interleaved_parallel(
    units: &[UnitSource],
    unit_deps: &[(u32, u32)],
    interleave_cfg: InterleaveConfig,
    compile_cfg: CompileConfig,
    runner: &impl ParallelConeRunner,
) -> Result<ParallelWorkspaceReport, DriverError> {
    let mut sorted_units: Vec<UnitSource> = units.to_vec();
    sorted_units.sort_by_key(|u| u.unit_id);
    let (mut dag, unit_ids) = build_workspace_unit_dag(&sorted_units, unit_deps).map_err(rt_err)?;

    let mut sched = InterleaveDagScheduler::new(&dag, Some(&unit_ids), interleave_cfg.limits);
    let mut hooks = NoopSettleHooks;
    let mut compiled_units: Vec<ParallelCompiledUnit> = Vec::with_capacity(sorted_units.len());

    loop {
        if let Some(batch) = sched.next_once_batch(&dag)? {
            let batch_res = runner.run_batch(&batch.items, &|item| {
                let u = &sorted_units[item.node_id().0 as usize];
                compile_single_interleaved_unit(u, interleave_cfg, compile_cfg)
            });
            let mut outcomes = Vec::with_capacity(batch_res.len());
            for res in batch_res {
                compiled_units.push(res?);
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
        return Err(DriverError::Runtime(format!(
            "interleaved workspace refused {} Wait-SCC Once cycle(s)",
            schedule.base.refused_cycles.len()
        )));
    }
    compiled_units.sort_by_key(|u| u.unit_id);

    let mut diagnostics = DiagBag::new();
    for unit in &compiled_units {
        diagnostics.extend_docs(unit.compiled.diagnostics.as_slice().iter().cloned());
        diagnostics.extend_docs(unit.residual_diags.iter().cloned());
    }
    diagnostics.sort_and_dedup();

    let workspace_digest =
        compute_driver_workspace_digest(&compiled_units, &diagnostics, schedule.canonical_digest);
    Ok(ParallelWorkspaceReport {
        units: compiled_units,
        schedule,
        diagnostics,
        workspace_digest,
        worker_count: runner.worker_count(),
    })
}

fn compile_single_interleaved_unit(
    unit: &UnitSource,
    interleave_cfg: InterleaveConfig,
    compile_cfg: CompileConfig,
) -> Result<ParallelCompiledUnit, DriverError> {
    let prepared = prepare_source_with_prelude(&unit.source, compile_cfg.use_prelude);
    let effective = prepared.source.as_ref();

    let mut sources = SourceMap::new();
    let file_id = sources
        .add_file_raw(&unit.name, effective)
        .map_err(io_err)?;

    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let _kernel_atoms = BuiltinAtoms::from_interner(&mut interner);

    let effective_unit = UnitSource {
        unit_id: unit.unit_id,
        file_id,
        name: unit.name.clone(),
        source: effective.to_owned(),
    };
    let mut mix_cache = MixResidualCache::with_limits(interleave_cfg.limits);
    let empty_ct = FastHashSet::default();
    let mut out = interleave_unit_source(
        &effective_unit,
        interleave_cfg,
        &[],
        &empty_ct,
        &mut mix_cache,
        &mut interner,
    )
    .map_err(rt_err)?;

    let mut diagnostics = collect_unit_diagnostics(&out.staged, &interner);
    diagnostics.extend_docs(out.residual_diags.iter().cloned());
    diagnostics.sort_and_dedup();
    let middle_end = if diagnostics.has_errors() {
        None
    } else {
        let level = compile_cfg.middle_end;
        Some(crate::middle_end::run_middle_end(
            &mut out.staged,
            &interner,
            level,
        )?)
    };
    let (pre_spec_trace_order_cert, trace_order_cert) =
        attach_compiled_ddg_certs(&mut out.staged, &diagnostics, &interner)?;

    let compiled = CompiledUnit {
        sources,
        file_id,
        interner,
        atoms,
        staged: out.staged,
        diagnostics,
        prelude_used: prepared.prelude_used,
        pre_spec_trace_order_cert,
        trace_order_cert,
        middle_end,
        proof_discharge: crate::proof_discharge::ProofDischargeReport::default(),
    };

    Ok(ParallelCompiledUnit {
        unit_id: unit.unit_id,
        name: unit.name.clone(),
        compiled,
        mix: out.mix,
        fact_wave: out.fact_wave,
        fact_cache: out.fact_cache,
        residual_views: out.residual_views,
        residual_diags: out.residual_diags,
        pre_spec_digest: out.pre_spec_digest,
        residual_digest: out.residual_digest,
        canonical_digest: out.canonical_digest,
    })
}

fn compute_driver_workspace_digest(
    units: &[ParallelCompiledUnit],
    diagnostics: &DiagBag,
    sched_digest: Digest,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_bytes(DOM_DRIVER_PARALLEL_WS_V1);
    h.write_digest(sched_digest);
    h.write_u64(units.len() as u64);
    for u in units {
        h.write_u32(u.unit_id);
        h.write_digest(u.pre_spec_digest);
        h.write_digest(u.residual_digest);
        h.write_digest(u.fact_wave.wave_digest);
        h.write_digest(u.canonical_digest);
    }
    let docs = diagnostics.as_slice();
    h.write_u64(docs.len() as u64);
    for d in docs {
        h.write_bytes(d.code.0.as_bytes());
        h.write_bytes(d.headline.as_bytes());
        if let Some(lbl) = d.labels.first() {
            h.write_u32(lbl.span.start.0);
            h.write_u32(lbl.span.end.0);
        }
    }
    h.finish()
}
