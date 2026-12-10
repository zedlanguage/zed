//! End-to-end interleaved DAG compilation pipeline (`R1-09` `pipeline`).
//!
//! Orchestrates `SourceMap -> syntax -> resolve -> interleaved stage -> codegen (JIT/AOT)`,
//! canonical formatting, `DiagDoc` rendering, and deterministic `ZEDRLOG2` replay.

use std::fs;
use std::path::PathBuf;

use zed_check::{ElaboratedUnit, IntrinsicCheckConfig};
use zed_codegen::{
    AotObject, AotOutputMode, AtomTable, DwarfSummary, JitConfig, LinkConfig, LinkedBinary,
    LinkerKind, OptLevel, OptStats, RuntimeArchiveConfig, link_executable,
};
use zed_diag::DiagBag;
use zed_intern::Interner;
use zed_kernel::BuiltinAtoms;
use zed_rt::{
    DEFAULT_STACK_LIMIT, ExitReclaimPolicy, MainLimits, PortCaps, ReplayLog, RtContext, RtPortHost,
    StdPortHost,
};
use zed_span::{FileId, SourceMap};
use zed_stage::{
    ResidualZir, ScheduleMetrics, StagedUnit, compile_unit_interleaved_with_mode_and_hook,
};
use zed_syntax::SyntaxMode;
use zed_verify::TraceOrderCert;
use zed_zir::{ModuleRcPlan, ZirModule};

use crate::diag_bridge::{DiagFormat, collect_unit_diagnostics, render_diagnostics};
use crate::oracle::fuel_bridge::{compile_jit_for_unit, emit_aot_for_unit};
use crate::prelude::{PreparedPreludeSource, prepare_source_with_mode};
use crate::replay_host::{DroppingRecorder, DroppingReplayer, finish_replay};
use crate::value_codec::{format_word_canonical, format_word_surface, word_to_kernel};
use crate::{DriverError, check_zero_leaks, io_err, rt_err};

pub use crate::middle_end::CompileConfig;

/// Complete immutable output of compiling one Zed unit through the interleaved
/// `Check <-> PE` pipeline.
#[derive(Debug)]
pub struct CompiledUnit {
    /// Source map holding the unit's file text and line index.
    pub sources: SourceMap,
    /// Primary file handle inside `sources`.
    pub file_id: FileId,
    /// Shared string interner holding every surface and built-in symbol.
    pub interner: Interner,
    /// Built-in failure and port atom IDs synchronized with `interner`.
    pub atoms: AtomTable,
    /// Interleaved staging output (`Parse`, `Resolve`, `Typed`, `PreSpecZir`, `ResidualZir`).
    pub staged: StagedUnit,
    /// Sorted, deduplicated diagnostics from all frontend and staging passes.
    pub diagnostics: DiagBag,
    /// `true` when one or more embedded standard prelude declarations were linked.
    pub prelude_used: bool,
    /// Compiler-emitted `TraceOrderCert` bound to `PreSpecZir` (when error-free).
    pub pre_spec_trace_order_cert: Option<TraceOrderCert>,
    /// Compiler-emitted `TraceOrderCert` bound to `ResidualZir` (when error-free).
    pub trace_order_cert: Option<TraceOrderCert>,
    /// Middle-end optimizer counters (`None` when compilation reported errors).
    pub middle_end: Option<crate::middle_end::MiddleEndReport>,
    /// Layer-4 Farkas & Omega/Presburger residual obligation discharge report.
    pub proof_discharge: crate::proof_discharge::ProofDischargeReport,
    /// Verified per-function e-graph optimization certificates emitted during `--opt release`.
    pub egraph_certs: Vec<crate::middle_end::EGraphCertEntry>,
}

impl CompiledUnit {
    /// Returns `true` if any error diagnostic prevented IR elaboration.
    #[must_use]
    pub fn has_errors(&self) -> bool {
        self.diagnostics.has_errors()
    }
    /// Renders all diagnostics in `format` against `self.sources`.
    #[must_use]
    pub fn render_diagnostics(&self, format: DiagFormat) -> String {
        render_diagnostics(self.diagnostics.as_slice(), &self.sources, format)
    }
    /// Returns the zero-duplication DAG scheduler telemetry (`max_check_executions <= 1`).
    #[must_use]
    pub const fn metrics(&self) -> &ScheduleMetrics {
        &self.staged.metrics
    }
    /// Returns the elaborated `PreSpecZir` unit when compilation succeeded.
    #[must_use]
    pub const fn elaborated(&self) -> Option<&ElaboratedUnit> {
        self.staged.elaborated.as_ref()
    }
    /// Returns the folded `ResidualZir` unit when compilation succeeded.
    #[must_use]
    pub const fn residual(&self) -> Option<&ResidualZir> {
        self.staged.residual.as_ref()
    }

    fn select_zir(&self, use_residual: bool) -> Result<(&ZirModule, &ModuleRcPlan), DriverError> {
        if self.has_errors() {
            return Err(DriverError::CompileFailed {
                error_count: self.diagnostics.error_count(),
                rendered: self.render_diagnostics(DiagFormat::Plain),
            });
        }
        if use_residual {
            let res = self.residual().ok_or(DriverError::MissingEntry)?;
            Ok((&res.residual_module, &res.residual_rc_plan))
        } else {
            let elab = self.elaborated().ok_or(DriverError::MissingEntry)?;
            Ok((&elab.module, &elab.rc_plan))
        }
    }
}

pub use crate::compile_source;

/// Compiles `source` under an explicit [`SyntaxMode`] (`Legacy` or `DotAssign`).
pub fn compile_source_with_mode(
    file_name: &str,
    source: &str,
    config: CompileConfig,
    mode: SyntaxMode,
) -> Result<CompiledUnit, DriverError> {
    let prepared = prepare_source_with_mode(source, config.use_prelude, mode);
    compile_prepared_source(file_name, prepared, config, mode)
}

pub(crate) fn compile_prepared_source(
    file_name: &str,
    prepared: PreparedPreludeSource<'_>,
    config: CompileConfig,
    mode: SyntaxMode,
) -> Result<CompiledUnit, DriverError> {
    let effective = prepared.source.as_ref();
    let mut sources = SourceMap::new();
    let file_id = sources.add_file_raw(file_name, effective).map_err(io_err)?;
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let _kernel_atoms = BuiltinAtoms::from_interner(&mut interner);
    let icfg = IntrinsicCheckConfig {
        allow_intrinsic_decls: false,
        trusted_prelude_start: prepared.trusted_prelude_start,
    };
    let mut proof_discharge = crate::proof_discharge::ProofDischargeReport::default();
    let mut staged = compile_unit_interleaved_with_mode_and_hook(
        file_id,
        effective,
        icfg,
        &mut interner,
        config.stage_limits,
        mode,
        &mut |p, r, t, s| {
            proof_discharge = crate::proof_discharge::discharge_residual_obligations(p, r, t, s);
        },
    )?;
    let diagnostics = collect_unit_diagnostics(&staged, &interner);
    if !diagnostics.has_errors() {
        crate::intrinsics_driver::stage_unit_default_intrinsics(&mut staged)?;
    }
    let me = crate::middle_end::run_middle_end_and_ddg(
        &mut staged,
        &diagnostics,
        &interner,
        config.middle_end,
    )?;
    Ok(CompiledUnit {
        sources,
        file_id,
        interner,
        atoms,
        staged,
        diagnostics,
        prelude_used: prepared.prelude_used,
        pre_spec_trace_order_cert: me.pre_spec_trace_order_cert,
        trace_order_cert: me.trace_order_cert,
        middle_end: me.middle_end,
        proof_discharge,
        egraph_certs: me.egraph_certs,
    })
}

pub use crate::format_tree::FormatOutput;

/// Parses and canonically formats `source` in `O(n)` via `zed-syntax` with AST-equality verification.
pub fn format_source(file_name: &str, source: &str) -> Result<FormatOutput, DriverError> {
    crate::format_tree::format_source_verified(file_name, source)
}

/// Configuration for native Cranelift JIT execution via [`run_jit`] / [`replay_jit`].
#[derive(Clone, Debug)]
pub struct RunConfig {
    /// Maximum call-frame recursion depth before returning `#stackOverflow`.
    pub stack_limit: u32,
    /// Capability grants attached to runtime port hosts.
    pub port_caps: PortCaps,
    /// Deterministic resource limits (`MainLimits`) enforced during JIT execution.
    pub main_limits: MainLimits,
    /// Cranelift backend optimization level (`Fast` or `Speed`).
    pub opt_level: OptLevel,
    /// Enables proof-driven lowering optimizations in `zed-codegen`.
    pub enable_proof_opts: bool,
    /// Executes `ResidualZir` when `true` or unmodified `PreSpecZir` when `false`.
    pub use_residual: bool,
}

impl Default for RunConfig {
    fn default() -> Self {
        Self {
            stack_limit: DEFAULT_STACK_LIMIT,
            port_caps: PortCaps::default(),
            main_limits: MainLimits::unbounded(),
            opt_level: OptLevel::Fast,
            enable_proof_opts: true,
            use_residual: true,
        }
    }
}

/// Output produced by executing a compiled module natively via Cranelift JIT.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RunOutput {
    /// Canonical wire string matching AOT executable `PrintResult` output.
    pub canonical: String,
    /// Human-readable surface formatting of the returned value.
    pub surface: String,
    /// Proof-driven optimization counters collected during JIT lowering.
    pub opt_stats: OptStats,
    /// Live heap objects after releasing the returned value (guaranteed `0`).
    pub live_objects: u64,
}

/// Compiles and executes `unit` natively via Cranelift JIT with an optional port host.
pub fn run_jit(
    unit: &CompiledUnit,
    config: &RunConfig,
    host: Option<Box<dyn RtPortHost>>,
) -> Result<RunOutput, DriverError> {
    run_jit_opt_kernel(unit, config, host, false).map(|(out, _)| out)
}

pub(crate) fn run_jit_opt_kernel(
    unit: &CompiledUnit,
    config: &RunConfig,
    host: Option<Box<dyn RtPortHost>>,
    decode_kernel: bool,
) -> Result<(RunOutput, Option<zed_kernel::Value>), DriverError> {
    let zir = unit.select_zir(config.use_residual)?;
    run_zir_jit_inner(
        Some(unit),
        zir,
        unit.atoms,
        &unit.interner,
        config,
        host,
        decode_kernel,
    )
}

/// Compiles and executes a verified [`ZirModule`] natively via Cranelift JIT.
pub fn run_zir_jit(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    atoms: AtomTable,
    interner: &Interner,
    config: &RunConfig,
    host: Option<Box<dyn RtPortHost>>,
) -> Result<RunOutput, DriverError> {
    let args = (module, rc_plan);
    run_zir_jit_inner(None, args, atoms, interner, config, host, false).map(|(out, _)| out)
}

fn run_zir_jit_inner(
    unit: Option<&CompiledUnit>,
    (module, rc_plan): (&ZirModule, &ModuleRcPlan),
    atoms: AtomTable,
    interner: &Interner,
    config: &RunConfig,
    host: Option<Box<dyn RtPortHost>>,
    decode_kernel: bool,
) -> Result<(RunOutput, Option<zed_kernel::Value>), DriverError> {
    let jit = compile_jit_for_unit(
        unit,
        module,
        rc_plan,
        JitConfig {
            opt_level: config.opt_level,
            enable_proof_opts: config.enable_proof_opts,
            atoms,
        },
        config.use_residual,
    )?;
    let depth = config
        .main_limits
        .max_stack_depth
        .unwrap_or(config.stack_limit);
    let mut rt = RtContext::with_main_limits(MainLimits {
        max_stack_depth: Some(depth),
        ..config.main_limits
    });
    rt.set_ports(host.unwrap_or_else(|| Box::new(StdPortHost::new(config.port_caps.clone()))));
    let word = jit.call_entry_owned(&mut rt)?;
    let wref = word.as_ref(&rt.heap).map_err(rt_err)?;
    let canonical = format_word_canonical(&rt, wref);
    let surface = format_word_surface(&rt, wref, interner);
    let kernel_res = decode_kernel.then(|| word_to_kernel(&rt, wref));
    rt.heap.release(word).map_err(rt_err)?;
    let live_objects = check_zero_leaks(&rt)?;
    let kernel_val = kernel_res.transpose()?;
    Ok((
        RunOutput {
            canonical,
            surface,
            opt_stats: jit.opt_stats(),
            live_objects,
        },
        kernel_val,
    ))
}

/// Executes `unit` natively via Cranelift JIT while recording all port
/// interactions into a lossless [`ReplayLog`].
pub fn run_jit_recorded<H: RtPortHost + 'static>(
    unit: &CompiledUnit,
    config: &RunConfig,
    host: H,
) -> Result<(RunOutput, ReplayLog), DriverError> {
    let (recorder, rx) = DroppingRecorder::new(host);
    let out = run_jit(unit, config, Some(Box::new(recorder)))?;
    Ok((out, rx.recv().map_err(rt_err)?))
}

/// Executes a verified [`ZirModule`] via Cranelift JIT while recording all port
/// interactions into a lossless [`ReplayLog`].
pub fn run_zir_recorded<H: RtPortHost + 'static>(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    atoms: AtomTable,
    interner: &Interner,
    config: &RunConfig,
    host: H,
) -> Result<(RunOutput, ReplayLog), DriverError> {
    let (rec, rx) = DroppingRecorder::new(host);
    let out = run_zir_jit(
        module,
        rc_plan,
        atoms,
        interner,
        config,
        Some(Box::new(rec)),
    )?;
    Ok((out, rx.recv().map_err(rt_err)?))
}

/// Output produced by deterministic offline replay via [`replay_jit`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReplayOutput {
    /// Executed JIT output.
    pub run: RunOutput,
    /// Verified `stdout` bytes reproduced during replay.
    pub stdout: Vec<u8>,
    /// Verified `stderr` bytes reproduced during replay.
    pub stderr: Vec<u8>,
    /// Number of recorded port events verified.
    pub events_verified: usize,
}

/// Deterministically replays `unit` against a recorded [`ReplayLog`], verifying
/// bit-identical port outputs, full event consumption, and zero heap leaks.
pub fn replay_jit(
    unit: &CompiledUnit,
    log: ReplayLog,
    config: &RunConfig,
) -> Result<ReplayOutput, DriverError> {
    let (replayer, rx) = DroppingReplayer::new(config.port_caps.clone(), log);
    finish_replay(run_jit(unit, config, Some(Box::new(replayer)))?, rx)
}

/// Deterministically replays a verified [`ZirModule`] against a recorded [`ReplayLog`].
pub fn replay_zir(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    atoms: AtomTable,
    interner: &Interner,
    log: ReplayLog,
    config: &RunConfig,
) -> Result<ReplayOutput, DriverError> {
    let (rep, rx) = DroppingReplayer::new(config.port_caps.clone(), log);
    let run = run_zir_jit(
        module,
        rc_plan,
        atoms,
        interner,
        config,
        Some(Box::new(rep)),
    )?;
    finish_replay(run, rx)
}

/// Configuration for standalone native ELF AOT builds via [`build_aot`].
#[derive(Clone, Debug)]
pub struct BuildConfig {
    /// Destination executable path on disk.
    pub output_path: PathBuf,
    /// Strips symbol and debug sections (`--strip-all`) for minimal `< 1 MB` binaries.
    pub strip: bool,
    /// Emits DWARF5 line-program debug sections into the intermediate ELF object.
    pub emit_dwarf: bool,
    /// Cranelift backend optimization level (`Fast` or `Speed`).
    pub opt_level: OptLevel,
    /// Enables proof-driven lowering optimizations in `zed-codegen`.
    pub enable_proof_opts: bool,
    /// Maximum runtime recursion depth baked into `zed_aot_run`.
    pub stack_limit: u32,
    /// Runtime port capabilities baked into the executable.
    pub port_caps: PortCaps,
    /// Deterministic resource limits baked into the executable grant table.
    pub main_limits: MainLimits,
    /// Output/exit-code protocol for the generated C `main` shim.
    pub output_mode: AotOutputMode,
    /// Normal-exit heap reclamation policy (`FullTeardownVerify` vs `ExitNoFreePure`).
    pub exit_reclaim: ExitReclaimPolicy,
    /// DWARF5 compilation directory (`DW_AT_comp_dir`).
    pub comp_dir: String,
    /// Native linker driver (`Lld` auto-detected when available).
    pub linker: LinkerKind,
    /// Standalone runtime static archive build/cache configuration.
    pub archive: RuntimeArchiveConfig,
}

impl BuildConfig {
    /// Creates a default stripped LLD build configuration targeting `output_path`.
    #[must_use]
    pub fn new(output_path: impl Into<PathBuf>) -> Self {
        Self {
            output_path: output_path.into(),
            strip: true,
            emit_dwarf: true,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            stack_limit: DEFAULT_STACK_LIMIT,
            port_caps: PortCaps::default(),
            main_limits: MainLimits::unbounded(),
            output_mode: AotOutputMode::PrintResult,
            exit_reclaim: ExitReclaimPolicy::FullTeardownVerify,
            comp_dir: ".".to_owned(),
            linker: LinkerKind::detect(),
            archive: RuntimeArchiveConfig::default(),
        }
    }
}

/// Metadata produced by [`build_aot`].
#[derive(Clone, Debug)]
pub struct BuildOutput {
    /// Linked native executable metadata (path, byte size, strip flag, cache hit).
    pub binary: LinkedBinary,
    /// Size of the intermediate relocatable `.o` object in bytes.
    pub object_bytes: usize,
    /// Proof-driven optimization counters collected during AOT lowering.
    pub opt_stats: OptStats,
    /// Emitted DWARF5 debug-line summary.
    pub debug_summary: DwarfSummary,
}

/// Emits a relocatable x86_64 ELF object (`.o`) with DWARF5 line tables for `unit`.
pub fn emit_aot_object(
    unit: &CompiledUnit,
    config: &BuildConfig,
) -> Result<AotObject, DriverError> {
    let (module, rc_plan) = unit.select_zir(true)?;
    emit_aot_for_unit(unit, module, rc_plan, config)
}

/// Links `obj` via LLVM LLD and verifies standalone ELF hygiene (`< 1 MB` stripped).
pub fn link_aot_object(obj: &AotObject, config: &BuildConfig) -> Result<BuildOutput, DriverError> {
    let link_cfg = LinkConfig {
        output_path: config.output_path.clone(),
        strip: config.strip,
        linker: config.linker,
        archive: config.archive.clone(),
    };
    let binary = link_executable(obj, &link_cfg)?;
    if let Err(err) =
        crate::agent_elf::verify_standalone_aot_hygiene(&obj.bytes, &binary.path, config.strip)
    {
        let _ = fs::remove_file(&binary.path);
        return Err(err);
    }
    Ok(BuildOutput {
        binary,
        object_bytes: obj.bytes.len(),
        opt_stats: obj.opt_stats,
        debug_summary: obj.debug_summary,
    })
}

/// Emits a DWARF5 ELF object for `unit` and links a standalone executable (`< 1 MB`).
pub fn build_aot(unit: &CompiledUnit, config: &BuildConfig) -> Result<BuildOutput, DriverError> {
    link_aot_object(&emit_aot_object(unit, config)?, config)
}
