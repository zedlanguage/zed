//! Target-overridable intrinsics and multi-target `--cpu-tiers` driver
//! orchestration, inspection, AOT building, and 4-way cross-tier differential
//! verification (`R9-04b/target-intrinsics-rust`, `design/05-04 §5b.3–§5b.5`).

#![forbid(unsafe_code)]

use std::fs;
use std::path::Path;
use std::process::Command;

use zed_check::IntrinsicCheckConfig;
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, FuncCodegenInfo, InspectConfig, OptLevel,
    check_standalone_elf,
};
use zed_intern::Interner;
use zed_kernel::BuiltinAtoms;
use zed_opt::{SimdElemKind, TierVectorPlan, plan_multi_tier_vectorization};
use zed_rt::{CpuFeatureOverride, DEFAULT_STACK_LIMIT, host_cpu_feature_mask};
use zed_span::SourceMap;
use zed_stage::{
    IntrinsicStageReport, StagedUnit, compile_unit_interleaved_with_mode,
    stage_intrinsics_multi_tier, stage_intrinsics_single_target,
};
use zed_syntax::SyntaxMode;
use zed_verify::TraceOrderCert;
use zed_zir::{CpuTierSpec, NodeKind, PrimOp, TargetArch, ZirModule};

use crate::diag_bridge::{DiagFormat, collect_unit_diagnostics};
use crate::oracle::{
    MAX_STANDALONE_AOT_BYTES, assert_parity, decode_utf8_trimmed, eval_kernel_value,
    extract_main_return_type, format_kernel_canonical_typed, verify_kernel_wire_parity_typed,
};
use crate::pipeline::{
    BuildConfig, BuildOutput, CompileConfig, CompiledUnit, RunConfig, build_aot, run_jit,
};
use crate::prelude::prepare_source_with_mode;
use crate::remarks::inspect_compiled_unit;
use crate::{DriverError, io_err};

/// Result of compiling a Zed unit for one or more explicit `--cpu-tiers`.
#[derive(Debug)]
pub struct MultiTierCompileOutput {
    /// Compiled unit whose `ResidualZir` is specialized for `tiers`.
    pub unit: CompiledUnit,
    /// Ordered compiled tiers (`tiers[0]` is always the baseline fallback).
    pub tiers: Vec<CpuTierSpec>,
    /// Staging report counting pruned queries, dead arms, variants, and fallbacks.
    pub stage_report: IntrinsicStageReport,
    /// Per-tier vectorization plans derived after dead-branch pruning.
    pub vector_plans: Vec<TierVectorPlan>,
}

/// Verified JIT and stripped AOT execution results for one runtime CPU tier.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TierParityEntry {
    /// Canonical tier name (`"baseline"`, `"v3"`, `"crypto"`, ...).
    pub tier_name: String,
    /// Feature bitmask injected via [`CpuFeatureOverride`].
    pub tier_mask: u64,
    /// Canonical value returned by `Post-PE JIT` under `tier_mask`.
    pub jit_canonical: String,
    /// Canonical value printed by the stripped AOT ELF under `tier_mask`.
    pub aot_canonical: String,
    /// Live RC heap objects after JIT release (guaranteed `0`).
    pub jit_live_objects: u64,
}

/// Complete 4-way and multi-tier differential parity report.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MultiTierOracleReport {
    /// Canonical value produced by `zed-kernel` pure-Zed fallback evaluation.
    pub kernel_canonical: String,
    /// Canonical value produced by `Pre-PE JIT`.
    pub pre_pe_jit_canonical: String,
    /// Canonical value produced by `Post-PE JIT` on native host features.
    pub post_pe_jit_canonical: String,
    /// Canonical value printed by the stripped standalone AOT ELF on host features.
    pub aot_canonical: String,
    /// Byte size of the stripped standalone AOT ELF (`< 1 MB`, `0` compiler symbols).
    pub aot_elf_bytes: u64,
    /// Per-tier JIT and AOT parity checks under deterministic [`CpuFeatureOverride`].
    pub tier_results: Vec<TierParityEntry>,
    /// Staging report from intrinsic pruning and tier specialization.
    pub stage_report: IntrinsicStageReport,
    /// Post-pruning per-tier vectorization plans from `zed-opt`.
    pub vector_plans: Vec<TierVectorPlan>,
}

/// Parses a CLI `--cpu-tiers` value (e.g. `"baseline,v3"`, `"baseline,v3+,v4+"`, `"multi"`)
/// for the current host [`TargetArch`].
pub fn parse_cpu_tiers_flag(spec: &str) -> Result<Vec<CpuTierSpec>, DriverError> {
    CpuTierSpec::parse_tier_list(spec, TargetArch::host()).map_err(DriverError::Runtime)
}

fn module_has_target_query(zir: &ZirModule) -> bool {
    zir.nodes
        .iter_enumerated()
        .any(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::TargetHasIntrinsic(_))))
}

fn rt_err(e: impl std::fmt::Display) -> DriverError {
    DriverError::Runtime(e.to_string())
}

fn host_tier() -> CpuTierSpec {
    CpuTierSpec::from_host_mask(TargetArch::host(), host_cpu_feature_mask())
}

fn compose_intrinsic_shake_stats(
    first: &zed_zir::TreeShakeStats,
    second: &zed_zir::TreeShakeStats,
) -> zed_zir::TreeShakeStats {
    let func_remap = first
        .func_remap
        .iter()
        .map(|opt| opt.and_then(|mid| second.remapped_func(mid)))
        .collect();
    zed_zir::TreeShakeStats {
        funcs_before: first.funcs_before,
        funcs_after: second.funcs_after,
        funcs_removed: first.funcs_removed.saturating_add(second.funcs_removed),
        regions_removed: first.regions_removed.saturating_add(second.regions_removed),
        nodes_removed: first.nodes_removed.saturating_add(second.nodes_removed),
        func_remap,
    }
}

/// Applies default single-target host intrinsic pruning to `staged.residual`
/// ONLY when the module actually references `@intrinsic` or `target::has_intrinsic`.
pub(crate) fn stage_unit_default_intrinsics(staged: &mut StagedUnit) -> Result<(), DriverError> {
    if let Some(res) = staged.residual.as_mut()
        && (!res.residual_module.intrinsics.is_empty()
            || module_has_target_query(&res.residual_module))
    {
        let orig = std::mem::take(&mut res.residual_module);
        let (shaken, rc, report) = stage_intrinsics_single_target(orig, &host_tier())?;
        res.residual_module = shaken;
        res.residual_rc_plan = rc;
        res.tree_shake_stats =
            compose_intrinsic_shake_stats(&res.tree_shake_stats, &report.tree_shake);
    }
    Ok(())
}

#[derive(Default)]
struct TierStagePlan {
    stage_report: IntrinsicStageReport,
    middle_end: Option<crate::middle_end::MiddleEndReport>,
    egraph_certs: Vec<crate::middle_end::EGraphCertEntry>,
    pre_spec_trace_order_cert: Option<TraceOrderCert>,
    trace_order_cert: Option<TraceOrderCert>,
    vector_plans: Vec<TierVectorPlan>,
}

fn stage_and_plan_tiers(
    staged: &mut StagedUnit,
    diagnostics: &zed_diag::DiagBag,
    effective_tiers: &[CpuTierSpec],
    middle_end_level: crate::middle_end::MiddleEndLevel,
    interner: &mut Interner,
) -> Result<TierStagePlan, DriverError> {
    if diagnostics.has_errors() {
        return Ok(TierStagePlan::default());
    }
    let Some(res) = staged.residual.as_mut() else {
        return Ok(TierStagePlan::default());
    };
    let orig = std::mem::take(&mut res.residual_module);
    let (shaken, rc, stage_report) = if effective_tiers.len() <= 1 {
        stage_intrinsics_single_target(orig, &effective_tiers[0])
    } else {
        stage_intrinsics_multi_tier(orig, effective_tiers, interner)
    }?;
    res.residual_module = shaken;
    res.residual_rc_plan = rc;
    res.tree_shake_stats =
        compose_intrinsic_shake_stats(&res.tree_shake_stats, &stage_report.tree_shake);
    let me =
        crate::middle_end::run_middle_end_and_ddg(staged, diagnostics, interner, middle_end_level)?;
    let vector_plans = staged.residual.as_ref().map_or(Ok(Vec::new()), |res| {
        let has_cs = !res.residual_module.cryptosafe_funcs.is_empty();
        plan_multi_tier_vectorization(
            &res.residual_module,
            me.trace_order_cert.as_ref(),
            SimdElemKind::I64,
            has_cs,
        )
        .map_err(rt_err)
    })?;
    Ok(TierStagePlan {
        stage_report,
        middle_end: me.middle_end,
        egraph_certs: me.egraph_certs,
        pre_spec_trace_order_cert: me.pre_spec_trace_order_cert,
        trace_order_cert: me.trace_order_cert,
        vector_plans,
    })
}

/// Compiles `source` for explicit `tiers` under [`SyntaxMode::DotAssign`].
pub fn compile_source_with_cpu_tiers(
    file_name: &str,
    source: &str,
    tiers: &[CpuTierSpec],
    config: CompileConfig,
) -> Result<MultiTierCompileOutput, DriverError> {
    compile_source_with_cpu_tiers_with_mode(file_name, source, tiers, config, SyntaxMode::DotAssign)
}

/// Compiles `source` for explicit `tiers` under an explicit [`SyntaxMode`], running
/// stage-time `TargetHasIntrinsic` pruning, multi-tier specialization (`fn__tierK`),
/// fallback-body tree-shaking, and per-tier vectorization planning (`zed-opt::intrinsic_vec`).
pub fn compile_source_with_cpu_tiers_with_mode(
    file_name: &str,
    source: &str,
    tiers: &[CpuTierSpec],
    config: CompileConfig,
    mode: SyntaxMode,
) -> Result<MultiTierCompileOutput, DriverError> {
    let prepared = prepare_source_with_mode(source, config.use_prelude, mode);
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
    let mut staged = compile_unit_interleaved_with_mode(
        file_id,
        effective,
        icfg,
        &mut interner,
        config.stage_limits,
        mode,
    )?;
    let diagnostics = collect_unit_diagnostics(&staged, &interner);
    let effective_tiers = if tiers.is_empty() {
        vec![host_tier()]
    } else {
        tiers.to_vec()
    };
    let plan = stage_and_plan_tiers(
        &mut staged,
        &diagnostics,
        &effective_tiers,
        config.middle_end,
        &mut interner,
    )?;
    let unit = CompiledUnit {
        sources,
        file_id,
        interner,
        atoms,
        staged,
        diagnostics,
        prelude_used: prepared.prelude_used,
        pre_spec_trace_order_cert: plan.pre_spec_trace_order_cert,
        trace_order_cert: plan.trace_order_cert,
        middle_end: plan.middle_end,
        proof_discharge: crate::proof_discharge::ProofDischargeReport::default(),
        egraph_certs: plan.egraph_certs,
    };
    Ok(MultiTierCompileOutput {
        unit,
        tiers: effective_tiers,
        stage_report: plan.stage_report,
        vector_plans: plan.vector_plans,
    })
}

/// Compiles `source` for explicit `tiers` and inspects lowered CLIF / native `vcode`.
pub fn inspect_source_with_cpu_tiers(
    file_name: &str,
    source: &str,
    tiers: &[CpuTierSpec],
    fn_name: Option<&str>,
    config: &InspectConfig,
) -> Result<Vec<FuncCodegenInfo>, DriverError> {
    let mut compiled =
        compile_source_with_cpu_tiers(file_name, source, tiers, CompileConfig::default())?;
    inspect_compiled_unit(&mut compiled.unit, fn_name, config)
}

/// Reads and compiles `.zed` `path` for explicit `tiers` and inspects lowered CLIF / `vcode`.
pub fn inspect_file_with_cpu_tiers(
    path: &Path,
    tiers: &[CpuTierSpec],
    fn_name: Option<&str>,
    config: &InspectConfig,
) -> Result<Vec<FuncCodegenInfo>, DriverError> {
    let source = fs::read_to_string(path).map_err(io_err)?;
    let file_name = path.display().to_string();
    inspect_source_with_cpu_tiers(&file_name, &source, tiers, fn_name, config)
}

fn ensure_no_compile_errors(unit: &CompiledUnit) -> Result<(), DriverError> {
    if unit.has_errors() {
        return Err(DriverError::CompileFailed {
            error_count: unit.diagnostics.error_count(),
            rendered: unit.render_diagnostics(DiagFormat::Plain),
        });
    }
    Ok(())
}

/// Compiles `source` for explicit `tiers` using `compile_cfg` and links a
/// standalone AOT ELF executable.
pub fn build_aot_with_cpu_tiers_and_config(
    file_name: &str,
    source: &str,
    tiers: &[CpuTierSpec],
    compile_cfg: CompileConfig,
    build_cfg: &BuildConfig,
) -> Result<(BuildOutput, MultiTierCompileOutput), DriverError> {
    let compiled = compile_source_with_cpu_tiers(file_name, source, tiers, compile_cfg)?;
    ensure_no_compile_errors(&compiled.unit)?;
    let built = build_aot(&compiled.unit, build_cfg)?;
    Ok((built, compiled))
}

/// Compiles `source` for explicit `tiers` and links a standalone AOT ELF executable.
pub fn build_aot_with_cpu_tiers(
    file_name: &str,
    source: &str,
    tiers: &[CpuTierSpec],
    build_cfg: &BuildConfig,
) -> Result<(BuildOutput, MultiTierCompileOutput), DriverError> {
    build_aot_with_cpu_tiers_and_config(
        file_name,
        source,
        tiers,
        CompileConfig::default(),
        build_cfg,
    )
}

fn exec_aot_with_tier_mask(path: &Path, mask: Option<u64>) -> Result<String, DriverError> {
    let mut cmd = Command::new(path);
    if let Some(m) = mask {
        let (k, v) = CpuFeatureOverride::env_pair(m);
        cmd.env(k, v);
    }
    let run = cmd.output().map_err(io_err)?;
    if run.status.code() != Some(0) {
        return Err(DriverError::Runtime(format!(
            "AOT executable exited {:?}; stderr={}",
            run.status.code(),
            String::from_utf8_lossy(&run.stderr)
        )));
    }
    decode_utf8_trimmed(run.stdout)
}

fn verify_tier_parity_entries(
    unit: &CompiledUnit,
    tiers: &[CpuTierSpec],
    post_cfg: &RunConfig,
    elf_path: &Path,
    kernel_canonical: &str,
) -> Result<Vec<TierParityEntry>, DriverError> {
    let host_mask = host_cpu_feature_mask();
    let mut tier_results = Vec::new();
    for tier in tiers {
        if (host_mask & tier.req_mask) != tier.req_mask {
            continue;
        }
        let jit_out = {
            let _guard = CpuFeatureOverride::scoped(tier.req_mask);
            run_jit(unit, post_cfg, None)?
        };
        let aot_out = exec_aot_with_tier_mask(elf_path, Some(tier.req_mask))?;
        assert_parity(
            "multi-tier JIT vs kernel",
            kernel_canonical,
            &jit_out.canonical,
        )?;
        assert_parity("multi-tier AOT vs kernel", kernel_canonical, &aot_out)?;
        tier_results.push(TierParityEntry {
            tier_name: tier.name.clone(),
            tier_mask: tier.req_mask,
            jit_canonical: jit_out.canonical,
            aot_canonical: aot_out,
            jit_live_objects: jit_out.live_objects,
        });
    }
    Ok(tier_results)
}

fn eval_kernel_and_jits(
    unit: &mut CompiledUnit,
) -> Result<(String, String, String, RunConfig), DriverError> {
    let k_val = eval_kernel_value(unit)?;
    let main_ret = extract_main_return_type(unit);
    let (raw_k, exact) = format_kernel_canonical_typed(
        &k_val,
        main_ret,
        &unit.staged.typed.arena,
        DEFAULT_STACK_LIMIT,
    )?;
    let pre_cfg = RunConfig {
        opt_level: OptLevel::Speed,
        use_residual: false,
        ..RunConfig::default()
    };
    let post_cfg = RunConfig {
        use_residual: true,
        ..pre_cfg.clone()
    };
    let pre_out = run_jit(unit, &pre_cfg, None)?;
    let post_out = run_jit(unit, &post_cfg, None)?;
    let kernel_canonical = verify_kernel_wire_parity_typed(
        unit.atoms.errs,
        &raw_k,
        &post_out.canonical,
        exact,
        main_ret,
        &unit.staged.typed.arena,
    )?;
    assert_parity(
        "Pre-PE JIT vs kernel",
        &kernel_canonical,
        &pre_out.canonical,
    )?;
    Ok((
        kernel_canonical,
        pre_out.canonical,
        post_out.canonical,
        post_cfg,
    ))
}

fn verify_aot_elf(path: &Path, expected: &str) -> Result<String, DriverError> {
    let elf_bytes = fs::read(path).map_err(io_err)?;
    check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let aot_canonical = exec_aot_with_tier_mask(path, None)?;
    assert_parity("stripped AOT ELF vs kernel", expected, &aot_canonical)?;
    Ok(aot_canonical)
}

/// Runs full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
/// stripped AOT ELF < 1 MB`) AND verifies every host-executable tier in `tiers`
/// through deterministic [`CpuFeatureOverride`] injection in both JIT and AOT ELF!
pub fn verify_multi_tier_differential(
    file_name: &str,
    source: &str,
    tiers: &[CpuTierSpec],
    work_dir: &Path,
) -> Result<MultiTierOracleReport, DriverError> {
    let mut compiled =
        compile_source_with_cpu_tiers(file_name, source, tiers, CompileConfig::default())?;
    ensure_no_compile_errors(&compiled.unit)?;
    let (kernel_canonical, pre_pe_jit_canonical, post_pe_jit_canonical, post_cfg) =
        eval_kernel_and_jits(&mut compiled.unit)?;

    fs::create_dir_all(work_dir).map_err(io_err)?;
    let exe_path = work_dir.join("multi_tier_aot_bin");
    let build_cfg = BuildConfig {
        emit_dwarf: false,
        ..BuildConfig::new(&exe_path)
    };
    let built = build_aot(&compiled.unit, &build_cfg)?;
    let aot_canonical = verify_aot_elf(&built.binary.path, &kernel_canonical)?;
    let tier_results = verify_tier_parity_entries(
        &compiled.unit,
        &compiled.tiers,
        &post_cfg,
        &built.binary.path,
        &kernel_canonical,
    )?;
    Ok(MultiTierOracleReport {
        kernel_canonical,
        pre_pe_jit_canonical,
        post_pe_jit_canonical,
        aot_canonical,
        aot_elf_bytes: built.binary.size_bytes,
        tier_results,
        stage_report: compiled.stage_report,
        vector_plans: compiled.vector_plans,
    })
}

#[cfg(test)]
#[path = "intrinsics_driver_tests.rs"]
mod tests;
