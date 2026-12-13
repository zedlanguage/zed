//! Unified SSA backend bridge wiring [`crate::simd`], [`crate::quant_simd`],
//! [`crate::approx_math`], [`crate::abi_dual`], and [`crate::ssa_par_fork`]
//! into [`JitModule`], [`crate::obj_emit`], and [`crate::ssa_lower`]
//! (`R7-02b` + `R9-04b`, `100% #![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

mod isa_gate;

pub use isa_gate::{
    X86IsaTier, active_x86_isa_tier, build_gated_x86_isa, isa_tier_supported, quant_isa_gate_ok,
    validate_isa_tier_for_mask, validate_quant_isa_gate, validate_simd_isa_gate,
};
pub(crate) use isa_gate::{isa_for_module_with_backends, resolve_module_isa_tier};

use cranelift_codegen::settings::OptLevel as ClifOptLevel;
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_hash::FastHashSet;
use zed_rt::plan_wavefront_hyperplane;
use zed_zir::{DomainSummary, FuncId, ModuleRcPlan, ZirModule, ZirType};

use crate::abi_dual::{
    AbiBoundaryKind, AbiDualError, BuildProfile, ClifDualArtifact, DualLoweringConfig,
    DualLoweringPlan, DualNicheContext, DualNichePlan, classify_dual_niche,
    emit_dual_strategy_stub_clif, emit_niche_boundary_clif, plan_module_dual_lowering,
    verify_dual_lowering_plan, verify_one_repr_per_type,
};
use crate::approx_math::{
    ApproxMathError, ApproxMathOp, ApproxMathPlan, CompiledApproxKernel,
    compile_approx_kernel_jit_with_isa, lower_approx_plan_into_module,
};
use crate::jit::{JitConfig, JitModule};
use crate::proof_opts::ModuleOptPlan;
use crate::quant_simd::{
    CompiledQuantKernel, QuantKernelPlan, QuantLowerError, compile_quant_kernel_jit_with_isa,
    lower_quant_plan_into_module,
};
use crate::simd::{
    CompiledSimdKernel, SimdKernelPlan, SimdLowerError, compile_simd_kernel_jit_with_isa,
    lower_simd_plan_into_module,
};
use crate::ssa_par_fork::{ParForkAuditSummary, audit_module_par_forks};
use crate::wavefront_tiled::{
    LoweredWavefront2DFamily, WavefrontDispatchPolicy, WavefrontTiled2DPlan,
    detect_certified_wavefront_2d_thetas, extract_wavefront_2d_families,
    lower_wavefront_tiled_2d_family_into_module, lower_wavefront_tiled_2d_into_module,
};
use crate::{CodegenError, OptLevel};

/// Optional bundle of validated SIMD, quantized SIMD, `@approx` math, and
/// Dual-Strategy lowering descriptors lowered alongside a [`ZirModule`].
#[derive(Clone, Debug, Default)]
pub struct BackendKernelBundle {
    /// CPU SIMD auto-vectorized kernels lowered via [`crate::simd`].
    pub simd_plans: Vec<SimdKernelPlan>,
    /// Quantized (`i1`/`t1_58`/`i2`/`i4`/`i8`) and `Fixed(m, n)` kernels via [`crate::quant_simd`].
    pub quant_plans: Vec<QuantKernelPlan>,
    /// `@approx` Remez/PWL/Newton and certified bilinear kernels via [`crate::approx_math`].
    pub approx_plans: Vec<ApproxMathPlan>,
    /// Optional explicit x86-64 ISA tier verified fail-closed against the active mask.
    pub requested_isa_tier: Option<X86IsaTier>,
    /// Optional deterministic CPU feature mask override (defaults to `active_cpu_feature_mask()`).
    pub feature_mask_override: Option<u64>,
    /// Disables `SpeculativeSelect` lowering globally (`--no-speculate`).
    pub no_speculate: bool,
    /// Disables multi-threaded tiled wavefront dispatch globally (`--no-threads`).
    pub no_threads: bool,
    /// Disables horizontal 128-bit SIMD SLP lowering (`Wave O4-A`).
    pub disable_slp: bool,
    /// Explicit 2D `(1, 1)` tiled wavefront plans lowered alongside certified ZIR `Theta`s.
    pub wavefront_tiled_plans: Vec<WavefrontTiled2DPlan>,
    /// Optional set of polymorphic [`FuncId`]s for `abi_dual` witness-table planning.
    pub polymorphic_funcs: FastHashSet<FuncId>,
}

/// Summary counters recorded on [`crate::ssa_lower::LoweredModule`] and
/// [`JitModule`] describing every wired `R7-02b` backend artifact lowered.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct VecBackendSummary {
    /// Active x86-64 ISA tier verified for this module lowering.
    pub isa_tier: X86IsaTier,
    /// Number of `zed_codegen::simd` kernels emitted into the Cranelift module.
    pub simd_kernels_lowered: usize,
    /// Number of `zed_codegen::quant_simd` kernels emitted into the Cranelift module.
    pub quant_kernels_lowered: usize,
    /// Number of `zed_codegen::approx_math` kernels emitted into the Cranelift module.
    pub approx_kernels_lowered: usize,
    /// Number of certified 2D `(1, 1)` hyperplane wavefront `Theta` nests detected in `zir`.
    pub wavefront_certified_thetas: usize,
    /// Number of `zed_codegen::wavefront_tiled` kernels emitted into the Cranelift module.
    pub wavefront_tiled_2d_kernels: usize,
    /// Number of SSA values classified into safe internal niches by `abi_dual`.
    pub dual_niched_values: usize,
    /// Number of polymorphic functions lowered via `LayoutPolymorphicWitness`.
    pub dual_witness_funcs: usize,
    /// Number of exported ABI boundaries verified to materialize `StandardWord`.
    pub dual_exported_boundaries: usize,
    /// `ParFork` and `DagSchedule` policy audit counters from [`crate::ssa_par_fork`].
    pub par_fork_audit: ParForkAuditSummary,
}

pub(crate) fn map_simd_err(err: SimdLowerError) -> CodegenError {
    CodegenError::Backend(err.to_string())
}

fn map_quant_err(err: QuantLowerError) -> CodegenError {
    CodegenError::Backend(err.to_string())
}

fn map_approx_err(err: ApproxMathError) -> CodegenError {
    CodegenError::Backend(err.to_string())
}

fn map_dual_err(err: AbiDualError) -> CodegenError {
    CodegenError::Backend(err.to_string())
}

fn opt_level_from_clif(level: ClifOptLevel) -> OptLevel {
    match level {
        ClifOptLevel::None => OptLevel::Fast,
        ClifOptLevel::Speed | ClifOptLevel::SpeedAndSize => OptLevel::Speed,
    }
}

fn check_approx_plan_safety(zir: &ZirModule, plan: &ApproxMathPlan) -> Result<(), CodegenError> {
    let module_cs = !zir.cryptosafe_funcs.is_empty();
    let is_float_approx = match &plan.op {
        ApproxMathOp::RemezPoly { .. }
        | ApproxMathOp::PwlLut { .. }
        | ApproxMathOp::NewtonRefine { .. } => true,
        ApproxMathOp::Bilinear {
            kind,
            approx_opt_in,
        } => {
            if kind.float_kind().is_some() && !*approx_opt_in {
                return Err(CodegenError::Backend(format!(
                    "strict IEEE float forbids bilinear kernel `{}` without @approx",
                    plan.symbol
                )));
            }
            kind.float_kind().is_some()
        }
    };
    if is_float_approx && (module_cs || plan.is_cryptosafe) {
        return Err(CodegenError::Backend(format!(
            "@cryptosafe forbids @approx float kernel `{}`",
            plan.symbol
        )));
    }
    Ok(())
}

fn emit_bundle_kernels<M: Module>(
    zir: &ZirModule,
    clif: &mut M,
    bundle: &BackendKernelBundle,
    isa_tier: X86IsaTier,
    available_mask: u64,
) -> Result<(usize, usize, usize), CodegenError> {
    let (mut simd_cnt, mut quant_cnt, mut approx_cnt) = (0usize, 0usize, 0usize);
    for sp in &bundle.simd_plans {
        validate_simd_isa_gate(sp, isa_tier, available_mask)?;
        if !zir.cryptosafe_funcs.is_empty() && sp.op.simd_elem().is_some_and(|e| e.is_float()) {
            return Err(CodegenError::Backend(format!(
                "@cryptosafe forbids float SIMD kernel `{}`",
                sp.symbol
            )));
        }
        let _ = lower_simd_plan_into_module(clif, sp).map_err(map_simd_err)?;
        simd_cnt += 1;
    }
    for qp in &bundle.quant_plans {
        validate_quant_isa_gate(qp.op, available_mask)?;
        let _ = lower_quant_plan_into_module(clif, qp).map_err(map_quant_err)?;
        quant_cnt += 1;
    }
    for ap in &bundle.approx_plans {
        check_approx_plan_safety(zir, ap)?;
        let _ = lower_approx_plan_into_module(clif, ap).map_err(map_approx_err)?;
        approx_cnt += 1;
    }
    Ok((simd_cnt, quant_cnt, approx_cnt))
}

/// Pre-lowering backend audit and gated kernel counters produced by
/// [`prepare_vec_backends`] ahead of SSA function lowering.
#[derive(Clone, Debug)]
pub(crate) struct PreparedVecBackends {
    isa_tier: X86IsaTier,
    simd_kernels_lowered: usize,
    quant_kernels_lowered: usize,
    approx_kernels_lowered: usize,
    wavefront_certified_thetas: usize,
    wavefront_tiled_2d_kernels: usize,
    par_fork_audit: ParForkAuditSummary,
    pub(crate) wavefront_2d_families:
        zed_hash::FastHashMap<zed_zir::NodeId, LoweredWavefront2DFamily>,
}

type WavefrontEmitOut = (
    usize,
    usize,
    zed_hash::FastHashMap<zed_zir::NodeId, LoweredWavefront2DFamily>,
);

fn emit_wavefront_tiled_kernels<M: Module>(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    clif: &mut M,
    rt_wf_tiled: Option<ClifFuncId>,
    target: crate::strategy::TargetKind,
    bundle: Option<&BackendKernelBundle>,
) -> Result<WavefrontEmitOut, CodegenError> {
    let no_threads = bundle.is_some_and(|b| b.no_threads);
    let policy = WavefrontDispatchPolicy::for_target(target, no_threads);
    let certified = detect_certified_wavefront_2d_thetas(zir);
    let extracted = extract_wavefront_2d_families(zir, opt);
    let mut families = zed_hash::FastHashMap::default();
    let mut lowered = 0usize;
    for (idx, fam) in extracted.into_iter().enumerate() {
        let sym = format!("zed_wf_fam_t{}_{idx}", fam.outer_theta.0);
        let (disp_fid, col0_fid) =
            lower_wavefront_tiled_2d_family_into_module(clif, rt_wf_tiled, &sym, policy, &fam)?;
        let outer = fam.outer_theta;
        families.insert(
            outer,
            LoweredWavefront2DFamily {
                extracted: fam,
                disp_fid,
                col0_fid,
                force_single_worker: !policy.allows_parallel(),
            },
        );
        lowered += 1;
    }
    if !certified.is_empty()
        && let Ok(sched) = plan_wavefront_hyperplane(&[1, 1], &[&[1, 0], &[0, 1], &[1, 1]])
    {
        for (idx, cert) in certified.iter().enumerate() {
            if families.contains_key(&cert.outer_theta) {
                continue;
            }
            let plan = WavefrontTiled2DPlan {
                symbol: format!("zed_wf_auto_t{}_{idx}", cert.outer_theta.0),
                schedule: sched.clone(),
                body: None,
                policy,
                static_dims: None,
            };
            let _ = lower_wavefront_tiled_2d_into_module(clif, rt_wf_tiled, &plan)?;
            lowered += 1;
        }
    }
    if let Some(b) = bundle {
        for plan in &b.wavefront_tiled_plans {
            let _ = lower_wavefront_tiled_2d_into_module(clif, rt_wf_tiled, plan)?;
            lowered += 1;
        }
    }
    Ok((certified.len(), lowered, families))
}

/// Resolves the module ISA tier fail-closed, updates `ext.par_fork_policy`,
/// runs `ssa_par_fork` `@cryptosafe` & policy audits, and emits gated `simd` /
/// `quant_simd` / `approx_math` / `wavefront_tiled` kernels directly inside `clif`
/// before SSA function lowering.
pub(crate) fn prepare_vec_backends<M: Module>(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    clif: &mut M,
    rt_wf_tiled: Option<ClifFuncId>,
    bundle: Option<&BackendKernelBundle>,
    ext: &mut crate::ssa_lower_ext::LowerExtState,
) -> Result<PreparedVecBackends, CodegenError> {
    let (isa_tier, available_mask) = resolve_module_isa_tier(zir, bundle)?;
    let no_spec = bundle.is_some_and(|b| b.no_speculate);
    ext.par_fork_policy.target = isa_tier.target_kind();
    ext.par_fork_policy.no_speculate = no_spec;
    let par_fork_audit = audit_module_par_forks(zir, isa_tier.target_kind(), no_spec)?;
    let (simd_kernels_lowered, quant_kernels_lowered, approx_kernels_lowered) = match bundle {
        Some(b) => emit_bundle_kernels(zir, clif, b, isa_tier, available_mask)?,
        None => (0, 0, 0),
    };
    let (wavefront_certified_thetas, wavefront_tiled_2d_kernels, wavefront_2d_families) =
        emit_wavefront_tiled_kernels(zir, opt, clif, rt_wf_tiled, isa_tier.target_kind(), bundle)?;
    Ok(PreparedVecBackends {
        isa_tier,
        simd_kernels_lowered,
        quant_kernels_lowered,
        approx_kernels_lowered,
        wavefront_certified_thetas,
        wavefront_tiled_2d_kernels,
        par_fork_audit,
        wavefront_2d_families,
    })
}

fn plan_and_verify_dual_raw(
    zir: &ZirModule,
    cfg: &DualLoweringConfig,
) -> Result<DualLoweringPlan, AbiDualError> {
    let plan = plan_module_dual_lowering(zir, cfg)?;
    verify_dual_lowering_plan(zir, &plan, cfg)?;
    Ok(plan)
}

fn plan_and_verify_dual(
    zir: &ZirModule,
    cfg: &DualLoweringConfig,
) -> Result<DualLoweringPlan, CodegenError> {
    plan_and_verify_dual_raw(zir, cfg).map_err(map_dual_err)
}

/// Runs `abi_dual` planning and independent boundary verification fail-closed
/// after SSA function lowering so scalar lowering errors (such as bad primitive
/// arity) surface directly without being masked by pre-lowering ZIR validation.
pub(crate) fn finalize_vec_backends<M: Module>(
    zir: &ZirModule,
    clif: &M,
    bundle: Option<&BackendKernelBundle>,
    strict_zir: bool,
    prep: PreparedVecBackends,
) -> Result<VecBackendSummary, CodegenError> {
    let opt_level = opt_level_from_clif(clif.isa().flags().opt_level());
    let profile = match opt_level {
        OptLevel::Fast => BuildProfile::Fast,
        OptLevel::Speed => BuildProfile::Speed,
    };
    let mut dual_cfg = DualLoweringConfig::new(profile);
    for (fid, fdef) in zir.funcs.iter_enumerated() {
        if fdef.exported {
            dual_cfg.abi_export_funcs.insert(fid);
        }
    }
    if let Some(b) = bundle {
        dual_cfg
            .polymorphic_funcs
            .extend(b.polymorphic_funcs.iter().copied());
    }
    let dual_plan = match plan_and_verify_dual_raw(zir, &dual_cfg) {
        Ok(plan) => Some(plan),
        Err(AbiDualError::InvalidZir(_)) if !strict_zir && bundle.is_none() => None,
        Err(err) => return Err(map_dual_err(err)),
    };

    let (dual_niched_values, dual_witness_funcs, dual_exported_boundaries) = match dual_plan {
        Some(plan) => (
            plan.niched_i64_count
                + plan.niched_ptr_count
                + plan.niched_f64_count
                + plan.unboxed_singleton_count,
            plan.witness_table_func_count,
            dual_cfg.abi_export_funcs.len(),
        ),
        None => (0, 0, 0),
    };

    Ok(VecBackendSummary {
        isa_tier: prep.isa_tier,
        simd_kernels_lowered: prep.simd_kernels_lowered,
        quant_kernels_lowered: prep.quant_kernels_lowered,
        approx_kernels_lowered: prep.approx_kernels_lowered,
        wavefront_certified_thetas: prep.wavefront_certified_thetas,
        wavefront_tiled_2d_kernels: prep.wavefront_tiled_2d_kernels,
        dual_niched_values,
        dual_witness_funcs,
        dual_exported_boundaries,
        par_fork_audit: prep.par_fork_audit,
    })
}

/// Compiles a validated [`SimdKernelPlan`] with fail-closed x86-64 ISA gating.
pub fn compile_gated_simd_kernel(
    plan: &SimdKernelPlan,
    opt: OptLevel,
    requested_tier: X86IsaTier,
    available_mask: u64,
) -> Result<CompiledSimdKernel, CodegenError> {
    let isa = build_gated_x86_isa(opt, false, requested_tier, available_mask)?;
    validate_simd_isa_gate(plan, requested_tier, available_mask)?;
    compile_simd_kernel_jit_with_isa(plan, isa).map_err(map_simd_err)
}

/// Compiles a validated [`QuantKernelPlan`] with fail-closed `SSSE3` / `VNNI`
/// and x86-64 ISA gating.
pub fn compile_gated_quant_kernel(
    plan: &QuantKernelPlan,
    opt: OptLevel,
    requested_tier: X86IsaTier,
    available_mask: u64,
) -> Result<CompiledQuantKernel, CodegenError> {
    let isa = build_gated_x86_isa(opt, false, requested_tier, available_mask)?;
    validate_quant_isa_gate(plan.op, available_mask)?;
    compile_quant_kernel_jit_with_isa(plan, isa).map_err(map_quant_err)
}

/// Compiles a validated [`ApproxMathPlan`] with fail-closed `@cryptosafe`
/// rejection and x86-64 ISA gating.
pub fn compile_gated_approx_kernel(
    plan: &ApproxMathPlan,
    opt: OptLevel,
    requested_tier: X86IsaTier,
    available_mask: u64,
    in_cryptosafe: bool,
) -> Result<CompiledApproxKernel, CodegenError> {
    let isa = build_gated_x86_isa(opt, false, requested_tier, available_mask)?;
    if in_cryptosafe || plan.is_cryptosafe {
        let is_float = match &plan.op {
            ApproxMathOp::RemezPoly { .. }
            | ApproxMathOp::PwlLut { .. }
            | ApproxMathOp::NewtonRefine { .. } => true,
            ApproxMathOp::Bilinear { kind, .. } => kind.float_kind().is_some(),
        };
        if is_float {
            return Err(CodegenError::Backend(format!(
                "@cryptosafe forbids @approx float kernel `{}`",
                plan.symbol
            )));
        }
    }
    compile_approx_kernel_jit_with_isa(plan, isa).map_err(map_approx_err)
}

/// Verified Dual-Strategy lowering & CLIF artifact report returned by
/// [`verify_dual_strategy_and_emit_clif`].
#[derive(Clone, Debug)]
pub struct DualStrategyArtifacts {
    /// Verified `BuildProfile::Speed` monomorphized plan.
    pub speed_plan: DualLoweringPlan,
    /// Verified `BuildProfile::Fast` layout-polymorphic witness-table plan.
    pub witness_plan: DualLoweringPlan,
    /// Verified Cranelift CLIF stubs for layout-polymorphic and boundary adapters.
    pub clif_artifacts: Vec<ClifDualArtifact>,
}

/// Plans and independently verifies BOTH `BuildProfile::Speed` and
/// `BuildProfile::Fast` Dual-Strategy lowering for `zir`, asserts the
/// **One Representation Per Type** invariant, and emits verified Cranelift CLIF
/// stubs for polymorphic witness tables and `ExternalCAbi` niche boundaries.
pub fn verify_dual_strategy_and_emit_clif(
    zir: &ZirModule,
    polymorphic_funcs: &FastHashSet<FuncId>,
    abi_export_funcs: &FastHashSet<FuncId>,
) -> Result<DualStrategyArtifacts, CodegenError> {
    let mut cfg_fast = DualLoweringConfig::new(BuildProfile::Fast);
    let mut cfg_speed = DualLoweringConfig::new(BuildProfile::Speed);
    for cfg in [&mut cfg_fast, &mut cfg_speed] {
        cfg.polymorphic_funcs
            .extend(polymorphic_funcs.iter().copied());
        cfg.abi_export_funcs
            .extend(abi_export_funcs.iter().copied());
    }
    let witness_plan = plan_and_verify_dual(zir, &cfg_fast)?;
    let speed_plan = plan_and_verify_dual(zir, &cfg_speed)?;
    verify_one_repr_per_type(&speed_plan, &witness_plan).map_err(map_dual_err)?;

    let mut clif_artifacts = Vec::new();
    for fp in &witness_plan.func_plans {
        if let (Some(wit), Some(row)) = (fp.param_witnesses.first(), fp.sealed_results.first()) {
            let stub = emit_dual_strategy_stub_clif(
                &format!("zed_dual_f{}", fp.func.0),
                fp.strategy,
                wit,
                row,
            )
            .map_err(map_dual_err)?;
            clif_artifacts.push(stub);
            let bnd =
                emit_niche_boundary_clif(&format!("zed_niche_bnd_f{}", fp.func.0), &row.niche_plan)
                    .map_err(map_dual_err)?;
            clif_artifacts.push(bnd);
        }
    }
    Ok(DualStrategyArtifacts {
        speed_plan,
        witness_plan,
        clif_artifacts,
    })
}

/// Zero-allocation `O(1)` fast-path niche + ABI boundary classifier probe.
#[inline]
#[must_use]
pub fn niche_boundary_fast_check(
    ty: &ZirType,
    dom: Option<&DomainSummary>,
    boundary: AbiBoundaryKind,
    non_nan_proved: bool,
) -> DualNichePlan {
    let ctx = DualNicheContext {
        non_nan_proved,
        sole_singleton_wrapper: false,
        singleton_wrapper_tag: 0,
        boundary,
    };
    classify_dual_niche(ty, dom, ctx)
}

impl JitModule {
    /// Compiles `module` via Cranelift JIT alongside an explicit
    /// [`BackendKernelBundle`] (gating SIMD, quantized SIMD, `@approx` math,
    /// `abi_dual`, and `ParFork` policies fail-closed).
    pub fn compile_with_backends(
        module: &ZirModule,
        rc_plan: &ModuleRcPlan,
        config: JitConfig,
        backends: &BackendKernelBundle,
    ) -> Result<Self, CodegenError> {
        Self::compile_inner(
            module,
            rc_plan,
            config,
            None,
            None,
            Some(backends),
            crate::strategy::ParLowering::default(),
        )
    }

    /// Returns the verified `R7-02b` backend lowering summary for this JIT module.
    #[must_use]
    pub const fn vec_backend_summary(&self) -> VecBackendSummary {
        self.vec_backends
    }
}

#[cfg(test)]
#[path = "ssa_vec_backends_tests.rs"]
mod tests;
