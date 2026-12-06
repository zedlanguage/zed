//! Safe Cranelift `JITModule`, relocatable AOT `ObjectModule`, and read-only
//! CLIF + `vcode` inspection drivers for validated [`ApproxMathPlan`]s
//! (`R7-02b/approx-math`, `100% #![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::Function;
use cranelift_codegen::isa::{OwnedTargetIsa, TargetFrontendConfig, TargetIsa};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};

use crate::{CodegenError, JitEntry6, OptLevel, backend_err, host_isa, host_isa_pic};

use super::ir_bilinear::build_bilinear_kernel_ir;
use super::ir_common::init_approx_sig;
use super::ir_pwl_newton::{build_newton_refine_ir, build_pwl_lut_ir};
use super::ir_remez::{RemezIrCfg, build_remez_poly_ir};
use super::model::{ApproxCodegenInspection, ApproxMathError, ApproxMathOp, ApproxMathPlan};
use super::plan::check_symbol;
use super::types::{ApproxDomain, NewtonStrategy};

fn isa_supports_vector_fma(isa: &dyn TargetIsa) -> bool {
    let mut has_fma = false;
    let mut has_avx = false;
    for flag in isa.isa_flags() {
        if flag.name == "has_fma" && flag.as_bool() == Some(true) {
            has_fma = true;
        }
        if flag.name == "has_avx" && flag.as_bool() == Some(true) {
            has_avx = true;
        }
    }
    has_fma && has_avx
}

fn build_approx_op_ir(
    func: &mut Function,
    target_cfg: TargetFrontendConfig,
    op: &ApproxMathOp,
    use_fma: bool,
) {
    match op {
        ApproxMathOp::RemezPoly {
            func: math_func,
            float_kind,
            elide_range_reduction,
            coeffs_bits,
            scheme,
            ..
        } => build_remez_poly_ir(
            func,
            target_cfg,
            RemezIrCfg {
                math_func: *math_func,
                float_kind: *float_kind,
                elide_range_reduction: *elide_range_reduction,
                scheme: *scheme,
                use_fma,
            },
            coeffs_bits,
        ),
        ApproxMathOp::PwlLut {
            func: math_func,
            float_kind,
            table,
            ..
        } => build_pwl_lut_ir(func, target_cfg, *math_func, *float_kind, table, use_fma),
        ApproxMathOp::NewtonRefine {
            func: newton_func,
            float_kind,
            strategy,
            ..
        } => build_newton_refine_ir(
            func,
            target_cfg,
            *newton_func,
            *float_kind,
            *strategy,
            use_fma,
        ),
        ApproxMathOp::Bilinear { kind, .. } => build_bilinear_kernel_ir(func, target_cfg, *kind),
    }
}

struct LoweredApproxMeta {
    fid: ClifFuncId,
    clif: String,
    vcode: String,
    code_bytes: usize,
}

fn new_approx_object_module(
    isa: OwnedTargetIsa,
    unit: &str,
) -> Result<ObjectModule, ApproxMathError> {
    let builder =
        ObjectBuilder::new(isa, unit, default_libcall_names()).map_err(CodegenError::from)?;
    Ok(ObjectModule::new(builder))
}

fn validate_plan(plan: &ApproxMathPlan) -> Result<(), ApproxMathError> {
    check_symbol(&plan.symbol)?;
    match &plan.op {
        ApproxMathOp::RemezPoly {
            domain,
            coeffs_bits,
            ..
        } => {
            if plan.is_cryptosafe {
                return Err(ApproxMathError::CryptosafeApproxForbidden);
            }
            let _ = ApproxDomain::new(domain.lo, domain.hi)?;
            if coeffs_bits.is_empty() {
                return Err(ApproxMathError::SliceLengthMismatch {
                    expected: 1,
                    got: 0,
                });
            }
            if !coeffs_bits.iter().all(|&b| f64::from_bits(b).is_finite()) {
                return Err(ApproxMathError::InvalidBudget { value: f64::NAN });
            }
        }
        ApproxMathOp::PwlLut { domain, table, .. } => {
            if plan.is_cryptosafe {
                return Err(ApproxMathError::CryptosafeApproxForbidden);
            }
            let _ = ApproxDomain::new(domain.lo, domain.hi)?;
            if table.segments == 0 || table.segments > 4096 {
                return Err(ApproxMathError::SliceLengthMismatch {
                    expected: 4,
                    got: table.segments as usize,
                });
            }
            let need = (table.segments as usize) * 2;
            if table.entries_f64.len() < need || table.entries_f32.len() < need {
                return Err(ApproxMathError::SliceLengthMismatch {
                    expected: need,
                    got: table.entries_f64.len().min(table.entries_f32.len()),
                });
            }
            let _ = ApproxDomain::new(table.lo, table.hi)?;
            if !table.inv_step.is_finite() {
                return Err(ApproxMathError::InvalidDomain {
                    lo: table.lo,
                    hi: table.hi,
                });
            }
        }
        ApproxMathOp::NewtonRefine { strategy, .. } => {
            if plan.is_cryptosafe {
                return Err(ApproxMathError::CryptosafeApproxForbidden);
            }
            if matches!(strategy, NewtonStrategy::Refined { iterations } if *iterations > 2) {
                return Err(ApproxMathError::InvalidBudget { value: f64::NAN });
            }
        }
        ApproxMathOp::Bilinear {
            kind,
            approx_opt_in,
        } => {
            if kind.float_kind().is_some() {
                if plan.is_cryptosafe {
                    return Err(ApproxMathError::CryptosafeApproxForbidden);
                }
                if !*approx_opt_in {
                    return Err(ApproxMathError::StrictFloatBilinearForbidden { kind: *kind });
                }
            }
        }
    }
    Ok(())
}

fn define_approx_plan<M: Module>(
    module: &mut M,
    plan: &ApproxMathPlan,
    disasm: bool,
) -> Result<LoweredApproxMeta, ApproxMathError> {
    validate_plan(plan)?;
    let target_cfg = module.target_config();
    let use_fma = isa_supports_vector_fma(module.isa());
    let mut sig = module.make_signature();
    init_approx_sig(&mut sig, target_cfg.pointer_type());
    let fid = module
        .declare_function(&plan.symbol, Linkage::Export, &sig)
        .map_err(CodegenError::from)?;
    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    build_approx_op_ir(&mut ctx.func, target_cfg, &plan.op, use_fma);
    let mut clif = String::new();
    if disasm {
        ctx.set_disasm(true);
        clif = ctx.func.display().to_string();
    }
    module
        .define_function(fid, &mut ctx)
        .map_err(CodegenError::from)?;
    let mut vcode = String::new();
    let mut code_bytes = 0usize;
    if disasm && let Some(cc) = ctx.compiled_code() {
        vcode = cc.vcode.clone().unwrap_or_default();
        code_bytes = cc.code_buffer().len();
    }
    module.clear_context(&mut ctx);
    Ok(LoweredApproxMeta {
        fid,
        clif,
        vcode,
        code_bytes,
    })
}

/// Declares and defines a validated [`ApproxMathPlan`] inside any Cranelift [`Module`].
pub fn lower_approx_plan_into_module<M: Module>(
    module: &mut M,
    plan: &ApproxMathPlan,
) -> Result<ClifFuncId, ApproxMathError> {
    Ok(define_approx_plan(module, plan, false)?.fid)
}

/// Finalized native Cranelift JIT `@approx` math or bilinear kernel owned
/// alongside its [`JITModule`] and any PWL LUT storage.
pub struct CompiledApproxKernel {
    _jit: JITModule,
    plan: ApproxMathPlan,
    entry_ptr: *const u8,
}

impl CompiledApproxKernel {
    /// Returns the validated [`ApproxMathPlan`] that produced this kernel.
    #[must_use]
    pub const fn plan(&self) -> &ApproxMathPlan {
        &self.plan
    }

    /// Returns the exported C-ABI symbol name.
    #[must_use]
    pub fn symbol(&self) -> &str {
        &self.plan.symbol
    }

    /// Returns the finalized host machine-code entrypoint pointer (valid while `self` lives).
    #[must_use]
    pub const fn entry_ptr(&self) -> *const u8 {
        self.entry_ptr
    }
}

impl JitEntry6 for CompiledApproxKernel {
    fn entry_ptr(&self) -> *const u8 {
        Self::entry_ptr(self)
    }
}

/// Compiles a validated [`ApproxMathPlan`] into finalized native machine code
/// using an explicit Cranelift [`OwnedTargetIsa`] (e.g., baseline SSE2-only `x86_64`).
pub fn compile_approx_kernel_jit_with_isa(
    plan: &ApproxMathPlan,
    isa: OwnedTargetIsa,
) -> Result<CompiledApproxKernel, ApproxMathError> {
    let builder = JITBuilder::with_isa(isa, default_libcall_names());
    let mut jit = JITModule::new(builder);
    let fid = lower_approx_plan_into_module(&mut jit, plan)?;
    jit.finalize_definitions().map_err(CodegenError::from)?;
    let entry_ptr = jit.get_finalized_function(fid);
    Ok(CompiledApproxKernel {
        _jit: jit,
        plan: plan.clone(),
        entry_ptr,
    })
}

/// Compiles a validated [`ApproxMathPlan`] into finalized native host machine
/// code via Cranelift [`JITModule`].
pub fn compile_approx_kernel_jit(
    plan: &ApproxMathPlan,
    opt: OptLevel,
) -> Result<CompiledApproxKernel, ApproxMathError> {
    compile_approx_kernel_jit_with_isa(plan, host_isa(opt)?)
}

/// Emits a relocatable PIC ELF `.o` object file containing the lowered native
/// Cranelift kernel for `plan`.
pub fn emit_approx_kernel_object(
    plan: &ApproxMathPlan,
    opt: OptLevel,
) -> Result<Vec<u8>, ApproxMathError> {
    let mut obj = new_approx_object_module(host_isa_pic(opt)?, "zed_approx_unit")?;
    let _ = lower_approx_plan_into_module(&mut obj, plan)?;
    obj.finish()
        .emit()
        .map_err(backend_err)
        .map_err(ApproxMathError::from)
}

fn analyze_approx_clif(clif: &str) -> (bool, bool, bool, bool, usize) {
    let uses_simd_types = clif.contains("f64x2") || clif.contains("f32x4");
    let uses_native_fma = clif.lines().any(|l| l.contains(" fma."));
    let mut has_unaligned_vec_mem = false;
    let mut has_trusted_vec_mem = false;
    let mut scalar_mul_count = 0usize;
    for line in clif.lines() {
        let t = line.trim();
        if t.contains("load.f64x2") || t.contains("load.f32x4") {
            has_trusted_vec_mem |= t.contains("trusted") || t.contains("aligned");
            has_unaligned_vec_mem |= t.contains("notrap") && !t.contains("aligned");
        }
        if t.contains("= imul ")
            || t.contains("= imul.")
            || t.contains("= fmul ")
            || t.contains("= fmul.")
        {
            scalar_mul_count += 1;
        }
    }
    (
        uses_simd_types,
        uses_native_fma,
        has_unaligned_vec_mem,
        has_trusted_vec_mem,
        scalar_mul_count,
    )
}

/// Compiles `plan` on an isolated Cranelift `ObjectModule` with an explicit
/// [`OwnedTargetIsa`] and `vcode` disassembly enabled.
pub fn inspect_approx_kernel_codegen_with_isa(
    plan: &ApproxMathPlan,
    isa: OwnedTargetIsa,
) -> Result<ApproxCodegenInspection, ApproxMathError> {
    let mut obj = new_approx_object_module(isa, "zed_approx_inspect")?;
    let meta = define_approx_plan(&mut obj, plan, true)?;
    let (
        uses_simd_types,
        uses_native_fma,
        has_unaligned_vec_mem,
        has_trusted_vec_mem,
        scalar_mul_count,
    ) = analyze_approx_clif(&meta.clif);
    Ok(ApproxCodegenInspection {
        symbol: plan.symbol.clone(),
        clif: meta.clif,
        vcode: meta.vcode,
        code_bytes: meta.code_bytes,
        uses_simd_types,
        uses_native_fma,
        has_unaligned_vec_mem,
        has_trusted_vec_mem,
        scalar_mul_count,
    })
}

/// Compiles `plan` on an isolated Cranelift `ObjectModule` with `vcode`
/// disassembly enabled and returns deterministic CLIF IR, native `vcode`, code
/// byte count, and structural SIMD / FMA / alignment / mul-count audit flags.
pub fn inspect_approx_kernel_codegen(
    plan: &ApproxMathPlan,
    opt: OptLevel,
) -> Result<ApproxCodegenInspection, ApproxMathError> {
    inspect_approx_kernel_codegen_with_isa(plan, host_isa(opt)?)
}
