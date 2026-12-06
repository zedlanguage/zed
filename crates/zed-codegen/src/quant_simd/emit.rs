//! Safe Cranelift `JITModule`, relocatable AOT `ObjectModule`, and read-only
//! CLIF + `vcode` inspection drivers for validated [`QuantKernelPlan`]s
//! (`R7-02b/quant-lut`, `100% #![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::Function;
use cranelift_codegen::isa::{OwnedTargetIsa, TargetFrontendConfig, TargetIsa};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};

use crate::{CodegenError, JitEntry6, OptLevel, backend_err, host_isa, host_isa_pic};

use super::ir_bits_i8::{build_i8_wide_dot_ir, init_quant_sig};
use super::ir_fixed::build_fixed_simd_binop_ir;
use super::ir_i1::build_i1_xnor_dot_ir;
use super::ir_lut::build_quant_lut_dot_ir;
use super::ir_lut_base3::build_t1_58_dot_ir;
use super::ir_lut_matvec::build_quant_lut_matvec_ir;
use super::plan::{QuantCodegenInspection, QuantKernelPlan};
use super::types::{QuantKernelOp, QuantLowerError};

fn build_quant_op_ir(func: &mut Function, target_cfg: TargetFrontendConfig, op: QuantKernelOp) {
    match op {
        QuantKernelOp::BinaryI1XnorDot => build_i1_xnor_dot_ir(func, target_cfg),
        QuantKernelOp::TernaryT158LutDot { pack } => build_t1_58_dot_ir(func, target_cfg, pack),
        QuantKernelOp::QuantLutDot { format } => build_quant_lut_dot_ir(func, target_cfg, format),
        QuantKernelOp::QuantLutMatvec { .. } => build_quant_lut_matvec_ir(func, target_cfg),
        QuantKernelOp::Int8WideDot { mode, .. } => build_i8_wide_dot_ir(func, target_cfg, mode),
        QuantKernelOp::FixedSimdBinOp {
            format,
            op: bin,
            overflow,
        } => build_fixed_simd_binop_ir(func, target_cfg, format, bin, overflow),
    }
}

fn new_quant_object_module_with_isa(
    isa: OwnedTargetIsa,
    unit: &str,
) -> Result<ObjectModule, QuantLowerError> {
    let builder =
        ObjectBuilder::new(isa, unit, default_libcall_names()).map_err(CodegenError::from)?;
    Ok(ObjectModule::new(builder))
}

/// Declares and defines a validated [`QuantKernelPlan`] inside any Cranelift [`Module`].
pub fn lower_quant_plan_into_module<M: Module>(
    module: &mut M,
    plan: &QuantKernelPlan,
) -> Result<ClifFuncId, QuantLowerError> {
    plan.validate()?;
    let target_cfg = module.target_config();
    let mut sig = module.make_signature();
    init_quant_sig(&mut sig, target_cfg.pointer_type());
    let fid = module
        .declare_function(&plan.symbol, Linkage::Export, &sig)
        .map_err(CodegenError::from)?;
    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    build_quant_op_ir(&mut ctx.func, target_cfg, plan.op);
    module
        .define_function(fid, &mut ctx)
        .map_err(CodegenError::from)?;
    module.clear_context(&mut ctx);
    Ok(fid)
}

/// Finalized native Cranelift JIT quantized/fixed-point SIMD kernel owned alongside its [`JITModule`].
pub struct CompiledQuantKernel {
    _jit: JITModule,
    plan: QuantKernelPlan,
    entry_ptr: *const u8,
}

impl CompiledQuantKernel {
    /// Returns the validated [`QuantKernelPlan`] that produced this kernel.
    #[must_use]
    pub const fn plan(&self) -> &QuantKernelPlan {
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

impl JitEntry6 for CompiledQuantKernel {
    fn entry_ptr(&self) -> *const u8 {
        self.entry_ptr
    }
}

fn verify_jit_isa_for_quant_plan(
    plan: &QuantKernelPlan,
    isa: &dyn TargetIsa,
) -> Result<(), QuantLowerError> {
    if plan.op.requires_pshufb_tbl() && isa.name() == "x64" {
        let has_ssse3 = isa
            .isa_flags()
            .into_iter()
            .any(|v| v.name == "has_ssse3" && v.as_bool() == Some(true));
        if !has_ssse3 {
            return Err(QuantLowerError::TargetBlocker {
                target: plan.target,
                feature: "pshufb_tbl",
                reason: "x86_64 JIT swizzle LUT lowering requires has_ssse3",
            });
        }
    }
    Ok(())
}

/// Compiles a validated [`QuantKernelPlan`] into finalized native machine code
/// using an explicit Cranelift [`OwnedTargetIsa`] (e.g. baseline SSE2 `has_avx = false`,
/// or non-AVX SSSE3 `has_ssse3 = true, has_avx = false` for `PSHUFB` LUT kernels).
pub fn compile_quant_kernel_jit_with_isa(
    plan: &QuantKernelPlan,
    isa: OwnedTargetIsa,
) -> Result<CompiledQuantKernel, QuantLowerError> {
    verify_jit_isa_for_quant_plan(plan, isa.as_ref())?;
    let builder = JITBuilder::with_isa(isa, default_libcall_names());
    let mut jit = JITModule::new(builder);
    let fid = lower_quant_plan_into_module(&mut jit, plan)?;
    jit.finalize_definitions().map_err(CodegenError::from)?;
    let entry_ptr = jit.get_finalized_function(fid);
    Ok(CompiledQuantKernel {
        _jit: jit,
        plan: plan.clone(),
        entry_ptr,
    })
}

/// Compiles a validated [`QuantKernelPlan`] into finalized native host machine code
/// via Cranelift [`JITModule`].
pub fn compile_quant_kernel_jit(
    plan: &QuantKernelPlan,
    opt: OptLevel,
) -> Result<CompiledQuantKernel, QuantLowerError> {
    compile_quant_kernel_jit_with_isa(plan, host_isa(opt)?)
}

/// Emits a relocatable PIC ELF `.o` object file containing the lowered native
/// Cranelift quantized SIMD kernel for `plan`.
pub fn emit_quant_kernel_object(
    plan: &QuantKernelPlan,
    opt: OptLevel,
) -> Result<Vec<u8>, QuantLowerError> {
    let mut obj = new_quant_object_module_with_isa(host_isa_pic(opt)?, "zed_quant_simd_unit")?;
    let _ = lower_quant_plan_into_module(&mut obj, plan)?;
    obj.finish()
        .emit()
        .map_err(backend_err)
        .map_err(QuantLowerError::from)
}

fn contains_fpu_op(clif: &str, vcode: &str) -> bool {
    let clif_fp = clif.lines().any(|line| {
        let t = line.trim();
        t.contains(" fadd")
            || t.contains(" fsub")
            || t.contains(" fmul")
            || t.contains(" fdiv")
            || t.contains(".f32")
            || t.contains(".f64")
    });
    let vcode_fp = vcode.lines().any(|line| {
        let m = line.split_whitespace().next().unwrap_or("");
        matches!(
            m,
            "addss"
                | "addsd"
                | "addps"
                | "addpd"
                | "subss"
                | "subsd"
                | "subps"
                | "subpd"
                | "mulss"
                | "mulsd"
                | "mulps"
                | "mulpd"
                | "divss"
                | "divsd"
                | "divps"
                | "divpd"
                | "cvtsi2ss"
                | "cvtsi2sd"
                | "vaddps"
                | "vaddpd"
                | "vmulps"
                | "vmulpd"
                | "fadd"
                | "fmul"
                | "fsub"
                | "fdiv"
        )
    });
    clif_fp || vcode_fp
}

fn contains_hw_div_op(clif: &str, vcode: &str) -> bool {
    let clif_div = clif.lines().any(|line| {
        let t = line.trim();
        t.contains(" sdiv ") || t.contains(" udiv ") || t.contains(" srem ") || t.contains(" urem ")
    });
    let vcode_div = vcode.lines().any(|line| {
        let m = line.split_whitespace().next().unwrap_or("");
        matches!(
            m,
            "idiv" | "idivq" | "idivl" | "div" | "divq" | "divl" | "sdiv" | "udiv"
        )
    });
    clif_div || vcode_div
}

fn contains_vnni_or_sdot(vcode: &str) -> bool {
    vcode.lines().any(|line| {
        let m = line.split_whitespace().next().unwrap_or("");
        matches!(m, "vpdpbusd" | "sdot" | "usdot")
    })
}

/// Compiles `plan` on an isolated Cranelift `ObjectModule` with an explicit
/// [`OwnedTargetIsa`] and `vcode` disassembly enabled.
pub fn inspect_quant_kernel_codegen_with_isa(
    plan: &QuantKernelPlan,
    isa: OwnedTargetIsa,
) -> Result<QuantCodegenInspection, QuantLowerError> {
    plan.validate()?;
    let mut obj = new_quant_object_module_with_isa(isa, "zed_quant_simd_inspect")?;
    let target_cfg = obj.target_config();
    let mut sig = obj.make_signature();
    init_quant_sig(&mut sig, target_cfg.pointer_type());
    let fid = obj
        .declare_function(&plan.symbol, Linkage::Export, &sig)
        .map_err(CodegenError::from)?;
    let mut ctx = obj.make_context();
    ctx.func.signature = sig;
    build_quant_op_ir(&mut ctx.func, target_cfg, plan.op);
    ctx.set_disasm(true);
    let clif = ctx.func.display().to_string();
    obj.define_function(fid, &mut ctx)
        .map_err(CodegenError::from)?;
    let mut vcode = String::new();
    let mut code_bytes = 0usize;
    if let Some(cc) = ctx.compiled_code() {
        vcode = cc.vcode.clone().unwrap_or_default();
        code_bytes = cc.code_buffer().len();
    }
    obj.clear_context(&mut ctx);

    let uses_simd_types = ["i8x16", "i16x8", "i32x4", "i64x2"]
        .iter()
        .any(|ty| clif.contains(ty));
    let uses_swizzle_lut = clif.contains("swizzle");
    let uses_popcnt = clif.contains("popcnt");
    let has_fpu_op = contains_fpu_op(&clif, &vcode);
    let has_hw_div_op = contains_hw_div_op(&clif, &vcode);
    let has_vnni_or_sdot_vcode = contains_vnni_or_sdot(&vcode);

    Ok(QuantCodegenInspection {
        symbol: plan.symbol.clone(),
        clif,
        vcode,
        code_bytes,
        uses_simd_types,
        uses_swizzle_lut,
        uses_popcnt,
        has_fpu_op,
        has_hw_div_op,
        has_vnni_or_sdot_vcode,
    })
}

/// Compiles `plan` on an isolated Cranelift `ObjectModule` with `vcode`
/// disassembly enabled and returns deterministic CLIF IR, native `vcode`, code
/// byte count, and structural SIMD / swizzle / popcnt / zero-FPU audit flags.
pub fn inspect_quant_kernel_codegen(
    plan: &QuantKernelPlan,
    opt: OptLevel,
) -> Result<QuantCodegenInspection, QuantLowerError> {
    inspect_quant_kernel_codegen_with_isa(plan, host_isa(opt)?)
}
