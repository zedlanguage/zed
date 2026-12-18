//! Safe Cranelift `JITModule`, relocatable AOT `ObjectModule`, and read-only
//! CLIF + `vcode` inspection drivers for validated [`SimdKernelPlan`]s
//! (`R7-02b/simd-vec`, `100% #![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::Function;
use cranelift_codegen::isa::{OwnedTargetIsa, TargetFrontendConfig};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};

use crate::{CodegenError, OptLevel, backend_err, host_isa, host_isa_pic};

use super::ir_fastdiv_bounds::{
    build_fastdiv_loop_ir, build_slp_packed_ir, build_unsigned_bounds_read_ir,
};
use super::ir_reduce_evl::fast::{
    build_dot_product_ir, build_reduce_sum_fast_ir, build_reduce_xor_int_ir,
};
use super::ir_reduce_evl::{build_canonical_tree_reduce_ir, build_masked_evl_ir};
use super::ir_vec::{build_axpy_ir, build_map_affine_ir, build_stencil_1d_ir, init_simd_sig};
use super::plan::{SimdCodegenInspection, SimdKernelPlan};
use super::types::{SimdKernelOp, SimdLowerError};

fn build_simd_op_ir(func: &mut Function, target_cfg: TargetFrontendConfig, op: SimdKernelOp) {
    match op {
        SimdKernelOp::MapAffine {
            elem,
            scale_bits,
            bias_bits,
            ..
        } => build_map_affine_ir(func, target_cfg, elem, scale_bits, bias_bits),
        SimdKernelOp::Axpy { elem, .. } => build_axpy_ir(func, target_cfg, elem),
        SimdKernelOp::Stencil1D3Pt {
            elem,
            w_left_bits,
            w_center_bits,
            w_right_bits,
            ..
        } => build_stencil_1d_ir(
            func,
            target_cfg,
            elem,
            w_left_bits,
            w_center_bits,
            w_right_bits,
        ),
        SimdKernelOp::CanonicalTreeReduceSum { elem } => {
            build_canonical_tree_reduce_ir(func, target_cfg, elem);
        }
        SimdKernelOp::SlpPackedBinOp { elem, op, lanes } => {
            build_slp_packed_ir(func, target_cfg, elem, op, lanes);
        }
        SimdKernelOp::MaskedEvlCopyScale { elem, scale_bits } => {
            build_masked_evl_ir(func, target_cfg, elem, scale_bits);
        }
        SimdKernelOp::FastDivLoop { params } => build_fastdiv_loop_ir(func, target_cfg, params),
        SimdKernelOp::UnsignedBoundsRead { elem_is_i64 } => {
            build_unsigned_bounds_read_ir(func, target_cfg, elem_is_i64);
        }
        SimdKernelOp::DotProduct { elem } => build_dot_product_ir(func, target_cfg, elem),
        SimdKernelOp::ReduceSumFast { elem } => build_reduce_sum_fast_ir(func, target_cfg, elem),
        SimdKernelOp::ReduceXorInt { elem_is_i64 } => {
            build_reduce_xor_int_ir(func, target_cfg, elem_is_i64);
        }
    }
}

struct LoweredSimdMeta {
    fid: ClifFuncId,
    clif: String,
    vcode: String,
    code_bytes: usize,
}

fn new_simd_object_module_with_isa(
    isa: OwnedTargetIsa,
    unit: &str,
) -> Result<ObjectModule, SimdLowerError> {
    let builder =
        ObjectBuilder::new(isa, unit, default_libcall_names()).map_err(CodegenError::from)?;
    Ok(ObjectModule::new(builder))
}

fn define_simd_plan<M: Module>(
    module: &mut M,
    plan: &SimdKernelPlan,
    disasm: bool,
) -> Result<LoweredSimdMeta, SimdLowerError> {
    plan.validate()?;
    let target_cfg = module.target_config();
    let mut sig = module.make_signature();
    init_simd_sig(&mut sig, target_cfg.pointer_type());
    let fid = module
        .declare_function(&plan.symbol, Linkage::Export, &sig)
        .map_err(CodegenError::from)?;
    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    build_simd_op_ir(&mut ctx.func, target_cfg, plan.op);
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
    Ok(LoweredSimdMeta {
        fid,
        clif,
        vcode,
        code_bytes,
    })
}

/// Declares and defines a validated [`SimdKernelPlan`] inside any Cranelift [`Module`].
pub fn lower_simd_plan_into_module<M: Module>(
    module: &mut M,
    plan: &SimdKernelPlan,
) -> Result<ClifFuncId, SimdLowerError> {
    Ok(define_simd_plan(module, plan, false)?.fid)
}

/// Finalized native Cranelift JIT SIMD/transform kernel owned alongside its [`JITModule`].
pub struct CompiledSimdKernel {
    _jit: JITModule,
    plan: SimdKernelPlan,
    entry_ptr: *const u8,
}

impl CompiledSimdKernel {
    /// Returns the validated [`SimdKernelPlan`] that produced this kernel.
    #[must_use]
    pub const fn plan(&self) -> &SimdKernelPlan {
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

/// Compiles a validated [`SimdKernelPlan`] into finalized native machine code
/// using an explicit Cranelift [`OwnedTargetIsa`] (e.g., baseline SSE2-only `x86_64`).
pub fn compile_simd_kernel_jit_with_isa(
    plan: &SimdKernelPlan,
    isa: OwnedTargetIsa,
) -> Result<CompiledSimdKernel, SimdLowerError> {
    let builder = JITBuilder::with_isa(isa, default_libcall_names());
    let mut jit = JITModule::new(builder);
    let fid = lower_simd_plan_into_module(&mut jit, plan)?;
    jit.finalize_definitions().map_err(CodegenError::from)?;
    let entry_ptr = jit.get_finalized_function(fid);
    Ok(CompiledSimdKernel {
        _jit: jit,
        plan: plan.clone(),
        entry_ptr,
    })
}

/// Compiles a validated [`SimdKernelPlan`] into finalized native host machine code
/// via Cranelift [`JITModule`].
pub fn compile_simd_kernel_jit(
    plan: &SimdKernelPlan,
    opt: OptLevel,
) -> Result<CompiledSimdKernel, SimdLowerError> {
    compile_simd_kernel_jit_with_isa(plan, host_isa(opt)?)
}

/// Emits a relocatable PIC ELF `.o` object file containing the lowered native
/// Cranelift SIMD kernel for `plan`.
pub fn emit_simd_kernel_object(
    plan: &SimdKernelPlan,
    opt: OptLevel,
) -> Result<Vec<u8>, SimdLowerError> {
    let mut obj = new_simd_object_module_with_isa(host_isa_pic(opt)?, "zed_simd_unit")?;
    let _ = lower_simd_plan_into_module(&mut obj, plan)?;
    obj.finish()
        .emit()
        .map_err(backend_err)
        .map_err(SimdLowerError::from)
}

fn contains_hw_div_mnemonic(clif: &str, vcode: &str) -> bool {
    let clif_has = clif.lines().any(|line| {
        let t = line.trim();
        t.contains(" sdiv ")
            || t.contains(" udiv ")
            || t.contains(" srem ")
            || t.contains(" urem ")
            || t.contains("= sdiv.")
            || t.contains("= udiv.")
            || t.contains("= srem.")
            || t.contains("= urem.")
    });
    let vcode_has = vcode.lines().any(|line| {
        line.split_whitespace().any(|raw| {
            let tok = raw.trim_matches(|c: char| !c.is_ascii_alphanumeric());
            matches!(
                tok,
                "idiv"
                    | "idivq"
                    | "idivl"
                    | "idivw"
                    | "idivb"
                    | "div"
                    | "divq"
                    | "divl"
                    | "divw"
                    | "divb"
                    | "sdiv"
                    | "udiv"
            )
        })
    });
    clif_has || vcode_has
}

/// Compiles `plan` on an isolated Cranelift `ObjectModule` with an explicit
/// [`OwnedTargetIsa`] and `vcode` disassembly enabled.
pub fn inspect_simd_kernel_codegen_with_isa(
    plan: &SimdKernelPlan,
    isa: OwnedTargetIsa,
) -> Result<SimdCodegenInspection, SimdLowerError> {
    let mut obj = new_simd_object_module_with_isa(isa, "zed_simd_inspect")?;
    let meta = define_simd_plan(&mut obj, plan, true)?;

    let uses_simd_types = meta.clif.contains("f64x2")
        || meta.clif.contains("f32x4")
        || meta.clif.contains("i64x2")
        || meta.clif.contains("i32x4");
    let has_hw_div_op = contains_hw_div_mnemonic(&meta.clif, &meta.vcode);
    let has_unsigned_bounds_cmp = meta.clif.contains("icmp ult");

    Ok(SimdCodegenInspection {
        symbol: plan.symbol.clone(),
        clif: meta.clif,
        vcode: meta.vcode,
        code_bytes: meta.code_bytes,
        uses_simd_types,
        has_hw_div_op,
        has_unsigned_bounds_cmp,
    })
}

/// Compiles `plan` on an isolated Cranelift `ObjectModule` with `vcode`
/// disassembly enabled and returns deterministic CLIF IR, native `vcode`, code
/// byte count, and structural SIMD / zero-div / unsigned-bounds audit flags.
pub fn inspect_simd_kernel_codegen(
    plan: &SimdKernelPlan,
    opt: OptLevel,
) -> Result<SimdCodegenInspection, SimdLowerError> {
    inspect_simd_kernel_codegen_with_isa(plan, host_isa(opt)?)
}
