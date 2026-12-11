//! Safe Cranelift `JITModule`, relocatable AOT `ObjectModule`, and CLIF IR
//! dump drivers for validated [`LinalgKernelPlan`]s (`R6-02a/linalg-lower`,
//! `100% #![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::Function;
use cranelift_codegen::isa::TargetFrontendConfig;
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_hash::FastHashSet;

use crate::{CodegenError, OptLevel, backend_err, host_isa, host_isa_pic};

use super::desc::LinalgLowerError;
use super::ir_dense::{
    build_batched_gemm_ir, build_dot_ir, build_gemm_ir, build_gemv_ir, build_outer_ir,
};
use super::ir_dyn::{
    build_cross3_ir, build_cross7_ir, build_dyn_batched_gemm_ir, build_dyn_dot_ir,
    build_dyn_gemm_ir, build_dyn_gemv_ir, build_dyn_outer_ir, build_dyn_structured_matmul_ir,
    build_dyn_structured_matvec_ir,
};
use super::ir_dyn_solve::build_dyn_solve_ir;
use super::ir_structured::{build_structured_matmul_ir, build_structured_matvec_ir};
use super::ir_tiled::build_tiled_gemm_ir;
use super::plan::{LinalgKernelOp, LinalgKernelPlan};
use super::swizzle_ir::{build_swizzle_addr_eval_ir, init_i64_sig};

/// Finalized native Cranelift JIT linalg kernel bundle owned alongside its [`JITModule`].
pub struct CompiledLinalgKernel {
    _jit: JITModule,
    plan: LinalgKernelPlan,
    entry_ptr: *const u8,
}

impl CompiledLinalgKernel {
    /// Returns the validated [`LinalgKernelPlan`] that produced this kernel.
    #[must_use]
    pub const fn plan(&self) -> &LinalgKernelPlan {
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

fn param_count_for_op(op: &LinalgKernelOp) -> usize {
    match op {
        LinalgKernelOp::SwizzleAddrEval { .. } => 2,
        LinalgKernelOp::Gemm { .. }
        | LinalgKernelOp::TiledGemm { .. }
        | LinalgKernelOp::BatchedGemm { .. }
        | LinalgKernelOp::Gemv { .. }
        | LinalgKernelOp::Dot { .. }
        | LinalgKernelOp::Outer { .. }
        | LinalgKernelOp::StructuredMatmul { .. }
        | LinalgKernelOp::StructuredMatvec { .. } => 3,
        LinalgKernelOp::DynGemm
        | LinalgKernelOp::DynBatchedGemm
        | LinalgKernelOp::DynGemv
        | LinalgKernelOp::DynDot
        | LinalgKernelOp::DynOuter
        | LinalgKernelOp::DynStructuredMatmul { .. }
        | LinalgKernelOp::DynStructuredMatvec { .. }
        | LinalgKernelOp::Cross3
        | LinalgKernelOp::Cross7
        | LinalgKernelOp::DynSolve => 4,
    }
}

fn build_op_ir(func: &mut Function, target_cfg: TargetFrontendConfig, op: &LinalgKernelOp) {
    match op {
        LinalgKernelOp::Gemm { a, b, c } => build_gemm_ir(func, target_cfg, *a, *b, *c),
        LinalgKernelOp::TiledGemm(spec) => {
            build_tiled_gemm_ir(
                func, target_cfg, &spec.a, &spec.b, &spec.c, spec.tile, spec.elem,
            );
        }
        LinalgKernelOp::BatchedGemm { a, b, c } => {
            build_batched_gemm_ir(func, target_cfg, *a, *b, *c);
        }
        LinalgKernelOp::Gemv { a, x, y } => build_gemv_ir(func, target_cfg, *a, *x, *y),
        LinalgKernelOp::Dot { u, v } => build_dot_ir(func, target_cfg, *u, *v),
        LinalgKernelOp::Outer { u, v, out } => build_outer_ir(func, target_cfg, *u, *v, *out),
        LinalgKernelOp::StructuredMatmul { kind, a, b, c } => {
            build_structured_matmul_ir(func, target_cfg, *kind, *a, *b, *c);
        }
        LinalgKernelOp::StructuredMatvec { kind, a, x, y } => {
            build_structured_matvec_ir(func, target_cfg, *kind, *a, *x, *y);
        }
        LinalgKernelOp::SwizzleAddrEval { layout } => {
            build_swizzle_addr_eval_ir(func, target_cfg, layout);
        }
        LinalgKernelOp::DynGemm => build_dyn_gemm_ir(func, target_cfg),
        LinalgKernelOp::DynBatchedGemm => build_dyn_batched_gemm_ir(func, target_cfg),
        LinalgKernelOp::DynGemv => build_dyn_gemv_ir(func, target_cfg),
        LinalgKernelOp::DynDot => build_dyn_dot_ir(func, target_cfg),
        LinalgKernelOp::DynOuter => build_dyn_outer_ir(func, target_cfg),
        LinalgKernelOp::DynStructuredMatmul { kind } => {
            build_dyn_structured_matmul_ir(func, target_cfg, *kind);
        }
        LinalgKernelOp::DynStructuredMatvec { kind } => {
            build_dyn_structured_matvec_ir(func, target_cfg, *kind);
        }
        LinalgKernelOp::Cross3 => build_cross3_ir(func, target_cfg),
        LinalgKernelOp::Cross7 => build_cross7_ir(func, target_cfg),
        LinalgKernelOp::DynSolve => build_dyn_solve_ir(func, target_cfg),
    }
}

/// Declares and defines a validated [`LinalgKernelPlan`] inside any Cranelift [`Module`]
/// (`JITModule` or `ObjectModule`) with `Linkage::Export`.
pub fn lower_linalg_plan_into_module<M: Module>(
    module: &mut M,
    plan: &LinalgKernelPlan,
) -> Result<ClifFuncId, LinalgLowerError> {
    lower_linalg_plan_with_linkage(module, plan, Linkage::Export)
}

/// Declares and defines a validated [`LinalgKernelPlan`] inside `module` with explicit [`Linkage`].
pub(crate) fn lower_linalg_plan_with_linkage<M: Module>(
    module: &mut M,
    plan: &LinalgKernelPlan,
    linkage: Linkage,
) -> Result<ClifFuncId, LinalgLowerError> {
    plan.validate()?;
    let mut sig = module.make_signature();
    init_i64_sig(&mut sig, param_count_for_op(&plan.op));
    let fid = module
        .declare_function(&plan.symbol, linkage, &sig)
        .map_err(CodegenError::from)?;
    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    build_op_ir(&mut ctx.func, module.target_config(), &plan.op);
    module
        .define_function(fid, &mut ctx)
        .map_err(CodegenError::from)?;
    module.clear_context(&mut ctx);
    Ok(fid)
}

/// Compiles a validated [`LinalgKernelPlan`] into finalized native host machine code
/// via Cranelift [`JITModule`].
pub fn compile_linalg_kernel_jit(
    plan: &LinalgKernelPlan,
    opt: OptLevel,
) -> Result<CompiledLinalgKernel, LinalgLowerError> {
    let isa = host_isa(opt)?;
    let builder = JITBuilder::with_isa(isa, default_libcall_names());
    let mut jit = JITModule::new(builder);
    let fid = lower_linalg_plan_into_module(&mut jit, plan)?;
    jit.finalize_definitions().map_err(CodegenError::from)?;
    let entry_ptr = jit.get_finalized_function(fid);
    Ok(CompiledLinalgKernel {
        _jit: jit,
        plan: plan.clone(),
        entry_ptr,
    })
}

/// Emits a relocatable PIC ELF `.o` object file containing the lowered native
/// Cranelift linalg kernel for `plan`.
pub fn emit_linalg_kernel_object(
    plan: &LinalgKernelPlan,
    opt: OptLevel,
) -> Result<Vec<u8>, LinalgLowerError> {
    emit_linalg_bundle_object(std::slice::from_ref(plan), opt)
}

/// Emits a single relocatable PIC ELF `.o` object file containing all validated
/// linalg kernels in `plans` (rejecting empty bundles and duplicate symbols).
pub fn emit_linalg_bundle_object(
    plans: &[LinalgKernelPlan],
    opt: OptLevel,
) -> Result<Vec<u8>, LinalgLowerError> {
    if plans.is_empty() {
        return Err(LinalgLowerError::InvalidSymbol {
            reason: "kernel bundle must contain at least one plan".to_owned(),
        });
    }
    let mut seen: FastHashSet<&str> = FastHashSet::default();
    for p in plans {
        if !seen.insert(p.symbol.as_str()) {
            return Err(LinalgLowerError::InvalidSymbol {
                reason: format!("duplicate kernel symbol `{}` in bundle", p.symbol),
            });
        }
    }
    let isa = host_isa_pic(opt)?;
    let builder = ObjectBuilder::new(isa, "zed_linalg_bundle", default_libcall_names())
        .map_err(CodegenError::from)?;
    let mut obj = ObjectModule::new(builder);
    for p in plans {
        let _ = lower_linalg_plan_into_module(&mut obj, p)?;
    }
    obj.finish()
        .emit()
        .map_err(backend_err)
        .map_err(LinalgLowerError::from)
}

/// Builds and formats the exact Cranelift CLIF SSA IR emitted for `plan`.
pub fn dump_linalg_kernel_clif(plan: &LinalgKernelPlan) -> Result<String, LinalgLowerError> {
    plan.validate()?;
    let isa = host_isa(OptLevel::Speed)?;
    let mut func = Function::new();
    init_i64_sig(&mut func.signature, param_count_for_op(&plan.op));
    build_op_ir(&mut func, isa.frontend_config(), &plan.op);
    Ok(format!("; {}\n{}\n", plan.symbol, func.display()))
}
