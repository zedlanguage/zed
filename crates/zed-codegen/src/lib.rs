//! SSA Cranelift JIT and AOT ELF code generator for [`ZirGraph`] and [`zed_zir::ZirModule`].
//!
//! Values remain in native Cranelift SSA registers across uses rather than
//! spilling every intermediate value to a stack slot.
pub mod abi_dual;
pub mod abi_map;
/// Vectorized Remez minimax, PWL LUT, Newton-Raphson `@approx` math, and bilinear kernels (`R7-02b/approx-math`).
pub mod approx_math;
mod atom_table;
pub mod c_abi;
pub mod closure_gen;
pub mod code_inspect;
pub mod coll_ops;
pub mod dwarf5;
mod dwarf5_read;
pub mod ffi_call;
pub mod ffi_export;
pub mod intrinsics;
mod intrinsics_emit;
pub mod jit;
pub mod join_ops;
#[cfg(test)]
mod lib_tests;
pub mod linalg;
pub mod lld_link;
pub mod loop_gen;
mod loop_gen_body;
mod loop_gen_body_extract;
mod loop_gen_body_ssa;
mod loop_gen_emit;
#[cfg(test)]
mod loop_gen_emit_tests;
mod loop_gen_exec;
mod loop_gen_exec_par;
mod loop_gen_ir;
mod loop_gen_ref;
pub mod match_gen;
mod match_plan;
pub mod obj_emit;
mod obj_emit_main;
pub mod opt_summary;
/// Native Cranelift JIT/AOT lowering and `R7-00` policy bridge for `ParFork` and `DagSchedule` (`R7-02b/par-fork-plan`).
pub mod par_fork;
mod proof_fold;
pub mod proof_opts;
mod proof_taint;
/// Native Cranelift CPU SIMD lowering for `i1` XNOR-popcnt, `t1_58`/`i2`/`i4`
/// `PSHUFB`/`VPERMB`/`TBL` dynamic shuffle LUTs, `i8` VNNI/SDOT, and `Fixed(m, n)`.
pub mod quant_simd;
pub mod rt_archive;
mod rt_archive_src;
pub mod rt_arith;
pub mod rt_atoms;
mod rt_atoms_hole;
pub mod rt_cast_str;
pub mod rt_cli;
pub mod rt_cmp;
pub mod rt_coll;
pub mod rt_coll_map;
pub mod rt_coll_seq;
#[cfg(test)]
mod rt_coll_tests;
pub mod rt_discard;
#[cfg(test)]
mod rt_join_edge_tests;
pub mod rt_join_nway;
#[cfg(test)]
mod rt_join_oom_tests;
pub mod rt_join_ops;
pub mod rt_join_scan;
pub mod rt_join_scan_par;
#[cfg(test)]
mod rt_join_scan_par_tests;
pub mod rt_join_scan_par_tuple;
#[cfg(test)]
mod rt_join_scan_tests;
pub mod rt_join_seq;
pub mod rt_join_seq_ops;
pub mod rt_join_seq_slice;
pub mod rt_join_summary;
#[cfg(test)]
mod rt_join_tests;
#[cfg(test)]
mod rt_oom_tests;
pub mod rt_owned;
#[cfg(test)]
mod rt_record_tests;
pub mod rt_remap;
#[cfg(test)]
mod rt_remap_tests;
pub mod rt_restitute;
#[cfg(test)]
mod rt_restitute_tests;
pub mod rt_shims;
pub mod rt_str;
pub mod rt_symbols;
#[cfg(test)]
mod rt_unit_tests;
/// Native Cranelift SIMD, EVL/masked-tail, 3-region stencil, `FastDiv`, and single-branch unsigned bounds lowering (`R7-02b/simd-vec`).
pub mod simd;
mod ssa_coll;
pub mod ssa_ctrl;
mod ssa_ctrl_branch;
mod ssa_entry;
pub mod ssa_lower;
mod ssa_lower_ext;
mod ssa_lower_frame;
mod ssa_lower_fuel;
mod ssa_ports;
pub mod ssa_prim;
mod ssa_restitute;
mod ssa_restitute_ops;
pub mod ssa_share;
mod str_ops;
pub mod strategy;
pub mod tail_call;
mod tail_lower;
pub mod wasm;

use std::path::Path;

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{AbiParam, InstBuilder, MachMemFlags, TrapCode, Value, types};
use cranelift_codegen::isa::OwnedTargetIsa;
use cranelift_codegen::settings::{self, Configurable};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use thiserror::Error;
use zed_intern::SymId;
use zed_zir::{FuncId, RcPlanError, ZirGraph, ZirOp};

pub use abi_map::{AtomTable, SsaVal, ValRepr};
pub use code_inspect::{
    EmitKind, FuncCodegenInfo, InspectConfig, inspect_function_codegen, inspect_module_codegen,
};
pub use dwarf5::{DecodedLineEntry, DwarfSummary, inspect_dwarf5_lines};
pub use jit::{JitConfig, JitModule};
pub use lld_link::{LinkConfig, LinkedBinary, link_executable, link_executable_with_cache};
pub use loop_gen::{
    BodyBinOp, BodyInst, BodyUnOp, CompiledLoopKernel, LOOP_BODY_HASH_TAG, LOOP_GEN_HASH_TAG,
    LoopBodyKind, LoopBodyProgram, LoopDependenceSpec, LoopExecPlan, LoopGenError, LoopGenPlan,
    ZirLoopBodyRef, classify_loop_body_exec_plan, classify_loop_exec_plan, compile_loop_kernel_jit,
    compute_loop_body_digest, compute_loop_gen_digest, compute_loop_gen_digest_with_body,
    dump_loop_kernel_clif, emit_loop_kernel_object, eval_direct_ring_body_ref,
    eval_direct_ring_ref, eval_edit_distance_ref, eval_loop_body_ref, eval_parallel_patch_body_ref,
    eval_parallel_patch_ref, eval_stencil_1d_body_ref, eval_stencil_1d_ref, eval_stencil_2d_ref,
    eval_wavefront_2d_body_ref, exec_direct_ring_jit, exec_edit_distance_jit,
    exec_parallel_patch_jit, exec_stencil_1d_jit, exec_stencil_1d_step_in_ring,
    exec_stencil_2d_jit, extract_loop_body,
};
pub use match_gen::{
    SwitchPlanSummary, analyze_module_switch_plans, dump_module_clif,
    dump_module_clif_with_share_roots,
};
pub use obj_emit::{
    AotConfig, AotObject, AotOutputMode, COMPILER_SYMBOL_DENYLIST, ElfSectionSummary,
    check_standalone_elf, decode_port_caps, emit_module_object, emit_module_object_with_fuel,
    emit_module_object_with_share_roots, encode_port_caps, find_disallowed_symbols,
    inspect_elf_summary, list_elf_symbols,
};
pub use opt_summary::{FuncOptSummary, summarize_func_opt_stats};
pub use par_fork::{
    ParForkTargetDecision, validate_module_par_fork_policy, validate_speculative_select_for_target,
};
pub use proof_opts::{ConstScalar, ModuleOptPlan, NodeOptInfo, OptStats, analyze_module_opts};
pub use rt_archive::{
    RuntimeArchive, RuntimeArchiveCache, RuntimeArchiveConfig, archive_cache_key,
    ensure_runtime_archive,
};
pub use rt_archive_src::ARCHIVE_RT_MODULES;
pub use ssa_lower_fuel::{FuelLimits, FuelSccPlan};
pub use ssa_share::{analyze_and_verify_share_plan, derive_share_roots};
pub use tail_call::{FuncTailPlan, analyze_func_tail_calls};

/// Code generation or linking error.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum CodegenError {
    /// Input ZIR graph failed validation.
    #[error("invalid ZIR graph: {0}")]
    InvalidZir(#[from] zed_zir::ZirError),
    /// Input ZIR Perceus RC plan failed balance verification.
    #[error("invalid ZIR RC plan: {0}")]
    InvalidRcPlan(#[from] RcPlanError),
    /// Input ZIR static share-analysis plan failed verification.
    #[error("invalid ZIR share plan: {0}")]
    InvalidSharePlan(#[from] zed_zir::ShareError),
    /// Host target ISA could not be constructed.
    #[error("unsupported host target: {0}")]
    Target(String),
    /// Cranelift lowering or compilation failed.
    #[error("cranelift backend error: {0}")]
    Backend(String),
    /// ZIR graph contains an operation not yet lowered to native i64 code.
    #[error("unsupported ZIR operation in native i64 backend: {0:?}")]
    UnsupportedOp(ZirOp),
    /// Root region has no return node.
    #[error("root ZIR region has no result node")]
    MissingResult,
    /// Module has no designated entry function.
    #[error("ZIR module has no designated entry function")]
    MissingEntry,
    /// Requested top-level function name was not found in the compiled module.
    #[error("compiled module contains no function named {name:?}")]
    MissingFunction {
        /// Missing interned function symbol.
        name: SymId,
    },
    /// Requested [`FuncId`] is out of bounds for the compiled module.
    #[error("invalid ZIR function handle {0}")]
    InvalidFuncId(FuncId),
    /// Caller supplied the wrong number of arguments for a JIT function call.
    #[error("function {func} expected {expected} argument(s), got {got}")]
    ArityMismatch {
        /// Invoked function handle.
        func: FuncId,
        /// Declared formal parameter count.
        expected: usize,
        /// Supplied argument count.
        got: usize,
    },
    /// Runtime heap error while preparing arguments for a JIT call.
    #[error("runtime error during JIT invocation: {0}")]
    Runtime(String),
    /// Filesystem or process I/O error during AOT emission or linking.
    #[error("AOT I/O error: {0}")]
    Io(String),
    /// DWARF5 debug-section emission or parsing error.
    #[error("DWARF5 debug error: {0}")]
    Dwarf(String),
    /// Runtime archive build or native LLD link failure.
    #[error("native link error: {0}")]
    Link(String),
    /// AOT entry shim cannot encode capability grants outside `stdin`/`stdout`/`stderr`/`clock`.
    #[error("AOT cannot encode capability grants beyond stdin/stdout/stderr/clock")]
    UnencodableCaps,
}

impl From<cranelift_module::ModuleError> for CodegenError {
    fn from(err: cranelift_module::ModuleError) -> Self {
        Self::Backend(err.to_string())
    }
}

pub(crate) fn need<T>(opt: Option<T>, what: &'static str) -> Result<T, CodegenError> {
    opt.ok_or_else(|| CodegenError::Backend(what.to_owned()))
}

/// Cranelift optimization level.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OptLevel {
    /// Fast compilation for developer edit-run loops (`opt_level = none`).
    Fast,
    /// Optimized code generation for release and benchmarks (`opt_level = speed`).
    Speed,
}

/// System linker selected for AOT executable linking.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LinkerKind {
    /// LLVM LLD (`-fuse-ld=lld`).
    Lld,
    /// Default system C compiler driver linker (`cc`).
    SystemDriver,
}

impl LinkerKind {
    /// Selects `ld.lld` when available on `PATH`, falling back to the system driver.
    #[must_use]
    pub fn detect() -> Self {
        Self::detect_in_paths(std::env::var_os("PATH").as_deref())
    }

    pub(crate) fn detect_in_paths(paths: Option<&std::ffi::OsStr>) -> Self {
        let has_lld = paths.is_some_and(|p| {
            std::env::split_paths(p).any(|dir| Path::new(&dir).join("ld.lld").is_file())
        });
        if has_lld {
            Self::Lld
        } else {
            Self::SystemDriver
        }
    }
}

pub(crate) fn target_err(err: impl std::fmt::Display) -> CodegenError {
    CodegenError::Target(err.to_string())
}

pub(crate) fn backend_err(err: impl std::fmt::Display) -> CodegenError {
    CodegenError::Backend(err.to_string())
}

pub(crate) fn io_err(err: impl std::fmt::Display) -> CodegenError {
    CodegenError::Io(err.to_string())
}

pub(crate) fn dwarf_err(err: impl std::fmt::Display) -> CodegenError {
    CodegenError::Dwarf(err.to_string())
}

pub(crate) fn link_err(err: impl std::fmt::Display) -> CodegenError {
    CodegenError::Link(err.to_string())
}

pub(crate) fn host_isa(opt: OptLevel) -> Result<OwnedTargetIsa, CodegenError> {
    host_isa_with_pic(opt, false)
}

pub(crate) fn host_isa_pic(opt: OptLevel) -> Result<OwnedTargetIsa, CodegenError> {
    host_isa_with_pic(opt, true)
}

fn host_isa_with_pic(opt: OptLevel, is_pic: bool) -> Result<OwnedTargetIsa, CodegenError> {
    let mut flag_builder = settings::builder();
    let level = match opt {
        OptLevel::Fast => "none",
        OptLevel::Speed => "speed",
    };
    flag_builder.set("opt_level", level).map_err(target_err)?;
    if is_pic {
        flag_builder.set("is_pic", "true").map_err(target_err)?;
    }
    let isa_builder = cranelift_native::builder().map_err(target_err)?;
    isa_builder
        .finish(settings::Flags::new(flag_builder))
        .map_err(target_err)
}

fn checked_i64_binop(
    builder: &mut FunctionBuilder<'_>,
    op: ZirOp,
    a: Value,
    b: Value,
) -> (Value, Value) {
    let aw = builder.ins().sextend(types::I128, a);
    let bw = builder.ins().sextend(types::I128, b);
    let wide = match op {
        ZirOp::AddI64 => builder.ins().iadd(aw, bw),
        ZirOp::SubI64 => builder.ins().isub(aw, bw),
        _ => builder.ins().imul(aw, bw),
    };
    let narrow = builder.ins().ireduce(types::I64, wide);
    let back = builder.ins().sextend(types::I128, narrow);
    let ovf = builder.ins().icmp(IntCC::NotEqual, wide, back);
    (narrow, ovf)
}

fn build_root_i64_body(
    func: &mut cranelift_codegen::ir::Function,
    target_cfg: cranelift_codegen::isa::TargetFrontendConfig,
    root: &zed_zir::ZirRegion,
    result_id: zed_zir::NodeId,
    ovf_out_param: bool,
) -> Result<(), CodegenError> {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = builder.create_block();
    if ovf_out_param {
        builder.append_block_params_for_function_params(entry);
    }
    builder.switch_to_block(entry);
    builder.seal_block(entry);
    let ovf_ptr = ovf_out_param.then(|| builder.block_params(entry)[0]);

    let mut any_ovf = builder.ins().iconst(types::I8, 0);
    let mut values = Vec::with_capacity(root.nodes.len());
    for node in &root.nodes {
        let val = match (node.op, node.inputs.as_slice()) {
            (ZirOp::ConstI64(v), []) => builder.ins().iconst(types::I64, v),
            (ZirOp::ConstBool(b), []) => builder.ins().iconst(types::I64, i64::from(b)),
            (op @ (ZirOp::AddI64 | ZirOp::SubI64 | ZirOp::MulI64), [a, b]) => {
                let (v, ovf) =
                    checked_i64_binop(&mut builder, op, values[a.0 as usize], values[b.0 as usize]);
                any_ovf = builder.ins().bor(any_ovf, ovf);
                v
            }
            (op, _) => return Err(CodegenError::UnsupportedOp(op)),
        };
        values.push(val);
    }

    if let Some(ptr) = ovf_ptr {
        builder
            .ins()
            .store(MachMemFlags::trusted(), any_ovf, ptr, 0);
    } else {
        builder.ins().trapnz(any_ovf, TrapCode::INTEGER_OVERFLOW);
    }
    let ret_val = values[result_id.0 as usize];
    builder.ins().return_(&[ret_val]);
    builder.finalize(target_cfg);
    Ok(())
}

fn init_root_i64_sig(sig: &mut cranelift_codegen::ir::Signature, ovf_out_param: bool) {
    if ovf_out_param {
        sig.params.push(AbiParam::new(types::I64));
    }
    sig.returns.push(AbiParam::new(types::I64));
}

fn lower_root_i64<M: Module>(
    module: &mut M,
    graph: &ZirGraph,
    ovf_out_param: bool,
) -> Result<cranelift_module::FuncId, CodegenError> {
    let root = graph.regions.first().ok_or(CodegenError::MissingResult)?;
    graph.validate()?;
    let result_id = root.result.ok_or(CodegenError::MissingResult)?;

    let mut sig = module.make_signature();
    init_root_i64_sig(&mut sig, ovf_out_param);
    let func_id = module.declare_function("zed_root", Linkage::Export, &sig)?;

    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    build_root_i64_body(
        &mut ctx.func,
        module.target_config(),
        root,
        result_id,
        ovf_out_param,
    )?;
    module.define_function(func_id, &mut ctx)?;
    module.clear_context(&mut ctx);
    Ok(func_id)
}

/// Compiles a pure `i64` [`ZirGraph`] with Cranelift JIT and executes `zed_root`,
/// returning `Err(CodegenError::Runtime(_))` on signed `i64` arithmetic overflow.
pub fn eval_i64_jit(graph: &ZirGraph, opt: OptLevel) -> Result<i64, CodegenError> {
    let isa = host_isa(opt)?;
    let builder = JITBuilder::with_isa(isa, default_libcall_names());
    let mut module = JITModule::new(builder);
    let func_id = lower_root_i64(&mut module, graph, true)?;
    module.finalize_definitions()?;
    let code_ptr = module.get_finalized_function(func_id);
    let mut overflowed: u8 = 0;
    #[expect(
        unsafe_code,
        reason = "Cranelift JIT returns a finalized function pointer with ABI `extern \"C\" fn(*mut u8) -> i64`"
    )]
    // SAFETY: `zed_root` was compiled with signature `(*mut u8) -> i64` in the default
    // host calling convention and finalized above; `module` and `overflowed` remain
    // alive until after the call returns.
    let result = unsafe {
        let entry: extern "C" fn(*mut u8) -> i64 = std::mem::transmute(code_ptr);
        entry(&raw mut overflowed)
    };
    if overflowed != 0 {
        return Err(CodegenError::Runtime(
            "signed i64 arithmetic overflow in eval_i64_jit".to_owned(),
        ));
    }
    Ok(result)
}

/// Compiles a pure `i64` [`ZirGraph`] into an AOT relocatable object file (`.o` bytes).
pub fn emit_object(graph: &ZirGraph, opt: OptLevel) -> Result<Vec<u8>, CodegenError> {
    let isa = host_isa(opt)?;
    let builder = ObjectBuilder::new(isa, "zed_unit", default_libcall_names())?;
    let mut module = ObjectModule::new(builder);
    let _func_id = lower_root_i64(&mut module, graph, false)?;
    module.finish().emit().map_err(backend_err)
}
pub(crate) trait JitEntry6 {
    fn entry_ptr(&self) -> *const u8;
}
impl JitEntry6 for simd::CompiledSimdKernel {
    fn entry_ptr(&self) -> *const u8 {
        simd::CompiledSimdKernel::entry_ptr(self)
    }
}

/// Invokes a finalized JIT kernel entrypoint under the uniform
/// 6-register C-ABI signature `extern "C" fn(*const u8, *const u8, *mut u8, *mut u8, i64, i64) -> i64`.
pub(crate) fn invoke_simd_jit_6(
    kernel: &impl JitEntry6,
    in0: *const u8,
    in1: *const u8,
    out0: *mut u8,
    out1: *mut u8,
    arg0: i64,
    arg1: i64,
) -> i64 {
    #[expect(
        unsafe_code,
        reason = "Cranelift JIT returns a finalized function pointer matching init_simd_sig"
    )]
    // SAFETY: `kernel` owns the live `JITModule` whose entrypoint was lowered via `init_simd_sig` / `init_quant_sig`
    // (`extern "C" fn(*const u8, *const u8, *mut u8, *mut u8, i64, i64) -> i64`); callers in
    // `simd::exec`, `approx_math::exec`, and `quant_simd::exec` validate op variant, slice lengths, and non-aliasing borrows before invoking.
    unsafe {
        let entry: extern "C" fn(*const u8, *const u8, *mut u8, *mut u8, i64, i64) -> i64 =
            std::mem::transmute(kernel.entry_ptr());
        entry(in0, in1, out0, out1, arg0, arg1)
    }
}
