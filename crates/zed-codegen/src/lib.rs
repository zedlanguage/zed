//! SSA Cranelift JIT and AOT ELF code generator for [`ZirGraph`] and [`zed_zir::ZirModule`].
//! Values remain in native Cranelift SSA registers across uses.
pub mod abi_dual;
pub mod abi_map;
/// Vectorized Remez minimax, PWL LUT, Newton-Raphson `@approx` math, and bilinear kernels.
pub mod approx_math;
mod atom_table;
pub mod c_abi;
pub mod closure_gen;
mod closure_gen_entry;
pub mod code_inspect;
pub mod coll_ops;
pub mod dwarf5;
mod dwarf5_read;
pub mod ffi_call;
pub mod ffi_export;
pub mod gpu;
pub mod intrinsics;
mod intrinsics_emit;
pub mod jit;
mod jit_config;
pub mod join_ops;
mod keypath_ops;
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
/// Universal PE (`TargetSpec`) hardware lowering & bit-exact software fallback for full GPU/CPU FP and sub-byte int types.
pub mod low_float_emit;
pub mod match_gen;
mod match_plan;
mod math_fast;
pub mod mlir;
pub mod obj_emit;
mod obj_emit_main;
pub mod opt_summary;
pub mod par_fork;
pub mod pmu_ops;
mod proof_fold;
mod proof_niche_pair;
pub mod proof_opts;
mod proof_opts_bce;
mod proof_taint;
/// Native Cranelift CPU SIMD lowering for `i1` XNOR-popcnt, `t1_58`/`i2`/`i4` dynamic shuffle LUTs, `i8` VNNI/SDOT, and `Fixed(m, n)`.
pub mod quant_simd;
#[cfg(test)]
mod r10_sweep_cov_tests;
mod root_i64;
pub mod rt_archive;
mod rt_archive_abi;
mod rt_archive_prune;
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
pub mod rt_linalg;
mod rt_linalg_buf;
pub mod rt_low_float;
#[cfg(test)]
mod rt_oom_tests;
pub mod rt_owned;
pub mod rt_pair;
mod rt_pair_shims;
pub mod rt_par_fold;
#[cfg(test)]
mod rt_record_tests;
pub mod rt_remap;
pub mod rt_remap_nested;
#[cfg(test)]
mod rt_remap_tests;
pub mod rt_restitute;
#[cfg(test)]
mod rt_restitute_tests;
pub mod rt_shims;
pub mod rt_str;
pub mod rt_symbols;
pub(crate) mod rt_type_test;
mod rt_type_test_ops;
#[cfg(test)]
mod rt_unit_tests;
/// Multi-value unboxed Cranelift return scalarization for 2-tuples and 2-field structs (`Wave O12`).
pub mod scalar_ret;
pub(crate) mod scalar_ret_lower;
/// Native Cranelift SIMD, EVL/masked-tail, 3-region stencil, `FastDiv`, and bounds lowering (`R7-02b/simd-vec`).
pub mod simd;
mod ssa_bytes_fast;
mod ssa_coll;
mod ssa_coll_pair;
pub mod ssa_ctrl;
mod ssa_ctrl_branch;
pub mod ssa_dbsp;
mod ssa_entry;
mod ssa_f64_conv;
mod ssa_fast_div;
mod ssa_flat_else;
mod ssa_flat_field_load;
mod ssa_flat_header_licm;
mod ssa_flat_licm;
mod ssa_flat_map;
mod ssa_flat_mut;
mod ssa_flat_vec;
#[cfg(test)]
mod ssa_flat_vec_tests;
pub mod ssa_gen;
mod ssa_loop_prealloc;
/// Native Cranelift SIMD (`I64X2` / `I32X4`) and `HeartbeatScheduler` parallel
/// nested-loop codegen (`Wave O23`).
pub mod ssa_loop_vec_par;
mod ssa_loop_vec_par_ir;
pub mod ssa_lower;
mod ssa_lower_ext;
mod ssa_lower_frame;
mod ssa_lower_fuel;
mod ssa_lower_types;
pub mod ssa_memo;
mod ssa_niche_pair;
#[cfg(test)]
mod ssa_o10_tests;
#[cfg(test)]
mod ssa_o17_tests;
#[cfg(test)]
mod ssa_o17_tests_b;
mod ssa_par_fold;
pub mod ssa_par_fork;
mod ssa_persist_store;
mod ssa_ports;
pub mod ssa_prim;
mod ssa_prim_boxed;
mod ssa_prim_domain;
mod ssa_prim_euclid;
mod ssa_prim_f64;
mod ssa_prim_small_int;
pub mod ssa_range_opt;
#[cfg(test)]
mod ssa_range_opt_p4_tests;
pub mod ssa_reactive;
pub mod ssa_resource;
mod ssa_restitute;
mod ssa_restitute_ops;
pub mod ssa_rpc_split;
mod ssa_rt_compile;
mod ssa_select_opt;
pub mod ssa_share;
mod ssa_slp;
mod ssa_small_inline;
mod ssa_stack_fast;
mod ssa_str_fast;
mod ssa_user_grammar;
pub mod ssa_vec_backends;
mod str_ops;
pub mod strategy;
pub mod tail_call;
mod tail_lower;
pub mod wasm;
#[cfg(test)]
mod wave1b_cov_tests;
#[cfg(test)]
mod wave_o3a_cov_tests;
#[cfg(test)]
mod wave_o3a_cov_tests_b;
#[cfg(test)]
mod wave_o3a_cov_tests_c;
#[cfg(test)]
mod wave_o3a_cov_tests_d;
/// `d`-D tiled integer-affine wavefront dispatch and Cranelift SIMD strip kernels (`Wave O22B`).
pub mod wavefront_affine;
mod wavefront_affine_ir;
pub mod wavefront_tiled;
mod wavefront_tiled_ir;

pub use abi_map::{AtomTable, SsaVal, ValRepr};
pub use code_inspect::{
    EmitKind, FuncCodegenInfo, InspectConfig, inspect_function_codegen, inspect_module_codegen,
};
use cranelift_codegen::isa::OwnedTargetIsa;
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::default_libcall_names;
use cranelift_object::{ObjectBuilder, ObjectModule};
pub use dwarf5::{DecodedLineEntry, DwarfSummary, inspect_dwarf5_lines};
pub use jit::{JitArg, JitConfig, JitModule};
pub use lld_link::{
    LinkConfig, LinkedBinary, link_executable, link_executable_with_cache,
    link_executable_with_native_libs, link_executable_with_native_libs_policy,
};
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
    ExitReclaimPolicy, check_standalone_elf, decode_port_caps, emit_module_object,
    emit_module_object_with_backends, emit_module_object_with_exit_reclaim,
    emit_module_object_with_fuel, emit_module_object_with_fuel_and_exit_reclaim,
    emit_module_object_with_share_roots, encode_port_caps, find_disallowed_symbols,
    inspect_elf_summary, list_elf_symbols,
};
pub use opt_summary::{FuncOptSummary, summarize_func_opt_stats};
pub use par_fork::{
    ParForkTargetDecision, validate_module_par_fork_policy, validate_speculative_select_for_target,
};
pub use pmu_ops::PmuRtSymbols;
pub use proof_opts::{ConstScalar, ModuleOptPlan, NodeOptInfo, OptStats, analyze_module_opts};
pub use rt_archive::{
    RuntimeArchive, RuntimeArchiveCache, RuntimeArchiveConfig, archive_cache_key,
    ensure_runtime_archive,
};
pub use rt_archive_src::ARCHIVE_RT_MODULES;
pub use ssa_gen::{
    CompiledWavefrontHyperplaneKernel, compile_wavefront_hyperplane_jit,
    emit_wavefront_hyperplane_object, exec_frame_plan_via_cabi, exec_wavefront_hyperplane_jit,
    retention_to_abi_tag_cap,
};
pub use ssa_lower_fuel::{FuelLimits, FuelSccPlan};
pub use ssa_par_fork::ParForkAuditSummary;
pub use ssa_share::{analyze_and_verify_share_plan, derive_share_roots};
use std::path::Path;

pub use ssa_vec_backends::{BackendKernelBundle, VecBackendSummary, X86IsaTier};
pub use tail_call::{FuncTailPlan, analyze_func_tail_calls};
use thiserror::Error;
pub use wavefront_affine::{
    AffineSerialReason, AffineSimdStripKernelSpec, AffineStripCombine, AffineStripElem,
    AffineWavefrontDispatchPlan, AffineWavefrontDispatchPolicy, CompiledAffineStripKernel,
    affine_simd_for_target, compile_affine_wavefront_simd_strip_jit,
    decide_affine_wavefront_dispatch, dump_affine_wavefront_simd_clif,
    emit_affine_wavefront_simd_object,
};
pub use wavefront_tiled::{
    CertifiedWavefront2DTheta, CompiledWavefrontTiled2DKernel, SerialFallbackReason,
    WavefrontDispatchDecision, WavefrontDispatchPolicy, WavefrontEditEnv, WavefrontTiled2DPlan,
    compile_wavefront_tiled_2d_jit, decide_skew_2d_dispatch, decide_wavefront_2d_dispatch,
    detect_certified_wavefront_2d_thetas, dump_wavefront_tiled_2d_clif,
    emit_wavefront_tiled_2d_object, exec_wavefront_tiled_edit_jit,
    lower_wavefront_tiled_2d_into_module,
};
use zed_intern::SymId;
use zed_zir::{FuncId, RcPlanError, ZirGraph, ZirOp};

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
    intrinsics::build_native_host_isa(opt, false)
}
pub(crate) fn host_isa_pic(opt: OptLevel) -> Result<OwnedTargetIsa, CodegenError> {
    intrinsics::build_native_host_isa(opt, true)
}

/// Compiles a pure `i64` [`ZirGraph`] with Cranelift JIT and executes `zed_root`,
/// returning `Err(CodegenError::Runtime(_))` on signed `i64` arithmetic overflow.
pub fn eval_i64_jit(graph: &ZirGraph, opt: OptLevel) -> Result<i64, CodegenError> {
    let isa = host_isa(opt)?;
    let builder = JITBuilder::with_isa(isa, default_libcall_names());
    let mut module = JITModule::new(builder);
    let func_id = root_i64::lower_root_i64(&mut module, graph, true)?;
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
    let _func_id = root_i64::lower_root_i64(&mut module, graph, false)?;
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

/// Invokes a finalized JIT kernel entrypoint under the uniform 6-register C-ABI signature.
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
        reason = "Cranelift JIT returns a finalized function pointer"
    )]
    // SAFETY: `kernel` owns a live `JITModule` lowered via `init_simd_sig` / `init_quant_sig`
    // with validated op variant, slice lengths, and non-aliasing caller buffers.
    unsafe {
        let entry: extern "C" fn(*const u8, *const u8, *mut u8, *mut u8, i64, i64) -> i64 =
            std::mem::transmute(kernel.entry_ptr());
        entry(in0, in1, out0, out1, arg0, arg1)
    }
}

/// Lifetime-bound finalized 6-register JIT kernel entrypoint address (`Send + Sync`).
#[derive(Clone, Copy)]
pub(crate) struct ValidatedJitAddr6<'a> {
    pub(crate) addr: usize,
    pub(crate) _life: std::marker::PhantomData<&'a ()>,
}

/// Invokes a borrow-checked finalized 6-register JIT kernel across worker threads.
pub(crate) fn invoke_simd_jit_6_addr(
    token: ValidatedJitAddr6<'_>,
    in0: *const u8,
    in1: *const u8,
    out0: *mut u8,
    out1: *mut u8,
    arg0: i64,
    arg1: i64,
) -> i64 {
    #[expect(
        unsafe_code,
        reason = "ValidatedJitAddr6 borrows a finalized JITModule lowered via init_simd_sig"
    )]
    // SAFETY: `token` is bound to a live finalized `JITModule` with 6-register C-ABI signature
    // and caller-validated disjoint slice bounds.
    unsafe {
        let entry: extern "C" fn(*const u8, *const u8, *mut u8, *mut u8, i64, i64) -> i64 =
            std::mem::transmute(token.addr);
        entry(in0, in1, out0, out1, arg0, arg1)
    }
}
