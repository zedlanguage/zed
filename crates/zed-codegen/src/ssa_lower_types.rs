//! Public output summary returned by [`crate::ssa_lower::lower_module`] and
//! [`crate::ssa_lower::lower_module_aot`].

use zed_ds::DenseMap;
use zed_zir::{FuncId, SharePlan, ShareStats};

use crate::abi_map::ConstBlobPool;
use crate::ssa_entry::{FuncDebugInfo, FuncMeta};

/// Output handles returned by [`crate::ssa_lower::lower_module`] and
/// [`crate::ssa_lower::lower_module_aot`].
pub use crate::ssa_lower_ext::ssa_ump_elide::UmpElisionStats;

/// Output handles returned by [`crate::ssa_lower::lower_module`] and
/// [`crate::ssa_lower::lower_module_aot`].
#[derive(Debug)]
pub struct LoweredModule {
    /// Per-ZIR-function Cranelift specialized and wrapper IDs.
    pub funcs: DenseMap<FuncId, FuncMeta>,
    /// Pinned constant byte buffers referenced by JIT machine code.
    pub blobs: ConstBlobPool,
    /// Per-function DWARF5 source-location records (populated in AOT mode).
    pub debug_funcs: Vec<FuncDebugInfo>,
    /// Count of self-recursive tail calls lowered to zero-frame loop jumps.
    pub tail_calls_lowered: usize,
    /// Count of non-escaping lambdas lowered as zero-alloc stack `FrameCallable`s.
    pub frame_callables_lowered: usize,
    /// Count of scalar `Theta` loop bodies lowered via `loop_gen` fast path.
    pub loop_gen_thetas_lowered: usize,
    /// Count of native Cranelift linalg kernels lowered via `zed-codegen/src/linalg/`.
    pub linalg_kernels_lowered: usize,
    /// Count of functions with unboxed multi-value scalar returns (`Wave O12`).
    pub scalar_returns_lowered: usize,
    /// `true` when the module compiled at least one `NodeKind::Lambda` trampoline.
    pub has_lambdas: bool,
    /// `true` when the module contains at least one `ApplyTarget::Indirect` site.
    pub has_indirect_apply: bool,
    /// Verified static share-analysis plan lowered into atomic/non-atomic RC ops.
    pub share_plan: SharePlan,
    /// Summary counters for `share_plan`.
    pub share_stats: ShareStats,
    /// Summary counters for wired `R7-02b` SIMD/quant/approx/abi_dual/ParFork backends.
    pub vec_backends: crate::ssa_vec_backends::VecBackendSummary,
    /// Count of strict-IEEE 128-bit SIMD SLP packs lowered (`Wave O4-A`).
    pub slp_packs_lowered: usize,
    /// Counters for UMP-1B statically elided Perceus CoW/drop checks.
    pub ump_stats: UmpElisionStats,
}

pub(crate) fn into_lower_inner_out<M: cranelift_module::Module>(
    mctx: crate::ssa_lower::LowerModuleCtx<'_, M>,
    has_lambdas: bool,
    has_indirect_apply: bool,
    vec_backends: crate::ssa_vec_backends::VecBackendSummary,
) -> crate::ssa_lower_frame::LowerInnerOut {
    let (dump, inspect) = (mctx.clif_dump.unwrap_or_default(), mctx.inspect_capture);
    let (share_plan, share_stats) = mctx.share.into_plan_and_stats();
    let lowered = LoweredModule {
        funcs: mctx.funcs,
        blobs: mctx.blobs,
        debug_funcs: mctx.debug_funcs,
        tail_calls_lowered: mctx.tail_calls_lowered,
        frame_callables_lowered: mctx.ext.frame_index.lowered_count,
        loop_gen_thetas_lowered: mctx.loop_gen_thetas_lowered,
        linalg_kernels_lowered: mctx.linalg_kernels_lowered,
        scalar_returns_lowered: mctx.ext.scalar.plan.count(),
        has_lambdas,
        has_indirect_apply,
        share_plan,
        share_stats,
        vec_backends,
        slp_packs_lowered: mctx.slp.packs_lowered,
        ump_stats: mctx.ext.ump.stats,
    };
    (lowered, dump, inspect)
}

pub(crate) fn define_all_module_funcs<M: cranelift_module::Module>(
    mctx: &mut crate::ssa_lower::LowerModuleCtx<'_, M>,
    lambda_list: Vec<crate::closure_gen::LambdaMeta>,
) -> Result<(), crate::CodegenError> {
    let mut fb_ctx = Box::new(cranelift_frontend::FunctionBuilderContext::new());
    let func_metas: Vec<FuncMeta> = mctx.funcs.iter().map(|(_, &m)| m).collect();
    for meta in &func_metas {
        crate::tail_lower::define_top_function(mctx, *meta, &mut fb_ctx)?;
        crate::ssa_entry::define_entry_wrapper(mctx, *meta, &mut fb_ctx)?;
    }
    mctx.ext.clear_func();
    crate::ssa_restitute::define_restitute_funcs(mctx, &func_metas, &mut fb_ctx)?;
    for lmeta in lambda_list {
        mctx.ext.clear_func();
        crate::closure_gen::define_lambda_function(mctx, lmeta, &mut fb_ctx)?;
    }
    crate::ssa_ctrl::ssa_lower_par_bool::define_par_bool_thunks(mctx, &mut fb_ctx)?;
    Ok(())
}
