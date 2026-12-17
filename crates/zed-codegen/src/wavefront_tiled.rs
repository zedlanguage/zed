//! Automatic `W7` / `O20` codegen policy, ZIR `ddg_ranks`/`Theta` certified 2D `(1, 1)`
//! hyperplane wavefront detection, dense unboxed `FlatI64` support, and lowering plan descriptors.

pub(crate) mod dispatch;
mod emit;
pub mod extract;
mod extract_body;
mod family_ir;
mod o20_ir;
#[cfg(test)]
mod o20_wavefront_fast_tests;
#[cfg(test)]
mod o3b_cov_tests;
#[cfg(test)]
mod o3b_extract_cov_tests;
#[cfg(test)]
mod o3b_extract_guards_tests;
#[cfg(test)]
mod o3b_extract_guards_tests_b;
#[cfg(test)]
mod o3b_extract_guards_tests_c;
#[cfg(test)]
mod o3b_extract_guards_tests_d;
#[cfg(test)]
mod o3b_extract_guards_tests_e;
pub mod unswitch;

use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_rt::{
    DEFAULT_TILE_COLS, DEFAULT_TILE_ROWS, HyperplaneSchedule, SkewSchedule2D, TileSpec,
    WAVEFRONT_MIN_WORK_QUANTUM, plan_wavefront_hyperplane,
};
use zed_zir::{DdgEdgeRank, NodeId, NodeKind, RegionId, ValueId, ZirModule};

use crate::CodegenError;
use crate::loop_gen_body::LoopBodyProgram;
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_vec_backends::BackendKernelBundle;
use crate::strategy::{TargetKind, target_profile};

pub(crate) use dispatch::{LoweredWavefront2DFamily, emit_theta_entry_or_wf_fast_path};
pub(crate) use emit::lower_wavefront_tiled_2d_family_into_module;
pub use emit::{
    CompiledWavefrontTiled2DKernel, compile_wavefront_tiled_2d_jit,
    compile_wavefront_tiled_2d_jit_ex, dump_wavefront_tiled_2d_clif,
    dump_wavefront_tiled_2d_clif_ex, emit_wavefront_tiled_2d_object,
    emit_wavefront_tiled_2d_object_ex, exec_wavefront_tiled_edit_jit,
    exec_wavefront_tiled_flat_i64_jit, lower_wavefront_tiled_2d_into_module,
};
pub use extract::{ExtractedWavefront2DFamily, SeqInputBinding, extract_wavefront_2d_families};
pub use unswitch::{
    SeqElemKind, Wavefront2DUnswitchPlan, WavefrontTileInputSpec, WavefrontTileRegion,
    classify_tile_region, unswitch_wavefront_2d_interior_body,
};

/// Sequence element representation consumed by compiled 2D tiled wavefront kernels.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum WavefrontElemKind {
    /// Packed `u8` byte sequences (`1` byte per element, zero-extended to `i64`).
    #[default]
    BytesU8,
    /// Dense unboxed `FlatI64` symbol sequences (`8` bytes per `i64` element).
    DenseI64,
}

impl WavefrontElemKind {
    /// Returns the element byte stride (`1` for `BytesU8`, `8` for `DenseI64`).
    #[inline]
    #[must_use]
    pub const fn byte_size(self) -> i64 {
        match self {
            Self::BytesU8 => 1,
            Self::DenseI64 => 8,
        }
    }
}

/// C-ABI environment header passed via `env_ptr` to byte-indexed 2D tiled wavefront kernels.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct WavefrontEditEnv {
    /// Pointer to input byte sequence `a` (length `>= m`).
    pub a_ptr: *const u8,
    /// Pointer to input byte sequence `b` (length `>= n`).
    pub b_ptr: *const u8,
    /// Row stride `n + 1` used when encoding deterministic failing `cell_idx = r * (n + 1) + c`.
    pub cols_stride: usize,
}

/// C-ABI environment header passed via `env_ptr` to dense unboxed `FlatI64` 2D wavefront kernels.
#[repr(C)]
#[derive(Clone, Copy, Debug)]
pub struct WavefrontFlatI64Env {
    /// Pointer to dense unboxed `i64` sequence `a` (length `>= m`).
    pub a_ptr: *const i64,
    /// Pointer to dense unboxed `i64` sequence `b` (length `>= n`).
    pub b_ptr: *const i64,
    /// Row stride `n + 1` used when encoding deterministic failing `cell_idx = r * (n + 1) + c`.
    pub cols_stride: usize,
}

/// Target and threading policy controlling automatic 2D tiled wavefront dispatch.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct WavefrontDispatchPolicy {
    /// Compilation target kind checked against [`target_profile`]'s CPU scheduler capability.
    pub target: TargetKind,
    /// Explicit `--no-threads` / single-core override disabling parallel tiled dispatch.
    pub no_threads: bool,
    /// Tile row height `R` (default `256`).
    pub tile_r: usize,
    /// Tile column width `C` (default `256`).
    pub tile_c: usize,
    /// Minimum grid cell work quantum `m * n` (default `65_536`).
    pub min_work_quantum: usize,
}

impl WavefrontDispatchPolicy {
    /// Constructs the default policy for `target` and `no_threads` (`256 x 256` tiles, `65_536` quantum).
    #[must_use]
    pub const fn for_target(target: TargetKind, no_threads: bool) -> Self {
        Self {
            target,
            no_threads,
            tile_r: DEFAULT_TILE_ROWS,
            tile_c: DEFAULT_TILE_COLS,
            min_work_quantum: WAVEFRONT_MIN_WORK_QUANTUM,
        }
    }

    /// Returns `true` iff `target` supports multi-core CPU threads and `no_threads` is false.
    #[inline]
    #[must_use]
    pub const fn allows_parallel(self) -> bool {
        !self.no_threads && target_profile(self.target).scheduler.allows_cpu_threads()
    }
}

impl Default for WavefrontDispatchPolicy {
    fn default() -> Self {
        Self::for_target(TargetKind::X86_64Avx2, false)
    }
}

/// Explicit reason why a 2D wavefront fell back to inline serial ring-2 execution.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SerialFallbackReason {
    /// Target architecture does not support multi-core CPU thread pools (`Wasm`, `MCU`, `HDL`, `GPU`).
    TargetNoThreads,
    /// Explicit `--no-threads` flag disabled multi-threaded dispatch.
    NoThreadsFlag,
    /// Function is marked `@cryptosafe`, forbidding parallel thread-pool dispatch.
    CryptosafeBarrier,
    /// Schedule is not a certified 2D `(1, 1)` unit anti-diagonal hyperplane.
    NonUnitAntiDiagNormal,
    /// Grid cell volume `m * n` is strictly below `min_work_quantum`.
    SubQuantumDomain,
    /// Configured tile height or width was zero.
    InvalidTileSpec,
}

/// Lowering decision selected for a certified 2D wavefront `Theta` or [`WavefrontTiled2DPlan`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WavefrontDispatchDecision {
    /// Dispatch to `zed_rt_wavefront_tiled_2d_run` with a compiled `R x C` tile callback.
    ParallelTiledAntiDiag {
        /// Selected tile height `R`.
        tile_r: usize,
        /// Selected tile width `C`.
        tile_c: usize,
    },
    /// Emit inline serial single-row / ring-2 loop with zero runtime scheduler dependency.
    InlineSerialRing2 {
        /// Deterministic reason serial fallback was chosen.
        reason: SerialFallbackReason,
    },
}

/// Decides whether a validated [`HyperplaneSchedule`] over an `m x n` grid dispatches
/// to `zed_rt_wavefront_tiled_2d_run` or falls back to inline serial ring-2 execution.
#[must_use]
pub fn decide_wavefront_2d_dispatch(
    schedule: &HyperplaneSchedule,
    m: usize,
    n: usize,
    policy: WavefrontDispatchPolicy,
) -> WavefrontDispatchDecision {
    if policy.no_threads {
        return WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::NoThreadsFlag,
        };
    }
    if !target_profile(policy.target).scheduler.allows_cpu_threads() {
        return WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::TargetNoThreads,
        };
    }
    if schedule.dims() != 2 || schedule.normal() != [1, 1] || schedule.min_wave_step() < 1 {
        return WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::NonUnitAntiDiagNormal,
        };
    }
    if TileSpec::new(policy.tile_r, policy.tile_c).is_err() {
        return WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::InvalidTileSpec,
        };
    }
    let cells = m.checked_mul(n);
    if m == 0 || n == 0 || cells.is_some_and(|c| c < policy.min_work_quantum) {
        return WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::SubQuantumDomain,
        };
    }
    WavefrontDispatchDecision::ParallelTiledAntiDiag {
        tile_r: policy.tile_r,
        tile_c: policy.tile_c,
    }
}

/// Decides tiled parallel vs inline serial dispatch while enforcing `@cryptosafe` isolation.
#[must_use]
pub fn decide_wavefront_2d_dispatch_guarded(
    schedule: &HyperplaneSchedule,
    m: usize,
    n: usize,
    policy: WavefrontDispatchPolicy,
    cryptosafe: bool,
) -> WavefrontDispatchDecision {
    if cryptosafe {
        return WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::CryptosafeBarrier,
        };
    }
    decide_wavefront_2d_dispatch(schedule, m, n, policy)
}

/// Decides tiled parallel vs inline serial dispatch for a 2D [`SkewSchedule2D`].
#[must_use]
pub fn decide_skew_2d_dispatch(
    schedule: SkewSchedule2D,
    m: usize,
    n: usize,
    policy: WavefrontDispatchPolicy,
) -> WavefrontDispatchDecision {
    match schedule.to_hyperplane() {
        Ok(hyp) => decide_wavefront_2d_dispatch(&hyp, m, n, policy),
        Err(_) => WavefrontDispatchDecision::InlineSerialRing2 {
            reason: SerialFallbackReason::NonUnitAntiDiagNormal,
        },
    }
}

/// Certified nested 2-axis `(1, 1)` hyperplane wavefront `Theta` discovered from
/// `ZirModule::ddg_ranks` and `ZirModule::theta_plans`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CertifiedWavefront2DTheta {
    /// Outer `NodeKind::Theta` node ID.
    pub outer_theta: NodeId,
    /// First nested inner `NodeKind::Theta` node ID inside `outer_theta`'s body.
    pub inner_theta: NodeId,
    /// Certified value carrying [`DdgEdgeRank::Tier3Hyperplane`].
    pub target_value: ValueId,
    /// Verified hyperplane schedule ID from `ddg_ranks`.
    pub schedule_id: u32,
    /// Certified 2D anti-diagonal normal (`[1, 1]`).
    pub normal: [i64; 2],
    /// Optional matching `ZirModule::theta_plans` index.
    pub theta_plan_index: Option<usize>,
}

/// Scans `zir` (`ddg_ranks` + nested `NodeKind::Theta` structure + `theta_plans`) in
/// deterministic `O(V + E)` time to locate all certified 2D `(1, 1)` hyperplane
/// wavefront `Theta` nests without modifying `zed-check`.
#[must_use]
pub fn detect_certified_wavefront_2d_thetas(zir: &ZirModule) -> Vec<CertifiedWavefront2DTheta> {
    if zir.ddg_ranks.is_empty() && zir.theta_plans.is_empty() {
        return Vec::new();
    }
    let mut hyp_by_val = zed_hash::FastHashMap::default();
    for entry in &zir.ddg_ranks {
        if let DdgEdgeRank::Tier3Hyperplane { schedule_id } = entry.edge_rank {
            hyp_by_val.insert(entry.value, schedule_id);
        }
    }
    let wf_plan_by_span = index_wavefront_theta_plans(zir);
    if hyp_by_val.is_empty() && wf_plan_by_span.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut theta_ord = 0usize;
    for (nid, node) in zir.nodes.iter_enumerated() {
        let NodeKind::Theta { body } = node.kind else {
            continue;
        };
        let plan_idx = (theta_ord < zir.theta_plans.len()).then_some(theta_ord);
        theta_ord += 1;
        let Some(inner_theta) = find_first_nested_theta(zir, body) else {
            continue;
        };
        if let Some((target_value, schedule_id)) =
            find_hyperplane_rank_for_theta(zir, nid, body, &hyp_by_val)
        {
            out.push(CertifiedWavefront2DTheta {
                outer_theta: nid,
                inner_theta,
                target_value,
                schedule_id,
                normal: [1, 1],
                theta_plan_index: plan_idx,
            });
        } else if let Some(span) = zir.node_span(nid)
            && let Some(&matched_idx) = wf_plan_by_span.get(&span)
            && let Some(&tv) = zir.node_outputs(nid).and_then(<[ValueId]>::first)
        {
            out.push(CertifiedWavefront2DTheta {
                outer_theta: nid,
                inner_theta,
                target_value: tv,
                schedule_id: matched_idx as u32,
                normal: [1, 1],
                theta_plan_index: Some(matched_idx),
            });
        }
    }
    out
}

fn find_first_nested_theta(zir: &ZirModule, root: RegionId) -> Option<NodeId> {
    let mut stack = vec![root];
    let mut seen = zed_hash::FastHashSet::default();
    while let Some(rid) = stack.pop() {
        if !seen.insert(rid) {
            continue;
        }
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = zir.nodes.get(nid) else {
                continue;
            };
            if matches!(node.kind, NodeKind::Theta { .. }) {
                return Some(nid);
            }
            crate::ssa_lower_frame::push_child_regions(zir, node.kind, &mut stack);
        }
    }
    None
}

fn find_hyperplane_rank_for_theta(
    zir: &ZirModule,
    theta_nid: NodeId,
    body: RegionId,
    hyp_by_val: &zed_hash::FastHashMap<ValueId, u32>,
) -> Option<(ValueId, u32)> {
    for &ov in zir.node_outputs(theta_nid).unwrap_or(&[]) {
        if let Some(&sid) = hyp_by_val.get(&ov) {
            return Some((ov, sid));
        }
    }
    let reg = zir.regions.get(body)?;
    for &nid in &reg.nodes {
        for &ov in zir.node_outputs(nid).unwrap_or(&[]) {
            if let Some(&sid) = hyp_by_val.get(&ov) {
                return Some((ov, sid));
            }
        }
    }
    None
}

/// Codegen plan for lowering one certified 2D `(1, 1)` tiled wavefront kernel + auto-dispatch wrapper.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WavefrontTiled2DPlan {
    /// Exported symbol base name (e.g. `"zed_wf_2d_0"`).
    pub symbol: String,
    /// Certified 2D hyperplane schedule (`normal == [1, 1]` enables parallel tiling).
    pub schedule: HyperplaneSchedule,
    /// Optional verified scalar ZIR `Wavefront2D` cell body (7 params); `None` emits Levenshtein.
    pub body: Option<LoopBodyProgram>,
    /// Target & threading dispatch policy.
    pub policy: WavefrontDispatchPolicy,
    /// Optional statically known `(m, n)` domain dims (used for compile-time sub-quantum folding).
    pub static_dims: Option<(usize, usize)>,
}

impl WavefrontTiled2DPlan {
    /// Resolves whether parallel tiled dispatch is emitted for this plan.
    #[must_use]
    pub fn should_emit_parallel_dispatch(&self) -> bool {
        self.should_emit_parallel_dispatch_guarded(false)
    }

    /// Resolves whether parallel tiled dispatch is emitted, enforcing `@cryptosafe` isolation.
    #[must_use]
    pub fn should_emit_parallel_dispatch_guarded(&self, cryptosafe: bool) -> bool {
        let (m, n) = self
            .static_dims
            .unwrap_or((self.policy.min_work_quantum, 1));
        matches!(
            decide_wavefront_2d_dispatch_guarded(&self.schedule, m, n, self.policy, cryptosafe),
            WavefrontDispatchDecision::ParallelTiledAntiDiag { .. }
        )
    }
}

#[cfg(test)]
fn find_theta_plan_wavefront(zir: &ZirModule, theta_nid: NodeId) -> Option<(usize, ValueId)> {
    let span = zir.node_span(theta_nid)?;
    let &idx = index_wavefront_theta_plans(zir).get(&span)?;
    let tv = *zir.node_outputs(theta_nid)?.first()?;
    Some((idx, tv))
}

fn index_wavefront_theta_plans(zir: &ZirModule) -> zed_hash::FastHashMap<zed_span::Span, usize> {
    let mut by_span = zed_hash::FastHashMap::default();
    for (idx, p) in zir.theta_plans.iter().enumerate() {
        let ok = p.wavefront.as_ref().is_some_and(|w| {
            w.normal == [1, 1]
                && !w.dependence_vectors.is_empty()
                && w.dependence_vectors
                    .iter()
                    .all(|d| matches!(d.as_slice(), [1, 0] | [0, 1] | [1, 1]))
        });
        if ok {
            by_span.entry(p.span).or_insert(idx);
        }
    }
    by_span
}

pub(crate) type WavefrontEmitOut = (
    usize,
    usize,
    zed_hash::FastHashMap<NodeId, LoweredWavefront2DFamily>,
);

pub(crate) fn emit_wavefront_tiled_kernels<M: Module>(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    clif: &mut M,
    rt_wf_tiled: Option<ClifFuncId>,
    target: TargetKind,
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
