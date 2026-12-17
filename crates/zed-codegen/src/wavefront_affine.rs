//! Automatic `d`-D tiled integer-affine hyperplane wavefront dispatch policy and native
//! Cranelift SIMD-across-the-wavefront strip kernels (`Wave O22B`).
//!
//! Generalizes 2D `[1, 1]` wavefront dispatch to any `d >= 1` and integer normal `n in Z^d`,
//! and lowers `W`-lane `I64X2`/`I32X4` strip kernels for `zed_rt_wf_affine_nd_run`.

use cranelift_codegen::ir::types;
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_rt::abi_gen_wave::{
    WF_AFFINE_FLAG_NO_THREADS, WF_AFFINE_FLAG_SIMD, WavefrontAffineStripCb, zed_rt_wf_affine_nd_run,
};
use zed_rt::{
    AFFINE_MAX_TILE_CELLS, AffineDispatchMode, AffineExecMode, AffineSimdTarget, AffineTilePlan,
    AffineTilePolicy, AffineWavefrontSpec, CellOutcome, HyperplanePlan, HyperplaneSchedule,
    HyperplaneWorkspace, WAVEFRONT_MIN_WORK_QUANTUM, WavefrontError, solve_simd_step,
};

use crate::abi_map::make_sig;
use crate::strategy::{TargetKind, target_profile};
use crate::wavefront_affine_ir::{
    StripKernelGeom, build_affine_strip_ir, checked_dep_offset, validate_strip_geom,
};
use crate::{CodegenError, OptLevel, backend_err, host_isa, host_isa_pic};

pub use crate::wavefront_affine_ir::{AffineStripCombine, AffineStripElem};

/// Native SIMD strip shape for `target` (AVX2/AVX-512 `i32x8`, NEON/SVE/Wasm `i32x4`).
#[must_use]
pub const fn affine_simd_for_target(target: TargetKind) -> AffineSimdTarget {
    match target {
        TargetKind::X86_64Avx2 | TargetKind::X86_64Avx512 => AffineSimdTarget::AVX2_I32X8,
        TargetKind::Arm64Neon | TargetKind::Arm64Sve | TargetKind::WasmSimd128 => {
            AffineSimdTarget::I32X4
        }
        _ => AffineSimdTarget::SCALAR,
    }
}

/// Target and threading policy controlling automatic `d`-D affine wavefront dispatch.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AffineWavefrontDispatchPolicy {
    /// Compilation target checked against its CPU scheduler capability.
    pub target: TargetKind,
    /// Explicit `--no-threads` / single-core S0 PE override.
    pub no_threads: bool,
    /// Requested workers (`0` resolves `ZED_THREADS` / `ZED_RT_WORKERS` / host cores).
    pub threads: usize,
    /// Minimum volume `V` before parallel tiled dispatch (default `65_536`).
    pub min_work_quantum: usize,
    /// Maximum cells per tile box (default `65_536`).
    pub max_tile_cells: usize,
    /// SIMD strip shape (default [`affine_simd_for_target`]).
    pub simd: AffineSimdTarget,
}

impl AffineWavefrontDispatchPolicy {
    /// Default policy for `target`, `no_threads`, and `threads`.
    #[must_use]
    pub const fn for_target(target: TargetKind, no_threads: bool, threads: usize) -> Self {
        Self {
            target,
            no_threads,
            threads,
            min_work_quantum: WAVEFRONT_MIN_WORK_QUANTUM,
            max_tile_cells: AFFINE_MAX_TILE_CELLS,
            simd: affine_simd_for_target(target),
        }
    }

    /// Returns `self` with parallel work quantum `min_work_quantum`.
    #[must_use]
    pub const fn with_min_work_quantum(mut self, min_work_quantum: usize) -> Self {
        self.min_work_quantum = min_work_quantum;
        self
    }

    /// Returns `true` iff the target supports CPU threads and `no_threads` is false.
    #[must_use]
    pub const fn allows_parallel(self) -> bool {
        !self.no_threads && target_profile(self.target).scheduler.allows_cpu_threads()
    }
}

/// Deterministic reason a `d`-D affine wavefront fell back to serial execution.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AffineSerialReason {
    /// Explicit `--no-threads` flag.
    NoThreadsFlag,
    /// Target has no multi-core CPU thread pool (`Wasm`, `MCU`, `HDL`, `GPU`).
    TargetNoThreads,
    /// Exactly one worker resolved.
    SingleWorker,
    /// Volume `V` strictly below `min_work_quantum`.
    SubQuantumDomain,
    /// No tile wave holds more than one tile (`P_max <= 1`).
    SingleTileWave,
}

/// Exact dispatch plan for one `d`-D integer-affine wavefront.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AffineWavefrontDispatchPlan {
    /// `Serial` or `ParallelTiled`.
    pub mode: AffineDispatchMode,
    /// Why serial execution was chosen (`None` when parallel).
    pub serial_reason: Option<AffineSerialReason>,
    /// Row-major unimodular shear `U` (`U d_k >= 0`).
    pub unimodular_shear: Vec<i64>,
    /// Row-major exact integer inverse `U^{-1}`.
    pub shear_inverse: Vec<i64>,
    /// Skewed tile extents `B`.
    pub tile_extents: Vec<usize>,
    /// SIMD step `v in ker(n)` (`None` when `d == 1`).
    pub simd_step_vec: Option<Vec<i64>>,
    /// Exact linear stride between adjacent lanes (`0` when `d == 1`).
    pub simd_lane_stride: i64,
    /// Strip width `W` (`1` when `d == 1`).
    pub simd_lanes: usize,
    /// Live frontier ring width `L + 1`.
    pub frontier_ring_width: usize,
    /// Maximum tiles on one tile wave.
    pub p_max: usize,
    /// Resolved workers.
    pub workers: usize,
}

/// Decides `Serial` vs `ParallelTiled` dispatch for `dims` under normal `n` and deps `D`.
pub fn decide_affine_wavefront_dispatch(
    dims: &[usize],
    normal: &[i64],
    deps: &[&[i32]],
    policy: &AffineWavefrontDispatchPolicy,
) -> Result<AffineWavefrontDispatchPlan, WavefrontError> {
    let spec = AffineWavefrontSpec::new(dims, normal, deps)?;
    let allowed = policy.allows_parallel();
    let rt = AffineTilePolicy {
        threads: if allowed { policy.threads } else { 1 },
        no_threads: !allowed,
        min_work_quantum: policy.min_work_quantum,
        max_tile_cells: policy.max_tile_cells,
        simd: policy.simd,
        exec: AffineExecMode::SimdStrip,
    };
    let plan = AffineTilePlan::build(&spec, &rt)?;
    let serial_reason = (plan.mode() == AffineDispatchMode::Serial).then(|| {
        if policy.no_threads {
            AffineSerialReason::NoThreadsFlag
        } else if !allowed {
            AffineSerialReason::TargetNoThreads
        } else if plan.workers() <= 1 {
            AffineSerialReason::SingleWorker
        } else if spec.volume() < policy.min_work_quantum {
            AffineSerialReason::SubQuantumDomain
        } else {
            AffineSerialReason::SingleTileWave
        }
    });
    let strip = plan.strip_plan();
    Ok(AffineWavefrontDispatchPlan {
        mode: plan.mode(),
        serial_reason,
        unimodular_shear: plan.skew().matrix().to_vec(),
        shear_inverse: plan.skew().inverse().to_vec(),
        tile_extents: plan.tile_extents().to_vec(),
        simd_step_vec: strip.map(|s| s.step().to_vec()),
        simd_lane_stride: strip.map_or(0, |s| s.linear_stride()),
        simd_lanes: plan.lanes(),
        frontier_ring_width: spec.frontier_ring_width(),
        p_max: plan.p_max(),
        workers: plan.workers(),
    })
}

/// Static description of one native SIMD wavefront strip kernel.
///
/// Cell `p` is `sum_r p_r` when any `p - d_k` leaves the domain, otherwise
/// `combine_k (D(p - d_k) + w_k [+ cost(p) if k == cost_dep])`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AffineSimdStripKernelSpec {
    /// Exported kernel symbol.
    pub symbol: String,
    /// Domain extents (`d >= 2`).
    pub dims: Vec<usize>,
    /// Hyperplane normal `n`.
    pub normal: Vec<i64>,
    /// Dependence vectors `d_k`.
    pub deps: Vec<Vec<i32>>,
    /// Additive weight `w_k` per dependence.
    pub weights: Vec<i64>,
    /// Dependence receiving the per-cell `cost(p)` term (read from `env_ptr`).
    pub cost_dep: Option<usize>,
    /// Min-plus or wrapping-sum combination.
    pub combine: AffineStripCombine,
    /// `I64X2` (`W = 2`) or `I32X4` (`W = 4`, `MinPlus` only).
    pub elem: AffineStripElem,
}

impl AffineSimdStripKernelSpec {
    /// Levenshtein edit distance over `(m + 1) x (n + 1)` (`n = [1, 1]`, `v = [1, -1]`).
    #[must_use]
    pub fn levenshtein(m: usize, n: usize, elem: AffineStripElem) -> Self {
        Self {
            symbol: "zed_wf_affine_lev".to_owned(),
            dims: vec![m + 1, n + 1],
            normal: vec![1, 1],
            deps: vec![vec![1, 0], vec![0, 1], vec![1, 1]],
            weights: vec![1, 1, 0],
            cost_dep: Some(2),
            combine: AffineStripCombine::MinPlus,
            elem,
        }
    }

    /// Validates the shape and derives the compile-time kernel geometry.
    pub(crate) fn geometry(&self) -> Result<StripKernelGeom, CodegenError> {
        let deps: Vec<&[i32]> = self.deps.iter().map(Vec::as_slice).collect();
        let spec =
            AffineWavefrontSpec::new(&self.dims, &self.normal, &deps).map_err(backend_err)?;
        let bad = |why: &str| CodegenError::Backend(format!("affine strip kernel: {why}"));
        if self.weights.len() != self.deps.len() {
            return Err(bad("weights.len() must equal deps.len()"));
        }
        if self.cost_dep.is_some_and(|k| k >= self.deps.len()) {
            return Err(bad("cost_dep out of range"));
        }
        if self.elem == AffineStripElem::I32X4 && self.combine != AffineStripCombine::MinPlus {
            return Err(bad("I32X4 lanes require MinPlus"));
        }
        let step = solve_simd_step(spec.normal(), spec.strides())
            .map_err(backend_err)?
            .ok_or_else(|| bad("SIMD strips need d >= 2"))?;
        validate_strip_geom(&self.dims, &step.step, &self.deps, spec.volume(), self.elem)?;
        let mut offsets = Vec::with_capacity(self.deps.len());
        for dep in &self.deps {
            let Some(off) = checked_dep_offset(&self.dims, dep) else {
                return Err(bad("dependence linear offset overflows i64"));
            };
            offsets.push(off);
        }
        Ok(StripKernelGeom {
            dims: self.dims.clone(),
            step: step.step,
            deps: self.deps.clone(),
            offsets,
            weights: self.weights.clone(),
            cost_dep: self.cost_dep,
            combine: self.combine,
            elem: self.elem,
        })
    }

    /// Scalar reference cell value (bit-exact contract of the SIMD kernel).
    #[must_use]
    pub fn eval_cell_ref(&self, coords: &[usize], flat: usize, grid: &[i64], cost: &[i64]) -> i64 {
        let boundary = self.deps.iter().any(|dep| {
            dep.iter()
                .zip(coords)
                .zip(&self.dims)
                .any(|((&dk, &c), &n)| {
                    let p = i128::from(c as u64) - i128::from(dk);
                    !(0..i128::from(n as u64)).contains(&p)
                })
        });
        if boundary {
            return coords.iter().fold(0i64, |a, &c| a.wrapping_add(c as i64));
        }
        let mut acc: Option<i64> = None;
        for (k, (dep, &w)) in self.deps.iter().zip(&self.weights).enumerate() {
            let nb = checked_dep_offset(&self.dims, dep)
                .and_then(|off| usize::try_from(i128::from(flat as u64) - i128::from(off)).ok())
                .and_then(|idx| grid.get(idx).copied())
                .unwrap_or(0);
            let extra = match self.cost_dep {
                Some(ck) if ck == k => cost.get(flat).copied().unwrap_or(0),
                _ => 0,
            };
            let term = nb.wrapping_add(w).wrapping_add(extra);
            acc = Some(match (acc, self.combine) {
                (None, _) => term,
                (Some(a), AffineStripCombine::MinPlus) => a.min(term),
                (Some(a), AffineStripCombine::SumWrap) => a.wrapping_add(term),
            });
        }
        acc.unwrap_or(0)
    }

    /// Computes the full grid with the independent point-level hyperplane engine.
    pub fn reference_grid(&self, cost: &[i64]) -> Result<Vec<i64>, WavefrontError> {
        let deps: Vec<&[i32]> = self.deps.iter().map(Vec::as_slice).collect();
        let schedule = HyperplaneSchedule::plan(&self.normal, &deps)?;
        let plan = HyperplanePlan::build(&self.dims, &schedule)?;
        let mut grid = vec![0i64; plan.volume()];
        let mut ws = HyperplaneWorkspace::for_plan(&plan);
        plan.execute_coords_with_workspace(None, &mut grid, &mut ws, &|c, f, g| {
            CellOutcome::Ok(self.eval_cell_ref(c, f, g, cost))
        })?;
        Ok(grid)
    }
}

fn define_strip<M: Module>(
    module: &mut M,
    spec: &AffineSimdStripKernelSpec,
    geom: &StripKernelGeom,
    clif_out: Option<&mut String>,
) -> Result<ClifFuncId, CodegenError> {
    let sig = make_sig(module, &[types::I64; 10], &[types::I64]);
    let fid = module.declare_function(&spec.symbol, Linkage::Export, &sig)?;
    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    build_affine_strip_ir(&mut ctx.func, module.target_config(), geom);
    if let Some(out) = clif_out {
        let (sym, elem, w) = (&spec.symbol, spec.elem, spec.elem.lanes());
        out.push_str(&format!("; {sym} ({elem:?}, W = {w})\n"));
        out.push_str(&ctx.func.display().to_string());
    }
    module.define_function(fid, &mut ctx)?;
    module.clear_context(&mut ctx);
    Ok(fid)
}

fn new_pic_obj(name: &str, opt: OptLevel) -> Result<ObjectModule, CodegenError> {
    let builder = ObjectBuilder::new(host_isa_pic(opt)?, name, default_libcall_names())?;
    Ok(ObjectModule::new(builder))
}

/// Returns the Cranelift CLIF of the SIMD strip kernel (real `i64x2` / `i32x4` ops).
pub fn dump_affine_wavefront_simd_clif(
    spec: &AffineSimdStripKernelSpec,
) -> Result<String, CodegenError> {
    let geom = spec.geometry()?;
    let mut obj = new_pic_obj("zed_wf_affine_clif", OptLevel::Speed)?;
    let mut out = String::new();
    define_strip(&mut obj, spec, &geom, Some(&mut out))?;
    Ok(out)
}

/// Emits a relocatable PIC ELF object containing the SIMD strip kernel.
pub fn emit_affine_wavefront_simd_object(
    spec: &AffineSimdStripKernelSpec,
    opt: OptLevel,
) -> Result<Vec<u8>, CodegenError> {
    let geom = spec.geometry()?;
    let mut obj = new_pic_obj("zed_wf_affine_obj", opt)?;
    define_strip(&mut obj, spec, &geom, None)?;
    obj.finish().emit().map_err(backend_err)
}

/// Finalized native SIMD strip kernel owned alongside its [`JITModule`].
pub struct CompiledAffineStripKernel {
    _jit: JITModule,
    spec: AffineSimdStripKernelSpec,
    strip_fn: WavefrontAffineStripCb,
}

/// Compiles the SIMD strip kernel into native host code via Cranelift [`JITModule`].
pub fn compile_affine_wavefront_simd_strip_jit(
    spec: &AffineSimdStripKernelSpec,
    opt: OptLevel,
) -> Result<CompiledAffineStripKernel, CodegenError> {
    let geom = spec.geometry()?;
    let mut jit = JITModule::new(JITBuilder::with_isa(
        host_isa(opt)?,
        default_libcall_names(),
    ));
    let fid = define_strip(&mut jit, spec, &geom, None)?;
    jit.finalize_definitions()?;
    let ptr = jit.get_finalized_function(fid);
    #[expect(
        unsafe_code,
        reason = "transmuting the finalized Cranelift JIT strip kernel matching WavefrontAffineStripCb"
    )]
    // SAFETY: `fid` was defined with 10 `I64` params -> `I64` in the host calling
    // convention (pointer-sized on 64-bit hosts) and finalized above.
    let strip_fn: WavefrontAffineStripCb = unsafe { std::mem::transmute(ptr) };
    Ok(CompiledAffineStripKernel {
        _jit: jit,
        spec: spec.clone(),
        strip_fn,
    })
}

impl CompiledAffineStripKernel {
    /// Returns the kernel specification.
    #[must_use]
    pub const fn spec(&self) -> &AffineSimdStripKernelSpec {
        &self.spec
    }

    /// Returns the C-ABI strip callback (valid while `self` lives).
    #[must_use]
    pub const fn strip_fn(&self) -> WavefrontAffineStripCb {
        self.strip_fn
    }

    /// Runs the full wavefront through `zed_rt_wf_affine_nd_run` with this kernel as
    /// the strip callback (`simd = false` forces one-lane scalar calls).
    pub fn run(
        &self,
        workers: usize,
        simd: bool,
        no_threads: bool,
        min_work_quantum: usize,
        cost: &[i64],
    ) -> Result<Vec<i64>, WavefrontError> {
        let volume = self
            .spec
            .dims
            .iter()
            .try_fold(1usize, |a, &d| a.checked_mul(d))
            .ok_or(WavefrontError::InvalidHyperplane {
                reason: "affine domain volume overflows usize",
            })?;
        if self.spec.cost_dep.is_some() && cost.len() != volume {
            return Err(WavefrontError::InvalidGridDims {
                rows: volume,
                cols: cost.len(),
            });
        }
        let deps_flat: Vec<i32> = self.spec.deps.iter().flatten().copied().collect();
        let lanes = self.spec.elem.lanes() as u64;
        let quantum_u32 = u32::try_from(min_work_quantum).unwrap_or(u32::MAX);
        let flags = (lanes << 8)
            | (u64::from(quantum_u32) << 16)
            | if simd { WF_AFFINE_FLAG_SIMD } else { 0 }
            | if no_threads {
                WF_AFFINE_FLAG_NO_THREADS
            } else {
                0
            };
        let mut grid = vec![0i64; volume];
        let (mut fail_w, mut fail_c) = (0usize, 0usize);
        #[expect(
            unsafe_code,
            reason = "invoking zed_rt_wf_affine_nd_run with validated slices and the JIT strip kernel"
        )]
        // SAFETY: every slice has its exact required length, `cost` outlives the call,
        // and `self` keeps the JIT module (and thus `strip_fn`) alive.
        let rc = unsafe {
            zed_rt_wf_affine_nd_run(
                self.spec.dims.as_ptr(),
                self.spec.dims.len(),
                self.spec.normal.as_ptr(),
                deps_flat.as_ptr(),
                self.spec.deps.len(),
                grid.as_mut_ptr(),
                volume,
                workers,
                flags,
                self.strip_fn,
                cost.as_ptr().cast::<u8>(),
                &raw mut fail_w,
                &raw mut fail_c,
            )
        };
        decode_affine_run_rc(rc, grid, fail_w, fail_c)
    }
}

fn decode_affine_run_rc(
    rc: i64,
    grid: Vec<i64>,
    fail_w: usize,
    fail_c: usize,
) -> Result<Vec<i64>, WavefrontError> {
    match rc {
        -1 => Ok(grid),
        atom if atom >= 0 => Err(WavefrontError::FailureAtom {
            wave: fail_w,
            cell_idx: fail_c,
            atom_id: atom as u32,
        }),
        _ => Err(WavefrontError::InvalidHyperplane {
            reason: "zed_rt_wf_affine_nd_run rejected the affine wavefront",
        }),
    }
}

#[cfg(test)]
mod rc_tests {
    use super::*;
    #[test]
    fn decode_affine_run_rc_covers_ok_atom_and_invalid_hyperplane() {
        assert_eq!(decode_affine_run_rc(-1, vec![9], 0, 0).unwrap(), vec![9]);
        assert_eq!(
            decode_affine_run_rc(7, Vec::new(), 2, 5),
            Err(WavefrontError::FailureAtom {
                wave: 2,
                cell_idx: 5,
                atom_id: 7
            })
        );
        assert!(matches!(
            decode_affine_run_rc(-2, Vec::new(), 0, 0),
            Err(WavefrontError::InvalidHyperplane { .. })
        ));
    }
}
