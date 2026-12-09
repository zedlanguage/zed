//! Data model, calibrated target profiles, errors, and canonical BLAKE3 hashing
//! for the `DdgEdgeRank` / `TraceOrderCert` antichain placement solver.

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_hash::{FastHashMap, FastHashSet, Hasher};
use zed_zir::{ValueId, ZirError};

use crate::proof_catalog::DdgUnlockError;

/// Canonical BLAKE3 domain tag for [`PlacementPlan::plan_digest`].
pub const PLACEMENT_PLAN_DOMAIN: &str = "zed.opt.placement_plan.v1";

/// Calibrated minimum parallel fork quantum in microseconds (`design/05-05 §3.5`).
pub const MIN_TAU_FORK_US: u64 = 30;

/// Target hardware class governing parallel and GPU placement eligibility.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PlacementTargetKind {
    /// Multicore native CPU (`x86_64` / `aarch64` / `riscv64`).
    CpuMulticore,
    /// Single-core or serial CPU profile.
    CpuSerial,
    /// Hybrid host CPU + NVIDIA CUDA GPU (`f64` native).
    GpuCuda,
    /// Hybrid host CPU + AMD ROCm/CDNA GPU (`f64` native).
    GpuRocm,
    /// Hybrid host CPU + Apple Metal GPU (no native `f64`).
    GpuMetal,
    /// Cooperative single-threaded WebAssembly (`#wasm`).
    WasmCooperative,
    /// Preallocated bare-metal microcontroller (`#mcu`).
    McuPreallocated,
    /// Statically scheduled clocked hardware datapath (`#hdl`).
    HdlClocked,
}

impl PlacementTargetKind {
    /// Returns `true` when this target supports multi-worker parallel dispatch.
    #[inline]
    #[must_use]
    pub const fn allows_parallel(self) -> bool {
        matches!(
            self,
            Self::CpuMulticore | Self::GpuCuda | Self::GpuRocm | Self::GpuMetal
        )
    }

    /// Returns `true` when this target carries an attached GPU accelerator.
    #[inline]
    #[must_use]
    pub const fn supports_gpu(self) -> bool {
        matches!(self, Self::GpuCuda | Self::GpuRocm | Self::GpuMetal)
    }

    /// Stable discriminant tag for framed BLAKE3 hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::CpuMulticore => 1,
            Self::CpuSerial => 2,
            Self::GpuCuda => 3,
            Self::GpuRocm => 4,
            Self::GpuMetal => 5,
            Self::WasmCooperative => 6,
            Self::McuPreallocated => 7,
            Self::HdlClocked => 8,
        }
    }
}

/// Calibrated target cost & capability profile for deterministic placement.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PlacementProfile {
    /// Target hardware environment.
    pub target: PlacementTargetKind,
    /// Available CPU worker lanes (`>= 1`).
    pub cpu_workers: u32,
    /// Whether GPU offload is enabled (`false` for CPU-only/Wasm/MCU/HDL).
    pub gpu_enabled: bool,
    /// Fixed GPU kernel launch + host-sync overhead in microseconds.
    pub gpu_launch_overhead_us: u64,
    /// Effective PCIe / device transfer throughput in bytes per microsecond.
    pub pcie_bandwidth_bytes_per_us: u64,
    /// Conservative GPU throughput multiplier over one CPU worker (`>= 1`).
    pub gpu_speedup_x: u32,
    /// Calibrated minimum parallel work quantum (`>= 30` us on parallel targets).
    pub tau_fork_us: u64,
    /// Whether strict IEEE `f64` kernels may run natively on the attached GPU.
    pub allow_f64_on_gpu: bool,
    /// Enforces `@cryptosafe` / `#secret` nodes stay pinned on serial CPU.
    pub cryptosafe_lock_cpu: bool,
}

impl PlacementProfile {
    /// Calibrated multicore CPU profile without GPU offload.
    #[must_use]
    pub const fn multicore_cpu(cpu_workers: u32) -> Self {
        Self {
            target: PlacementTargetKind::CpuMulticore,
            cpu_workers,
            gpu_enabled: false,
            gpu_launch_overhead_us: 0,
            pcie_bandwidth_bytes_per_us: 1,
            gpu_speedup_x: 1,
            tau_fork_us: MIN_TAU_FORK_US,
            allow_f64_on_gpu: false,
            cryptosafe_lock_cpu: true,
        }
    }

    /// Calibrated hybrid CPU + GPU profile (CUDA, ROCm, or Metal).
    #[must_use]
    pub const fn hybrid_cpu_gpu(cpu_workers: u32, target: PlacementTargetKind) -> Self {
        let allow_f64 = matches!(
            target,
            PlacementTargetKind::GpuCuda | PlacementTargetKind::GpuRocm
        );
        Self {
            target,
            cpu_workers,
            gpu_enabled: true,
            gpu_launch_overhead_us: 80,
            pcie_bandwidth_bytes_per_us: 16_384,
            gpu_speedup_x: 8,
            tau_fork_us: MIN_TAU_FORK_US,
            allow_f64_on_gpu: allow_f64,
            cryptosafe_lock_cpu: true,
        }
    }

    /// Deterministic single-threaded WebAssembly cooperative profile.
    #[must_use]
    pub const fn wasm_cooperative() -> Self {
        Self {
            target: PlacementTargetKind::WasmCooperative,
            cpu_workers: 1,
            gpu_enabled: false,
            gpu_launch_overhead_us: 0,
            pcie_bandwidth_bytes_per_us: 1,
            gpu_speedup_x: 1,
            tau_fork_us: MIN_TAU_FORK_US,
            allow_f64_on_gpu: false,
            cryptosafe_lock_cpu: true,
        }
    }

    /// Preallocated bare-metal microcontroller profile (`#mcu`).
    #[must_use]
    pub const fn mcu_preallocated() -> Self {
        Self {
            target: PlacementTargetKind::McuPreallocated,
            cpu_workers: 1,
            gpu_enabled: false,
            gpu_launch_overhead_us: 0,
            pcie_bandwidth_bytes_per_us: 1,
            gpu_speedup_x: 1,
            tau_fork_us: MIN_TAU_FORK_US,
            allow_f64_on_gpu: false,
            cryptosafe_lock_cpu: true,
        }
    }

    /// Fail-closed validation of profile invariants before placement solving.
    pub fn validate(&self) -> Result<(), PlacementError> {
        if !(1..=65_536).contains(&self.cpu_workers) {
            return Err(PlacementError::InvalidProfile(
                "cpu_workers must be in 1..=65536",
            ));
        }
        if self.target.allows_parallel() && self.tau_fork_us < MIN_TAU_FORK_US {
            return Err(PlacementError::InvalidProfile(
                "tau_fork_us must be >= 30 us on parallel targets",
            ));
        }
        if self.gpu_enabled {
            if !self.target.supports_gpu() {
                return Err(PlacementError::InvalidProfile(
                    "gpu_enabled requires a GPU target kind",
                ));
            }
            if self.pcie_bandwidth_bytes_per_us == 0 {
                return Err(PlacementError::InvalidProfile(
                    "pcie_bandwidth_bytes_per_us must be >= 1 when GPU is enabled",
                ));
            }
            if self.gpu_speedup_x == 0 {
                return Err(PlacementError::InvalidProfile(
                    "gpu_speedup_x must be >= 1 when GPU is enabled",
                ));
            }
        }
        Ok(())
    }
}

/// Physical execution device assigned to one ranked ZIR value.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DeviceAssignment {
    /// Inline sequential execution on the primary CPU thread (zero fork cost).
    CpuSerial,
    /// Deterministic HEFT/LPT worker lane `0..cpu_workers` on multicore CPU.
    CpuWorker {
        /// Zero-based worker lane index.
        lane: u32,
    },
    /// Offloaded GPU kernel stream with optional verified Tier-3 hyperplane ID.
    GpuKernel {
        /// Zero-based asynchronous GPU command stream index.
        stream: u32,
        /// Verified `HyperplaneWitness` schedule ID when wavefront-tiled.
        wavefront_schedule_id: Option<u32>,
    },
}

impl DeviceAssignment {
    /// Stable discriminant tag for BLAKE3 hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::CpuSerial => 1,
            Self::CpuWorker { .. } => 2,
            Self::GpuKernel { .. } => 3,
        }
    }
}

/// Compiler-chosen execution strategy (`design/05-05 §2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExecStrategy {
    /// Strategy 1: static HEFT list schedule with zero runtime scheduler overhead.
    StaticHeftList,
    /// Strategy 2: heartbeat work-stealing for dynamic Tier-2/3 workloads.
    HeartbeatWorkStealing,
    /// Strategy 3: canonical-tree SIMD vectorization on single lane.
    CanonicalTreeSimd,
    /// Strategy 4: GPU multi-versioned segmented flattening.
    GpuSegmentedFlattening,
    /// Strategy 6: keypath-partitioned parallel worker lane.
    KeypathPartition,
    /// Inline sequential execution (zero fork / non-atomic RC).
    SerialInline,
}

impl ExecStrategy {
    /// Stable discriminant tag for BLAKE3 hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::StaticHeftList => 1,
            Self::HeartbeatWorkStealing => 2,
            Self::CanonicalTreeSimd => 3,
            Self::GpuSegmentedFlattening => 4,
            Self::KeypathPartition => 5,
            Self::SerialInline => 6,
        }
    }
}

/// Explicit audit rationale explaining why a value received its placement.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PlacementReason {
    /// Placed across parallel CPU workers via antichain HEFT/LPT list scheduling.
    AntichainHeftParallel,
    /// Offloaded to GPU because compute speedup beat launch + PCIe transfer cost.
    GpuCostCrossingMet,
    /// Offloaded to GPU via certified Tier-3 `d`-D hyperplane wavefront schedule.
    GpuHyperplaneWavefront,
    /// Kept inline on serial CPU because work is below calibrated `tau_fork_us`.
    BelowForkQuantumInline,
    /// Kept on CPU because GPU launch + PCIe transfer cost exceeded compute gain.
    GpuTransferExceedsGain,
    /// Kept on serial CPU because target forbids parallel fork emission.
    TargetDisallowsParallel,
    /// Kept on serial CPU because `@cryptosafe` / `#secret` forbids offload/fork.
    CryptoSafePinnedCpu,
    /// Kept on serial CPU because impure port effects require sequential order.
    ImpurePortPinnedCpu,
    /// Blocked from GPU offload due to non-affine swizzle (`is_affine == false`).
    NonAffineBlockedGpu,
    /// Blocked from GPU offload because strict `f64` lacks native device support.
    Float64DisallowedOnGpu,
    /// Kept inline on serial CPU because antichain has `< 2` nontrivial CPU tasks.
    SingleTaskLevelSerial,
}

impl PlacementReason {
    /// Stable discriminant tag for BLAKE3 hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::AntichainHeftParallel => 1,
            Self::GpuCostCrossingMet => 2,
            Self::GpuHyperplaneWavefront => 3,
            Self::BelowForkQuantumInline => 4,
            Self::GpuTransferExceedsGain => 5,
            Self::TargetDisallowsParallel => 6,
            Self::CryptoSafePinnedCpu => 7,
            Self::ImpurePortPinnedCpu => 8,
            Self::NonAffineBlockedGpu => 9,
            Self::Float64DisallowedOnGpu => 10,
            Self::SingleTaskLevelSerial => 11,
        }
    }
}

/// Solver configuration pairing a calibrated [`PlacementProfile`] with optional
/// `@cryptosafe` secret annotations and explicit work/transfer overrides.
#[derive(Clone, Debug)]
pub struct PlacementConfig {
    /// Calibrated target hardware profile.
    pub profile: PlacementProfile,
    /// Explicit SSA values carrying `#secret` / `@cryptosafe` taint.
    pub secret_values: FastHashSet<ValueId>,
    /// Whole-module `@cryptosafe` mode pinning every ranked value to `CpuSerial`.
    pub cryptosafe_mode: bool,
    /// Optional explicit `(work_us, transfer_bytes)` overrides by [`ValueId`].
    pub work_overrides: FastHashMap<ValueId, (u64, u64)>,
}

impl PlacementConfig {
    /// Creates a default placement config for `profile` with zero overrides.
    #[must_use]
    pub fn new(profile: PlacementProfile) -> Self {
        Self {
            profile,
            secret_values: FastHashSet::default(),
            cryptosafe_mode: false,
            work_overrides: FastHashMap::default(),
        }
    }
}

/// Per-value deterministic placement decision.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct NodePlacement {
    /// Ranked ZIR SSA value.
    pub value: ValueId,
    /// Longest-path DDG antichain level (`0` for roots).
    pub level: u32,
    /// HEFT upward priority rank (`work + max_{succ}(comm + rank_u)`).
    pub upward_rank: u64,
    /// Modeled CPU work in microseconds.
    pub work_us: u64,
    /// Modeled host-device / cross-worker payload transfer in bytes.
    pub transfer_bytes: u64,
    /// Assigned physical execution device.
    pub device: DeviceAssignment,
    /// Assigned compiler execution strategy.
    pub strategy: ExecStrategy,
    /// Exact audit rationale for this assignment.
    pub reason: PlacementReason,
}

/// Summary of one exact DDG antichain level (pairwise independent values).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AntichainLevel {
    /// Zero-based longest-path level index.
    pub level: u32,
    /// Deterministically ordered values belonging to this antichain.
    pub values: Vec<ValueId>,
    /// Sum of CPU work across all values in this level.
    pub total_work_us: u64,
    /// Maximum single-value work in this level.
    pub max_work_us: u64,
    /// Number of values in this antichain (`values.len()`).
    pub parallel_width: usize,
    /// Count of values in this level offloaded to GPU.
    pub gpu_offloaded: usize,
    /// Count of values in this level placed on parallel CPU worker lanes.
    pub cpu_parallel: usize,
}

/// Complete certified antichain placement plan with framed BLAKE3 digest.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PlacementPlan {
    /// Calibrated profile used to generate this plan.
    pub profile: PlacementProfile,
    /// Upstream [`crate::proof_catalog::DdgUnlockReport::report_digest`].
    pub unlock_digest: [u8; 32],
    /// Exact DDG antichain decomposition (`level = 0..levels.len()`).
    pub levels: Vec<AntichainLevel>,
    /// Per-value placement decisions sorted deterministically by `(level, value)`.
    pub placements: Vec<NodePlacement>,
    /// Maximum antichain width across all levels.
    pub max_antichain_width: usize,
    /// Total sequential CPU work `W` in microseconds.
    pub total_work_us: u64,
    /// Critical-path span `D` in microseconds.
    pub critical_path_us: u64,
    /// Estimated schedule makespan in microseconds.
    pub estimated_makespan_us: u64,
    /// Fixed-point speedup `100 * W / makespan` (`100` = `1.00x`).
    pub brent_speedup_x100: u64,
    /// Total values offloaded to GPU kernels.
    pub gpu_offloaded_count: usize,
    /// Total values placed on parallel CPU worker lanes.
    pub cpu_parallel_count: usize,
    /// Total values pinned to `CpuSerial` by `@cryptosafe` / `#secret`.
    pub cryptosafe_pinned_count: usize,
    /// Canonical framed BLAKE3 digest over the complete plan.
    pub plan_digest: [u8; 32],
}

/// Fail-closed errors returned by placement planning and verification.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum PlacementError {
    /// Profile parameters violated calibrated hardware bounds.
    #[error("invalid placement profile: {0}")]
    InvalidProfile(&'static str),
    /// Upstream DDG rank or `TraceOrderCert` verification failed.
    #[error("DDG proof unlock verification failed: {0}")]
    DdgUnlock(#[from] DdgUnlockError),
    /// Underlying ZIR module failed structural validation.
    #[error("invalid ZIR module for placement: {0}")]
    InvalidZir(#[from] ZirError),
    /// A secret-value override referenced a [`ValueId`] absent from the module.
    #[error("secret annotation references unknown value {value}")]
    UnknownSecretValue {
        /// Out-of-bounds value identifier.
        value: ValueId,
    },
    /// Independent post-solve verification detected a violated placement invariant.
    #[error("placement plan invariant violated: {0}")]
    PlanInvariantViolation(&'static str),
}

/// Computes the canonical framed BLAKE3 digest over `plan`.
#[must_use]
pub fn hash_placement_plan(plan: &PlacementPlan) -> [u8; 32] {
    let mut h = Hasher::with_domain(PLACEMENT_PLAN_DOMAIN);
    h.write_tag(plan.profile.target.tag());
    h.write_u32(plan.profile.cpu_workers);
    h.write_bool(plan.profile.gpu_enabled);
    h.write_u64(plan.profile.gpu_launch_overhead_us);
    h.write_u64(plan.profile.pcie_bandwidth_bytes_per_us);
    h.write_u32(plan.profile.gpu_speedup_x);
    h.write_u64(plan.profile.tau_fork_us);
    h.write_bool(plan.profile.allow_f64_on_gpu);
    h.write_bool(plan.profile.cryptosafe_lock_cpu);
    h.write_bytes(&plan.unlock_digest);
    h.write_u64(plan.max_antichain_width as u64);
    h.write_u64(plan.total_work_us);
    h.write_u64(plan.critical_path_us);
    h.write_u64(plan.estimated_makespan_us);
    h.write_u64(plan.brent_speedup_x100);
    h.write_u64(plan.gpu_offloaded_count as u64);
    h.write_u64(plan.cpu_parallel_count as u64);
    h.write_u64(plan.cryptosafe_pinned_count as u64);
    h.write_u64(plan.levels.len() as u64);
    for lvl in &plan.levels {
        h.write_u32(lvl.level);
        h.write_u64(lvl.total_work_us);
        h.write_u64(lvl.max_work_us);
        h.write_u64(lvl.parallel_width as u64);
        h.write_u64(lvl.gpu_offloaded as u64);
        h.write_u64(lvl.cpu_parallel as u64);
        for &v in &lvl.values {
            h.write_u32(v.0);
        }
    }
    h.write_u64(plan.placements.len() as u64);
    for p in &plan.placements {
        h.write_u32(p.value.0);
        h.write_u32(p.level);
        h.write_u64(p.upward_rank);
        h.write_u64(p.work_us);
        h.write_u64(p.transfer_bytes);
        h.write_tag(p.device.tag());
        match p.device {
            DeviceAssignment::CpuSerial => {}
            DeviceAssignment::CpuWorker { lane } => h.write_u32(lane),
            DeviceAssignment::GpuKernel {
                stream,
                wavefront_schedule_id,
            } => {
                h.write_u32(stream);
                h.write_bool(wavefront_schedule_id.is_some());
                if let Some(id) = wavefront_schedule_id {
                    h.write_u32(id);
                }
            }
        }
        h.write_tag(p.strategy.tag());
        h.write_tag(p.reason.tag());
    }
    *h.finish().as_bytes()
}
