//! Target-profile specialization ([`TargetSpec`]) for slim Universal-PE
//! executables (`design/05-05 §2`, `§3.5`).
//!
//! `--single-core` (`max_cores == 1`), `--no-threads` (`threads_allowed ==
//! false`), and `--freestanding` (no OS services, hence no OS threads) collapse
//! the base [`TargetProfile`] onto [`SchedulerModel::SerialCooperative`]. The
//! derived [`ParLowering`] policy then drives codegen: serial targets lower
//! every `ParFork`, `ParBool`, `DagSchedule`, and `ParFold` inline with zero
//! scheduler, thread-pool, or work-stealing runtime calls, while scheduled
//! targets admit a fork only when its offloadable work reaches the calibrated
//! minimum fork quantum (`tau_fork_us`, GitHub Issue #6).

#![forbid(unsafe_code)]

use std::num::NonZeroU16;

use zed_hash::Hasher;

use super::profiles::target_profile;
use super::spec_policy::SPEC_DISABLED;
use super::targets::{CoarsenPolicy, MIN_TAU_FORK_US, SchedulerModel, TargetKind, TargetProfile};

/// Maximum number of cores an executable may occupy for parallel compute.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum CoreBudget {
    /// Use every core the runtime discovers.
    #[default]
    Unbounded,
    /// Use at most this many cores (`Max(1)` is `--single-core`).
    Max(NonZeroU16),
}

/// Whether the execution environment permits spawning OS threads.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum ThreadSupport {
    /// OS threads may be spawned (heartbeat work-stealing pool).
    #[default]
    Allowed,
    /// OS threads are forbidden (`--no-threads`).
    Forbidden,
}

/// Hosted OS process or freestanding environment without OS services.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum HostEnv {
    /// Hosted OS process.
    #[default]
    Hosted,
    /// Freestanding environment (`--freestanding`): implies no OS threads.
    Freestanding,
}

/// Lowering policy for parallel constructs derived from a [`TargetSpec`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ParLowering {
    /// Scheduler-backed lowering that admits a `ParFork`/`DagSchedule` only
    /// when its offloadable work upper bound reaches `min_fork_us`.
    Scheduled {
        /// Calibrated minimum fork work quantum in microseconds.
        min_fork_us: u32,
    },
    /// `SchedulerModel::SerialCooperative`: every parallel construct lowers
    /// inline with zero scheduler or thread-pool runtime calls.
    SerialInline,
}

impl Default for ParLowering {
    fn default() -> Self {
        Self::Scheduled {
            min_fork_us: MIN_TAU_FORK_US,
        }
    }
}

impl ParLowering {
    /// Returns `true` when every parallel construct must lower inline.
    #[inline]
    #[must_use]
    pub const fn is_serial(self) -> bool {
        matches!(self, Self::SerialInline)
    }
}

/// Base target kind specialized by core budget, thread support, and host env.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct TargetSpec {
    /// Base hardware target.
    pub kind: TargetKind,
    /// Parallel compute core budget.
    pub cores: CoreBudget,
    /// OS thread availability.
    pub threads: ThreadSupport,
    /// Hosted or freestanding environment.
    pub env: HostEnv,
}

impl Default for TargetSpec {
    fn default() -> Self {
        Self::new(TargetKind::host())
    }
}

impl TargetSpec {
    /// Unrestricted hosted specification for `kind`.
    #[must_use]
    pub const fn new(kind: TargetKind) -> Self {
        Self {
            kind,
            cores: CoreBudget::Unbounded,
            threads: ThreadSupport::Allowed,
            env: HostEnv::Hosted,
        }
    }

    /// Restricts the specification to one core (`--single-core`).
    #[must_use]
    pub const fn single_core(mut self) -> Self {
        self.cores = CoreBudget::Max(NonZeroU16::MIN);
        self
    }

    /// Forbids OS threads (`--no-threads`).
    #[must_use]
    pub const fn no_threads(mut self) -> Self {
        self.threads = ThreadSupport::Forbidden;
        self
    }

    /// Targets a freestanding environment (`--freestanding`).
    #[must_use]
    pub const fn freestanding(mut self) -> Self {
        self.env = HostEnv::Freestanding;
        self
    }

    /// Returns `true` iff OS threads may be spawned.
    #[must_use]
    pub const fn threads_allowed(&self) -> bool {
        matches!(self.threads, ThreadSupport::Allowed) && matches!(self.env, HostEnv::Hosted)
    }

    /// Returns the core cap, or `None` when unbounded.
    #[must_use]
    pub const fn max_cores(&self) -> Option<NonZeroU16> {
        match self.cores {
            CoreBudget::Unbounded => None,
            CoreBudget::Max(n) => Some(n),
        }
    }

    /// Effective scheduler: `SerialCooperative` whenever threads are not
    /// allowed or `max_cores == 1`, else the base profile's scheduler.
    #[must_use]
    pub const fn scheduler(&self) -> SchedulerModel {
        let single = match self.max_cores() {
            Some(n) => n.get() == 1,
            None => false,
        };
        if !self.threads_allowed() || single {
            SchedulerModel::SerialCooperative
        } else {
            target_profile(self.kind).scheduler
        }
    }

    /// Specialized [`TargetProfile`]: serial specifications switch to
    /// `SerialCooperative`, `SerialInlineOnly` coarsening, and disabled
    /// speculation while keeping every hardware capability unchanged.
    #[must_use]
    pub const fn profile(&self) -> TargetProfile {
        let mut p = target_profile(self.kind);
        let sched = self.scheduler();
        if !sched.allows_parallel_fork() {
            p.scheduler = sched;
            p.coarsen = match p.coarsen {
                CoarsenPolicy::StaticClockedSdf => CoarsenPolicy::StaticClockedSdf,
                CoarsenPolicy::HeartbeatDynamic { .. }
                | CoarsenPolicy::GpuOccupancySwitch { .. }
                | CoarsenPolicy::SerialInlineOnly => CoarsenPolicy::SerialInlineOnly,
            };
            p.speculation = SPEC_DISABLED;
        }
        p
    }

    /// Parallel-construct lowering policy for codegen.
    #[must_use]
    pub const fn par_lowering(&self) -> ParLowering {
        let p = self.profile();
        if p.scheduler.allows_parallel_fork() {
            ParLowering::Scheduled {
                min_fork_us: p.tau_fork_us,
            }
        } else {
            ParLowering::SerialInline
        }
    }

    /// Deterministic BLAKE3 digest of this specification.
    #[must_use]
    pub fn digest(&self) -> [u8; 32] {
        let mut h = Hasher::with_domain("zed.codegen.target_spec.v1");
        h.write_u8(self.kind.tag());
        h.write_u32(self.max_cores().map_or(0, |n| u32::from(n.get())));
        h.write_u8(u8::from(self.threads_allowed()));
        h.write_u8(match self.env {
            HostEnv::Hosted => 1,
            HostEnv::Freestanding => 2,
        });
        h.write_u8(self.scheduler().tag());
        *h.finish().as_bytes()
    }
}

impl TargetKind {
    /// Host native target kind of the running compiler.
    #[must_use]
    pub const fn host() -> Self {
        if cfg!(target_arch = "aarch64") {
            Self::Arm64Neon
        } else {
            Self::X86_64Avx2
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::strategy::targets::ALL_TARGETS;

    #[test]
    fn serial_specs_collapse_every_target_onto_serial_cooperative() {
        for kind in ALL_TARGETS {
            let base = TargetSpec::new(kind);
            assert_eq!(base.profile(), target_profile(kind));
            for spec in [base.single_core(), base.no_threads(), base.freestanding()] {
                let p = spec.profile();
                assert!(!p.scheduler.allows_parallel_fork());
                assert_eq!(p.speculation, SPEC_DISABLED);
                assert_eq!(spec.par_lowering(), ParLowering::SerialInline);
                assert!(spec.par_lowering().is_serial());
                assert_ne!(spec.digest(), base.digest());
                assert_eq!(p.hooks, target_profile(kind).hooks);
            }
        }
        let hdl = TargetSpec::new(TargetKind::HdlVerilog)
            .single_core()
            .profile();
        assert_eq!(hdl.coarsen, CoarsenPolicy::StaticClockedSdf);
        let gpu = TargetSpec::new(TargetKind::GpuCuda).no_threads().profile();
        assert_eq!(gpu.coarsen, CoarsenPolicy::SerialInlineOnly);
    }

    #[test]
    fn scheduled_specs_keep_calibrated_quantum_and_core_caps() {
        let host = TargetSpec::default();
        assert_eq!(host.kind, TargetKind::host());
        assert!(host.threads_allowed());
        assert_eq!(host.max_cores(), None);
        assert_eq!(
            host.par_lowering(),
            ParLowering::Scheduled {
                min_fork_us: MIN_TAU_FORK_US
            }
        );
        assert_eq!(ParLowering::default(), host.par_lowering());
        assert!(!ParLowering::default().is_serial());
        let quad = TargetSpec {
            cores: CoreBudget::Max(NonZeroU16::new(4).unwrap_or(NonZeroU16::MIN)),
            ..host
        };
        assert_eq!(quad.max_cores().map(NonZeroU16::get), Some(4));
        assert_eq!(quad.scheduler(), SchedulerModel::HeartbeatWorkStealing);
        assert_ne!(quad.digest(), host.digest());
        assert_eq!(host.single_core().max_cores().map(NonZeroU16::get), Some(1));
        assert!(!host.no_threads().threads_allowed());
        assert!(!host.freestanding().threads_allowed());
        let wasm = TargetSpec::new(TargetKind::WasmScalar);
        assert_eq!(wasm.par_lowering(), ParLowering::SerialInline);
        assert_eq!(
            (
                CoreBudget::default(),
                ThreadSupport::default(),
                HostEnv::default()
            ),
            (
                CoreBudget::Unbounded,
                ThreadSupport::Allowed,
                HostEnv::Hosted
            )
        );
    }
}
