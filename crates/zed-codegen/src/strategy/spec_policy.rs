//! Calibrated speculative-branch (`JoinMode::SpeculativeSelect`) policy and
//! fail-closed four-condition admission evaluator for all 12 exhaustive
//! [`TargetKind`]s (`R7-00/zed-opt-strategy`, `design/05-05 §3.5(3)`).

#![forbid(unsafe_code)]

use zed_hash::Hasher;

use super::profiles::target_profile;
use super::targets::{MIN_TAU_FORK_US, SchedulerModel, TargetKind, TargetProfile};

/// Default speculative heap headroom cap as a percentage of remaining `MainLimits` budget.
pub const DEFAULT_SPEC_MEM_HEADROOM_PCT: u8 = 25;

/// Hard maximum speculative heap headroom percentage (`1..=50`).
pub const MAX_SPEC_MEM_HEADROOM_PCT: u8 = 50;

/// Default maximum speculative branch arm count (`if` / bounded 2-arm `match`).
pub const DEFAULT_MAX_SPEC_ARMS: u8 = 2;

/// Target-specific speculative `if` / `match` admission thresholds
/// (`design/05-05 §3.5(3)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SpeculationPolicy {
    /// Minimum condition work quantum in microseconds (`>= tau_fork_us >= 30` when enabled; `0` when disabled).
    pub tau_spec_cond_us: u32,
    /// Minimum speculative branch arm work quantum in microseconds (`>= tau_fork_us >= 30` when enabled; `0` when disabled).
    pub tau_spec_arm_us: u32,
    /// Maximum speculative heap headroom percentage (`1..=50`, default `25`; `0` when disabled).
    pub spec_mem_headroom_pct: u8,
    /// Maximum speculative arm count (`>= 2`, default `2`; `0` when disabled).
    pub max_spec_arms: u8,
    /// Strictly `true` iff `TargetProfile::scheduler == SchedulerModel::HeartbeatWorkStealing`.
    pub speculation_supported: bool,
}

/// Canonical speculative-branch policy for multicore `HeartbeatWorkStealing` CPUs.
pub const SPEC_MULTICORE_CPU: SpeculationPolicy = SpeculationPolicy {
    tau_spec_cond_us: MIN_TAU_FORK_US,
    tau_spec_arm_us: MIN_TAU_FORK_US,
    spec_mem_headroom_pct: DEFAULT_SPEC_MEM_HEADROOM_PCT,
    max_spec_arms: DEFAULT_MAX_SPEC_ARMS,
    speculation_supported: true,
};

/// Disabled speculative-branch policy for serial/MCU/Wasm/HDL/GPU targets or `--no-speculate`.
pub const SPEC_DISABLED: SpeculationPolicy = SpeculationPolicy {
    tau_spec_cond_us: 0,
    tau_spec_arm_us: 0,
    spec_mem_headroom_pct: 0,
    max_spec_arms: 0,
    speculation_supported: false,
};

/// Zero-allocation `O(1)` invariant check on `profile.speculation`:
/// - When `speculation_supported == true`: requires `HeartbeatWorkStealing`,
///   `tau_spec_cond_us >= tau_fork_us >= 30`, `tau_spec_arm_us >= tau_fork_us >= 30`,
///   `1 <= spec_mem_headroom_pct <= 50`, and `max_spec_arms >= 2`.
/// - When `speculation_supported == false`: requires all four thresholds to be `0`.
pub const fn validate_speculation_policy(profile: &TargetProfile) -> Result<(), &'static str> {
    let s = profile.speculation;
    if s.speculation_supported {
        if !matches!(profile.scheduler, SchedulerModel::HeartbeatWorkStealing) {
            return Err("speculation requires HeartbeatWorkStealing scheduler");
        }
        let min_tau = if profile.tau_fork_us < MIN_TAU_FORK_US {
            MIN_TAU_FORK_US
        } else {
            profile.tau_fork_us
        };
        if s.tau_spec_cond_us < min_tau {
            return Err("tau_spec_cond_us must be >= tau_fork_us and >= 30 us");
        }
        if s.tau_spec_arm_us < min_tau {
            return Err("tau_spec_arm_us must be >= tau_fork_us and >= 30 us");
        }
        if s.spec_mem_headroom_pct == 0 || s.spec_mem_headroom_pct > MAX_SPEC_MEM_HEADROOM_PCT {
            return Err("spec_mem_headroom_pct must lie in 1..=50 when speculation is enabled");
        }
        if s.max_spec_arms < 2 {
            return Err("max_spec_arms must be >= 2 when speculation is enabled");
        }
        Ok(())
    } else if s.tau_spec_cond_us != 0
        || s.tau_spec_arm_us != 0
        || s.spec_mem_headroom_pct != 0
        || s.max_spec_arms != 0
    {
        Err("disabled speculation policy must zero all thresholds")
    } else {
        Ok(())
    }
}

/// Candidate `if` / bounded `match` site evaluated against the normative
/// four-condition `SpeculativeSelect` admission policy (`design/05-05 §3.5(3)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SpeculativeSelectCandidate {
    /// Whether the enclosing region is `@cryptosafe` or touches `#secret` values.
    pub is_cryptosafe_or_secret: bool,
    /// Whether any speculated arm's backward demand cone has `writesExternal` or `readsOrderDependentExternal`.
    pub has_external_side_effect: bool,
    /// Whether every trap/bounds/niche assumption inside speculated arms holds guard-independently.
    pub guard_independent_trap_free: bool,
    /// Whether `--no-speculate` or `@hint(speculate: #off)` is active.
    pub disabled_by_flag: bool,
    /// Estimated condition work in microseconds.
    pub cond_est_us: u32,
    /// Estimated work of the heaviest eligible speculative arm in microseconds.
    pub arm_est_us: u32,
    /// Number of arms (`>= 2`).
    pub arm_count: u8,
    /// Estimated speculative heap footprint as a percentage of remaining budget.
    pub mem_headroom_pct_needed: u8,
}

/// Fail-closed rejection reason explaining why a site remains sequential `Gamma`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SpeculativeRejectReason {
    /// Target profile does not support speculative execution or `--no-speculate` is active.
    DisabledOrUnsupportedTarget,
    /// `@cryptosafe` / `#secret` regions strictly forbid speculative branch execution.
    ForbiddenUnderCryptosafe,
    /// Demand cone contains `writesExternal` or `readsOrderDependentExternal`.
    ImpureExternalEffect,
    /// Speculated arm relies on guard-dependent trap or bounds elimination.
    GuardDependentTrapHazard,
    /// Condition work fell below `tau_spec_cond_us`.
    ConditionBelowQuantum,
    /// Branch arm work fell below `tau_spec_arm_us`.
    ArmBelowQuantum,
    /// Arm count fell outside `2..=max_spec_arms`.
    ArmCountOutOfRange,
    /// Required memory headroom exceeded `spec_mem_headroom_pct`.
    MemoryHeadroomExceeded,
}

/// Zero-allocation `O(1)` four-condition `JoinMode::SpeculativeSelect` admission
/// check (`design/05-05 §3.5(3)`).
pub const fn evaluate_speculative_select(
    profile: &TargetProfile,
    cand: SpeculativeSelectCandidate,
) -> Result<(), SpeculativeRejectReason> {
    if cand.is_cryptosafe_or_secret {
        return Err(SpeculativeRejectReason::ForbiddenUnderCryptosafe);
    }
    if cand.disabled_by_flag
        || !profile.speculation.speculation_supported
        || validate_speculation_policy(profile).is_err()
    {
        return Err(SpeculativeRejectReason::DisabledOrUnsupportedTarget);
    }
    if cand.has_external_side_effect {
        return Err(SpeculativeRejectReason::ImpureExternalEffect);
    }
    if !cand.guard_independent_trap_free {
        return Err(SpeculativeRejectReason::GuardDependentTrapHazard);
    }
    if cand.cond_est_us < profile.speculation.tau_spec_cond_us {
        return Err(SpeculativeRejectReason::ConditionBelowQuantum);
    }
    if cand.arm_est_us < profile.speculation.tau_spec_arm_us {
        return Err(SpeculativeRejectReason::ArmBelowQuantum);
    }
    if cand.arm_count < 2 || cand.arm_count > profile.speculation.max_spec_arms {
        return Err(SpeculativeRejectReason::ArmCountOutOfRange);
    }
    if cand.mem_headroom_pct_needed > profile.speculation.spec_mem_headroom_pct {
        return Err(SpeculativeRejectReason::MemoryHeadroomExceeded);
    }
    Ok(())
}

/// Zero-allocation `O(1)` predicate checking whether `kind` admits speculative
/// execution for `(cond_us, arm_us)`.
#[inline]
#[must_use]
pub const fn supports_speculative_select(kind: TargetKind, cond_us: u32, arm_us: u32) -> bool {
    let s = target_profile(kind).speculation;
    s.speculation_supported && cond_us >= s.tau_spec_cond_us && arm_us >= s.tau_spec_arm_us
}

pub(super) fn hash_speculation(h: &mut Hasher, spec: SpeculationPolicy) {
    h.write_u32(spec.tau_spec_cond_us);
    h.write_u32(spec.tau_spec_arm_us);
    h.write_bytes(&[
        spec.spec_mem_headroom_pct,
        spec.max_spec_arms,
        u8::from(spec.speculation_supported),
    ]);
}
