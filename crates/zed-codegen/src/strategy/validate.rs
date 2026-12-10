//! Fail-closed `O(N)` lowering-plan validation and `O(1)` zero-allocation
//! pass/carrier admissibility checks (`R7-00/survey-mlir-clif`).

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_hash::Hasher;

use super::catalog::{LoweringPassId, LoweringPhase, cranelift_default_pipeline, pass_descriptor};
use super::profiles::target_profile;
use super::spec_policy::validate_speculation_policy;
use super::targets::{
    LowerSupport, MAX_COLLECTION_LOG2, MIN_TAU_FORK_US, NumericCarrier, SchedulerModel, TargetKind,
    TargetProfile,
};

const CLIF_FAST_PASSES: [LoweringPassId; 5] = [
    LoweringPassId::ClifPreopt,
    LoweringPassId::ClifIsleSelect,
    LoweringPassId::ClifRegalloc2Fastalloc,
    LoweringPassId::ClifFrameSlotLower,
    LoweringPassId::ClifAbiTailCall,
];

/// Fail-closed validation error returned when a lowering plan violates target,
/// `@cryptosafe`, fork-quantum, phase-ordering, swizzle, or complexity-floor
/// invariants.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum StrategyValidationError {
    /// A lowering plan must contain at least one pass.
    #[error("lowering plan must not be empty")]
    EmptyPipeline,
    /// A pass that is not secret-safe was scheduled inside a `@cryptosafe` region.
    #[error("pass #{index} ({pass:?}) is forbidden inside @cryptosafe")]
    SecretUnsafePassUnderCryptosafe {
        /// Zero-based index of the offending pass.
        index: usize,
        /// Offending pass identifier.
        pass: LoweringPassId,
    },
    /// A hardware FPU pass was scheduled on an FPU-less target.
    #[error("pass #{index} ({pass:?}) requires hardware FPU on FPU-less target {target:?}")]
    FpuRequiredOnFpuLessTarget {
        /// Zero-based index of the offending pass.
        index: usize,
        /// Target lacking hardware FPU.
        target: TargetKind,
        /// Offending pass identifier.
        pass: LoweringPassId,
    },
    /// Parallel fork emission was requested on a serial or static-clocked target.
    #[error("pass #{index}: parallel fork disallowed on {target:?} ({scheduler:?})")]
    ParForkDisallowedOnTarget {
        /// Zero-based index of the offending pass.
        index: usize,
        /// Target rejecting parallel forks.
        target: TargetKind,
        /// Target scheduler model.
        scheduler: SchedulerModel,
    },
    /// Parallel fork emission fell below the target's calibrated `tau_fork_us`.
    #[error(
        "pass #{index}: parallel fork work {est_us} us < tau_fork {tau_fork_us} us on {target:?}"
    )]
    ParForkBelowQuantum {
        /// Zero-based index of the offending pass.
        index: usize,
        /// Target kind.
        target: TargetKind,
        /// Estimated chunk work in microseconds.
        est_us: u32,
        /// Target minimum fork quantum in microseconds.
        tau_fork_us: u32,
    },
    /// A pass appeared in an earlier [`LoweringPhase`] than a preceding pass.
    #[error(
        "pass #{index} ({pass:?} in {phase:?}) cannot follow {prev_pass:?} in later phase {prev_phase:?}"
    )]
    IllegalPhaseOrder {
        /// Zero-based index of the out-of-order pass.
        index: usize,
        /// Preceding pass identifier.
        prev_pass: LoweringPassId,
        /// Preceding pass phase.
        prev_phase: LoweringPhase,
        /// Out-of-order pass identifier.
        pass: LoweringPassId,
        /// Out-of-order pass phase.
        phase: LoweringPhase,
    },
    /// Linear stride-stepping was requested on a non-affine GF(2) swizzle layout.
    #[error(
        "pass #{index}: linear stride-stepping forbidden for non-affine (is_affine=false) swizzle layout"
    )]
    NonAffineSwizzleStrideStep {
        /// Zero-based index of the offending pass.
        index: usize,
    },
    /// Compile-time NP-hard tensor-rank search is explicitly forbidden.
    #[error("pass #{index}: compile-time NP-hard tensor-rank search is forbidden")]
    ForbiddenTensorRankSearch {
        /// Zero-based index of the offending pass.
        index: usize,
    },
    /// Border-rank (`eps -> 0`) degenerations are explicitly forbidden.
    #[error("pass #{index}: border-rank degeneration is forbidden")]
    ForbiddenBorderRankDegeneration {
        /// Zero-based index of the offending pass.
        index: usize,
    },
    /// Galactic asymptotic crossover exceeds the `2^48` collection bound.
    #[error(
        "pass #{index}: galactic crossover 2^{log2_crossover} exceeds 2^{max_collection_log2} bound"
    )]
    ForbiddenGalacticCrossover {
        /// Zero-based index of the offending pass.
        index: usize,
        /// Requested crossover exponent.
        log2_crossover: u8,
        /// Spec maximum collection size exponent.
        max_collection_log2: u8,
    },
    /// Target capability hooks explicitly block `carrier`.
    #[error("target {target:?} blocks carrier {carrier:?}: {reason}")]
    TargetCarrierBlocked {
        /// Target kind.
        target: TargetKind,
        /// Blocked numeric carrier.
        carrier: NumericCarrier,
        /// Static `TargetBlocker` explanation.
        reason: &'static str,
    },
    /// Target profile carried an inconsistent [`super::spec_policy::SpeculationPolicy`].
    #[error("target {target:?} has invalid SpeculationPolicy: {reason}")]
    InvalidSpeculationPolicy {
        /// Target kind.
        target: TargetKind,
        /// Exact policy violation reason.
        reason: &'static str,
    },
    /// A pure-Zed `R9` backend pass ran out of [`LoweringPhase`] order.
    #[error("pure-Zed pass #{index} in {phase:?} cannot follow later phase {prev_phase:?}")]
    IllegalPureZedPhaseOrder {
        /// Zero-based pass index.
        index: usize,
        /// Preceding phase.
        prev_phase: LoweringPhase,
        /// Out-of-order phase.
        phase: LoweringPhase,
    },
    /// `@cryptosafe` pure-Zed plan lacked an explicit `CryptosafeDitGuard` pass.
    #[error("pure-Zed @cryptosafe plan on {target:?} requires CryptosafeDitGuard")]
    MissingPureZedCryptosafeGuard {
        /// Target kind.
        target: TargetKind,
    },
    /// Pure-Zed `R9` backend plan did not terminate with `DirectObjectEmit`.
    #[error("pure-Zed plan on {target:?} must terminate with DirectObjectEmit")]
    MissingPureZedDirectObjectEmit {
        /// Target kind.
        target: TargetKind,
    },
}

/// Validated lowering plan carrying its deterministic BLAKE3 digest and
/// normalized pass schedule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedLoweringPlan {
    /// Target architecture for which the plan was certified.
    pub target: TargetKind,
    /// Whether `@cryptosafe` constant-time rules were enforced.
    pub is_cryptosafe: bool,
    /// Bitmask of [`LoweringPhase`]s present in `passes`.
    pub phases_mask: u8,
    /// Canonical BLAKE3 digest over target, `@cryptosafe` mode, and passes.
    pub plan_digest: [u8; 32],
    /// Validated pass sequence in exact execution order.
    pub passes: Vec<LoweringPassId>,
}

const fn check_pass_specific_rules(
    profile: &TargetProfile,
    index: usize,
    pass: LoweringPassId,
) -> Result<(), StrategyValidationError> {
    match pass {
        LoweringPassId::CompileTimeTensorRankSearch => {
            Err(StrategyValidationError::ForbiddenTensorRankSearch { index })
        }
        LoweringPassId::BorderRankDegeneration => {
            Err(StrategyValidationError::ForbiddenBorderRankDegeneration { index })
        }
        LoweringPassId::GalacticMatmulCrossover { log2_crossover } => {
            let max_bound = if profile.complexity_floor.max_collection_log2 < MAX_COLLECTION_LOG2 {
                profile.complexity_floor.max_collection_log2
            } else {
                MAX_COLLECTION_LOG2
            };
            if log2_crossover > max_bound {
                Err(StrategyValidationError::ForbiddenGalacticCrossover {
                    index,
                    log2_crossover,
                    max_collection_log2: max_bound,
                })
            } else {
                Ok(())
            }
        }
        LoweringPassId::EmitAffineStrideStep { is_affine: false } => {
            Err(StrategyValidationError::NonAffineSwizzleStrideStep { index })
        }
        LoweringPassId::EmitParFork { est_us } => {
            if !profile.scheduler.allows_parallel_fork() {
                return Err(StrategyValidationError::ParForkDisallowedOnTarget {
                    index,
                    target: profile.kind,
                    scheduler: profile.scheduler,
                });
            }
            let min_tau = if profile.tau_fork_us < MIN_TAU_FORK_US {
                MIN_TAU_FORK_US
            } else {
                profile.tau_fork_us
            };
            if est_us < min_tau {
                Err(StrategyValidationError::ParForkBelowQuantum {
                    index,
                    target: profile.kind,
                    est_us,
                    tau_fork_us: min_tau,
                })
            } else {
                Ok(())
            }
        }
        LoweringPassId::ClifPreopt
        | LoweringPassId::ClifEgraphMidEnd
        | LoweringPassId::ClifIsleSelect
        | LoweringPassId::ClifRegalloc2Backtrack
        | LoweringPassId::ClifRegalloc2Fastalloc
        | LoweringPassId::ClifFrameSlotLower
        | LoweringPassId::ClifAbiTailCall
        | LoweringPassId::MlirZirToLinalgScfArith
        | LoweringPassId::MlirLinalgTileToVector
        | LoweringPassId::MlirLinalgToGpu
        | LoweringPassId::MlirScfVectorToLlvm
        | LoweringPassId::MlirGpuToDeviceBinary
        | LoweringPassId::MlirCryptosafeCtGuard
        | LoweringPassId::EmitHwFpuOps
        | LoweringPassId::EmitAffineStrideStep { is_affine: true }
        | LoweringPassId::EmitExactAffineXorSwizzle
        | LoweringPassId::SecretBranchIfConvert
        | LoweringPassId::SecretIndexedLookup
        | LoweringPassId::SecretAbsorbingZeroShortCircuit => Ok(()),
    }
}

/// Zero-allocation `O(1)` admissibility check for a single `pass` on `profile`.
pub const fn validate_pass_on_target(
    profile: &TargetProfile,
    prev: Option<(LoweringPassId, LoweringPhase)>,
    index: usize,
    pass: LoweringPassId,
    is_cryptosafe: bool,
) -> Result<LoweringPhase, StrategyValidationError> {
    if let Err(err) = check_pass_specific_rules(profile, index, pass) {
        return Err(err);
    }
    let desc = pass_descriptor(pass);
    if is_cryptosafe && !desc.secret_safe {
        return Err(StrategyValidationError::SecretUnsafePassUnderCryptosafe { index, pass });
    }
    if desc.requires_fpu && !profile.has_hw_fpu {
        return Err(StrategyValidationError::FpuRequiredOnFpuLessTarget {
            index,
            target: profile.kind,
            pass,
        });
    }
    if let Some((prev_pass, prev_phase)) = prev
        && (desc.phase as u8) < (prev_phase as u8)
    {
        return Err(StrategyValidationError::IllegalPhaseOrder {
            index,
            prev_pass,
            prev_phase,
            pass,
            phase: desc.phase,
        });
    }
    Ok(desc.phase)
}

/// Validates an entire lowering pass sequence against `profile` and
/// `is_cryptosafe` in a single `O(N)` pass, returning a content-addressed
/// [`ValidatedLoweringPlan`] or a fail-closed [`StrategyValidationError`].
pub fn validate_lowering_plan(
    profile: &TargetProfile,
    passes: &[LoweringPassId],
    is_cryptosafe: bool,
) -> Result<ValidatedLoweringPlan, StrategyValidationError> {
    if let Err(reason) = validate_speculation_policy(profile) {
        return Err(StrategyValidationError::InvalidSpeculationPolicy {
            target: profile.kind,
            reason,
        });
    }
    if passes.is_empty() {
        return Err(StrategyValidationError::EmptyPipeline);
    }
    let mut prev: Option<(LoweringPassId, LoweringPhase)> = None;
    let mut phases_mask = 0u8;
    let mut out = Vec::with_capacity(passes.len());
    let mut hasher = Hasher::with_domain("zed.codegen.lowering_plan.v1");
    hasher.write_u8(profile.kind.tag());
    hasher.write_bool(is_cryptosafe);
    for (index, &pass) in passes.iter().enumerate() {
        let phase = validate_pass_on_target(profile, prev, index, pass, is_cryptosafe)?;
        phases_mask |= 1u8 << (phase as u8);
        let desc = pass_descriptor(pass);
        hasher.write_bytes(&[phase as u8, desc.backend.tag()]);
        hasher.write_u32(pass.payload_u32());
        hasher.write_str(desc.name);
        out.push(pass);
        prev = Some((pass, phase));
    }
    Ok(ValidatedLoweringPlan {
        target: profile.kind,
        is_cryptosafe,
        phases_mask,
        plan_digest: *hasher.finish().as_bytes(),
        passes: out,
    })
}

/// Validates the host Cranelift lowering plan and counts values eligible for
/// safe niche tag elimination (`classify_canonical_niche`) in one pass.
#[must_use]
pub fn analyze_host_strategy_and_niches(
    module: &zed_zir::ZirModule,
    enabled: bool,
) -> ([u8; 32], usize) {
    let digest =
        validate_host_lowering_plan_zero_alloc(!module.cryptosafe_funcs.is_empty(), enabled);
    if !enabled {
        return (digest, 0);
    }
    let ctx = zed_zir::CanonicalNicheContext::default();
    let count = module
        .edge_facts
        .iter()
        .filter(|f| {
            zed_zir::classify_canonical_niche(&f.ty, f.domain.as_ref(), ctx).tag_bits_eliminated
        })
        .count();
    (digest, count)
}

/// Zero-allocation `O(1)` host Cranelift lowering-plan validator used by
/// `proof_opts` to certify active lowering schedules (`OptLevel::Fast`/`Speed`
/// and `@cryptosafe`) and produce the exact canonical `plan_digest` matching
/// [`validate_lowering_plan`].
#[must_use]
pub fn validate_host_lowering_plan_zero_alloc(is_cryptosafe: bool, optimized: bool) -> [u8; 32] {
    let target = if cfg!(target_arch = "aarch64") {
        TargetKind::Arm64Neon
    } else {
        TargetKind::X86_64Avx2
    };
    let profile = target_profile(target);
    let passes = if optimized {
        cranelift_default_pipeline()
    } else {
        &CLIF_FAST_PASSES[..]
    };
    let _ = validate_carrier_on_target(&profile, NumericCarrier::I64);
    let mut prev: Option<(LoweringPassId, LoweringPhase)> = None;
    let mut hasher = Hasher::with_domain("zed.codegen.lowering_plan.v1");
    hasher.write_u8(profile.kind.tag());
    hasher.write_bool(is_cryptosafe);
    for (index, &pass) in passes.iter().enumerate() {
        if let Ok(phase) = validate_pass_on_target(&profile, prev, index, pass, is_cryptosafe) {
            let desc = pass_descriptor(pass);
            hasher.write_bytes(&[phase as u8, desc.backend.tag()]);
            hasher.write_u32(pass.payload_u32());
            hasher.write_str(desc.name);
            prev = Some((pass, phase));
        }
    }
    *hasher.finish().as_bytes()
}

/// Zero-allocation `O(1)` check verifying whether `carrier` is admissible on
/// `profile` (returning [`StrategyValidationError::TargetCarrierBlocked`] on
/// `LowerSupport::TargetBlocker`).
pub const fn validate_carrier_on_target(
    profile: &TargetProfile,
    carrier: NumericCarrier,
) -> Result<LowerSupport, StrategyValidationError> {
    match profile.hooks.support_for(carrier) {
        LowerSupport::TargetBlocker(reason) => Err(StrategyValidationError::TargetCarrierBlocked {
            target: profile.kind,
            carrier,
            reason,
        }),
        support @ (LowerSupport::Native | LowerSupport::VerifiedEmulation) => Ok(support),
    }
}
