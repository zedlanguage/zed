//! Compact `R9` Pure-Zed self-hosted backend lowering pipeline and fail-closed
//! target validator (`R7-00/zed-opt-strategy`, `design/05-03 §9`, `design/05-04`).

#![forbid(unsafe_code)]

use zed_hash::Hasher;

use super::catalog::{ComplexityClass, LoweringPhase};
use super::profiles::target_profile;
use super::spec_policy::validate_speculation_policy;
use super::targets::{DitSupport, TargetKind, TargetProfile};
use super::validate::StrategyValidationError;

/// Canonical BLAKE3 domain tag for [`ValidatedPureZedPlan::plan_digest`].
pub const PURE_ZED_PLAN_DOMAIN: &str = "zed.codegen.pure_zed_plan.v1";

/// Exhaustive pass identifiers for Zed's compact self-hosted `R9` backend
/// (zero LLVM dependency, proof-trivialized linear/linearithmic passes).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PureZedPassId {
    /// Legalize Mid/Low-ZIR structured RVSDG regions and explicit `EdgeFact` metadata.
    RvsdgLegalize,
    /// Apply safe niche unboxing (`NichedI64`/`NichedPtr`/`NichedF64`/`UnboxedSingleton`), bounds/trap elision, and `FastDiv`.
    ProofTrivializedLower,
    /// Single-pass compact SSA GVN/LICM/CSE without CFG dominance reconstruction.
    CompactSsaOpt,
    /// Hong–Kung cache/register tiling and exact affine or two-level GF(2) XOR swizzle addressing.
    TileAndSwizzleAddr,
    /// Target-native constant-time DIT/DOIT/`Zkt`/branchless barrier inside `@cryptosafe`.
    CryptosafeDitGuard,
    /// Declarative table-driven single-pass instruction selection.
    TableDrivenISel,
    /// `O(n log n)` SSA linear-scan register allocation.
    LinearScanRegAlloc,
    /// Direct zero-external-linker ELF/Mach-O/PE/Wasm/HDL emission with zero-frame tail calls.
    DirectObjectEmit,
}

/// Exhaustive ordered list of all 8 [`PureZedPassId`] variants.
pub const ALL_PURE_ZED_PASSES: [PureZedPassId; 8] = [
    PureZedPassId::RvsdgLegalize,
    PureZedPassId::ProofTrivializedLower,
    PureZedPassId::CompactSsaOpt,
    PureZedPassId::TileAndSwizzleAddr,
    PureZedPassId::CryptosafeDitGuard,
    PureZedPassId::TableDrivenISel,
    PureZedPassId::LinearScanRegAlloc,
    PureZedPassId::DirectObjectEmit,
];

impl PureZedPassId {
    /// Stable integer discriminant for BLAKE3 plan digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::RvsdgLegalize => 1,
            Self::ProofTrivializedLower => 2,
            Self::CompactSsaOpt => 3,
            Self::TileAndSwizzleAddr => 4,
            Self::CryptosafeDitGuard => 5,
            Self::TableDrivenISel => 6,
            Self::LinearScanRegAlloc => 7,
            Self::DirectObjectEmit => 8,
        }
    }
}

/// Complete survey descriptor for one [`PureZedPassId`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PureZedPassDescriptor {
    /// Pass identifier.
    pub id: PureZedPassId,
    /// Canonical stable pass name.
    pub name: &'static str,
    /// Ordered lowering phase (`0..=6`).
    pub phase: LoweringPhase,
    /// Compile-time complexity class (`<= ONLogN`).
    pub complexity: ComplexityClass,
    /// Whether this pass requires hardware floating-point instructions.
    pub requires_fpu: bool,
    /// Whether this pass is admissible inside `@cryptosafe` functions.
    pub secret_safe: bool,
}

/// Exhaustive wildcard-free `O(1)` descriptor lookup for [`PureZedPassId`].
#[inline]
#[must_use]
pub const fn pure_zed_pass_descriptor(id: PureZedPassId) -> PureZedPassDescriptor {
    match id {
        PureZedPassId::RvsdgLegalize => PureZedPassDescriptor {
            id,
            name: "pure_zed.rvsdg_legalize",
            phase: LoweringPhase::MidZirLegalize,
            complexity: ComplexityClass::ON,
            requires_fpu: false,
            secret_safe: true,
        },
        PureZedPassId::ProofTrivializedLower => PureZedPassDescriptor {
            id,
            name: "pure_zed.proof_trivialized_lower",
            phase: LoweringPhase::DialectConvert,
            complexity: ComplexityClass::ON,
            requires_fpu: false,
            secret_safe: true,
        },
        PureZedPassId::CompactSsaOpt => PureZedPassDescriptor {
            id,
            name: "pure_zed.compact_ssa_opt",
            phase: LoweringPhase::MidEndOpt,
            complexity: ComplexityClass::ON,
            requires_fpu: false,
            secret_safe: true,
        },
        PureZedPassId::TileAndSwizzleAddr => PureZedPassDescriptor {
            id,
            name: "pure_zed.tile_and_swizzle_addr",
            phase: LoweringPhase::TileAndVectorize,
            complexity: ComplexityClass::ONLogN,
            requires_fpu: false,
            secret_safe: true,
        },
        PureZedPassId::CryptosafeDitGuard => PureZedPassDescriptor {
            id,
            name: "pure_zed.cryptosafe_dit_guard",
            phase: LoweringPhase::TileAndVectorize,
            complexity: ComplexityClass::ON,
            requires_fpu: false,
            secret_safe: true,
        },
        PureZedPassId::TableDrivenISel => PureZedPassDescriptor {
            id,
            name: "pure_zed.table_driven_isel",
            phase: LoweringPhase::InstructionSelect,
            complexity: ComplexityClass::ON,
            requires_fpu: false,
            secret_safe: true,
        },
        PureZedPassId::LinearScanRegAlloc => PureZedPassDescriptor {
            id,
            name: "pure_zed.linear_scan_regalloc",
            phase: LoweringPhase::RegisterAllocate,
            complexity: ComplexityClass::ONLogN,
            requires_fpu: false,
            secret_safe: true,
        },
        PureZedPassId::DirectObjectEmit => PureZedPassDescriptor {
            id,
            name: "pure_zed.direct_object_emit",
            phase: LoweringPhase::FrameAbiEmit,
            complexity: ComplexityClass::ON,
            requires_fpu: false,
            secret_safe: true,
        },
    }
}

const PURE_ZED_DEFAULT: [PureZedPassId; 7] = [
    PureZedPassId::RvsdgLegalize,
    PureZedPassId::ProofTrivializedLower,
    PureZedPassId::CompactSsaOpt,
    PureZedPassId::TileAndSwizzleAddr,
    PureZedPassId::TableDrivenISel,
    PureZedPassId::LinearScanRegAlloc,
    PureZedPassId::DirectObjectEmit,
];

const PURE_ZED_CRYPTOSAFE: [PureZedPassId; 8] = [
    PureZedPassId::RvsdgLegalize,
    PureZedPassId::ProofTrivializedLower,
    PureZedPassId::CompactSsaOpt,
    PureZedPassId::TileAndSwizzleAddr,
    PureZedPassId::CryptosafeDitGuard,
    PureZedPassId::TableDrivenISel,
    PureZedPassId::LinearScanRegAlloc,
    PureZedPassId::DirectObjectEmit,
];

/// Returns the compact 7-pass default pure-Zed `R9` backend pipeline.
#[inline]
#[must_use]
pub const fn pure_zed_default_pipeline() -> &'static [PureZedPassId] {
    &PURE_ZED_DEFAULT
}

/// Returns the `@cryptosafe` 8-pass pure-Zed `R9` backend pipeline with explicit
/// target DIT/DOIT/`Zkt` constant-time guard.
#[inline]
#[must_use]
pub const fn pure_zed_cryptosafe_pipeline() -> &'static [PureZedPassId] {
    &PURE_ZED_CRYPTOSAFE
}

/// Content-addressed certified pure-Zed `R9` lowering plan.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedPureZedPlan {
    /// Target architecture.
    pub target: TargetKind,
    /// Whether `@cryptosafe` constant-time enforcement is active.
    pub is_cryptosafe: bool,
    /// Target constant-time timing mechanism enforced by this plan.
    pub dit_support: DitSupport,
    /// Bitmask of [`LoweringPhase`]s present in `passes`.
    pub phases_mask: u8,
    /// Canonical BLAKE3 digest over target, `@cryptosafe` flag, DIT support, and passes.
    pub plan_digest: [u8; 32],
    /// Certified pure-Zed pass sequence.
    pub passes: Vec<PureZedPassId>,
}

/// Validates a custom pure-Zed `R9` pass schedule against `profile` in `O(N)` time.
pub fn validate_pure_zed_custom_plan(
    profile: &TargetProfile,
    passes: &[PureZedPassId],
    is_cryptosafe: bool,
) -> Result<ValidatedPureZedPlan, StrategyValidationError> {
    if let Err(reason) = validate_speculation_policy(profile) {
        return Err(StrategyValidationError::InvalidSpeculationPolicy {
            target: profile.kind,
            reason,
        });
    }
    if passes.is_empty() {
        return Err(StrategyValidationError::EmptyPipeline);
    }
    let mut prev_phase: Option<LoweringPhase> = None;
    let mut phases_mask = 0u8;
    let mut has_ct_guard = false;
    let mut out = Vec::with_capacity(passes.len());
    let mut hasher = Hasher::with_domain(PURE_ZED_PLAN_DOMAIN);
    hasher.write_bytes(&[
        profile.kind.tag(),
        u8::from(is_cryptosafe),
        profile.dit_support.tag(),
    ]);

    for (index, &pass) in passes.iter().enumerate() {
        let desc = pure_zed_pass_descriptor(pass);
        if let Some(pp) = prev_phase
            && (desc.phase as u8) < (pp as u8)
        {
            return Err(StrategyValidationError::IllegalPureZedPhaseOrder {
                index,
                prev_phase: pp,
                phase: desc.phase,
            });
        }
        if pass == PureZedPassId::CryptosafeDitGuard {
            has_ct_guard = true;
        }
        phases_mask |= 1u8 << (desc.phase as u8);
        hasher.write_bytes(&[pass.tag(), desc.phase as u8]);
        hasher.write_str(desc.name);
        out.push(pass);
        prev_phase = Some(desc.phase);
    }

    if is_cryptosafe && !has_ct_guard {
        return Err(StrategyValidationError::MissingPureZedCryptosafeGuard {
            target: profile.kind,
        });
    }
    if out.last().copied() != Some(PureZedPassId::DirectObjectEmit) {
        return Err(StrategyValidationError::MissingPureZedDirectObjectEmit {
            target: profile.kind,
        });
    }

    Ok(ValidatedPureZedPlan {
        target: profile.kind,
        is_cryptosafe,
        dit_support: profile.dit_support,
        phases_mask,
        plan_digest: *hasher.finish().as_bytes(),
        passes: out,
    })
}

/// Validates the canonical pure-Zed `R9` backend pipeline for `target` in `O(N)`.
pub fn validate_pure_zed_plan(
    target: TargetKind,
    is_cryptosafe: bool,
) -> Result<ValidatedPureZedPlan, StrategyValidationError> {
    let profile = target_profile(target);
    let passes = if is_cryptosafe {
        pure_zed_cryptosafe_pipeline()
    } else {
        pure_zed_default_pipeline()
    };
    validate_pure_zed_custom_plan(&profile, passes, is_cryptosafe)
}
