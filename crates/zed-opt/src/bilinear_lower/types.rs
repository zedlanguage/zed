//! Core types, carrier compatibility, complexity-floor policies, and fail-closed
//! errors for `BilinearCert`-verified bilinear lowering (`R7-02b/approx-math`).

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_hash::Digest;
use zed_num::{Int, Rat};
use zed_verify::fptaylor::{ErrorBudget, FpFormat, FpTaylorCert, FpTaylorError, RatInterval};
use zed_verify::{BilinearError, RingScope};

/// BLAKE3 domain tag for canonical exact-ring bilinear lowering decisions.
pub const BILINEAR_LOWER_DOMAIN: &str = "zed.opt.bilinear_lower.v1";
/// BLAKE3 domain tag for `@approx` + `FPTaylor`-certified float Strassen bundles.
pub const FLOAT_STRASSEN_DOMAIN: &str = "zed.opt.float_strassen.v1";

/// Normative maximum materialized collection size in Zed (`2^48`); any crossover
/// above this threshold is galactic and statically refused (`design/05-03`).
pub const MAX_ZED_COLLECTION_LEN: u64 = 1u64 << 48;

/// Checked-in finite bilinear reduction schemes admitted by `zed-opt`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BilinearSchemeKind {
    /// Gauss complex multiplication (`dim = 2x2 -> 2`, `R = 3`, `D = 1`).
    GaussComplex3Mul,
    /// de Groote / Howell–Lafon quaternion multiplication (`dim = 4x4 -> 4`, `R = 8`, `D = 2`).
    DeGrooteQuat8Mul,
    /// Karatsuba degree-1 polynomial multiplication (`dim = 2x2 -> 3`, `R = 3`, `D = 1`).
    Karatsuba2Limb,
    /// Toom–Cook 3-way degree-2 polynomial multiplication (`dim = 3x3 -> 5`, `R = 5`, `D = 6`).
    ToomCook3Way,
    /// Strassen–Winograd 2x2 block matrix multiplication (`dim = 4x4 -> 4`, `R = 7`, `D = 1`).
    StrassenWinograd2x2,
}

impl BilinearSchemeKind {
    /// Complete ordered list of all checked-in bilinear schemes.
    pub const ALL: [Self; 5] = [
        Self::GaussComplex3Mul,
        Self::DeGrooteQuat8Mul,
        Self::Karatsuba2Limb,
        Self::ToomCook3Way,
        Self::StrassenWinograd2x2,
    ];

    /// Canonical tag byte for BLAKE3 domain hashing.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::GaussComplex3Mul => 1,
            Self::DeGrooteQuat8Mul => 2,
            Self::Karatsuba2Limb => 3,
            Self::ToomCook3Way => 4,
            Self::StrassenWinograd2x2 => 5,
        }
    }

    /// Expected bilinear rank `R` (number of scalar/block multiplications).
    #[inline]
    #[must_use]
    pub const fn expected_rank(self) -> u32 {
        match self {
            Self::GaussComplex3Mul | Self::Karatsuba2Limb => 3,
            Self::ToomCook3Way => 5,
            Self::StrassenWinograd2x2 => 7,
            Self::DeGrooteQuat8Mul => 8,
        }
    }

    /// Expected exact denominator `D` (`D = 1` is universal over all commutative rings).
    #[inline]
    #[must_use]
    pub const fn expected_scale_denom(self) -> u64 {
        match self {
            Self::GaussComplex3Mul | Self::Karatsuba2Limb | Self::StrassenWinograd2x2 => 1,
            Self::DeGrooteQuat8Mul => 2,
            Self::ToomCook3Way => 6,
        }
    }
}

/// Target numeric carrier governing whether exact-ring or `@approx` bilinear
/// lowering is mathematically sound.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AlgebraicCarrier {
    /// Arbitrary-precision exact integers `int` (char 0; exact division by positive `D` holds).
    ExactInt,
    /// Exact rationals `rat` (field of char 0; every positive `D` is invertible).
    ExactRat,
    /// Modular integer ring `Z / modulus Z` (`D` invertible iff `modulus > 1 && gcd(modulus, D) == 1`).
    ModRing {
        /// Ring modulus `m >= 2`.
        modulus: u64,
    },
    /// Abstract commutative ring without assuming any `D > 1` is invertible.
    GeneralCommRing,
    /// Strict IEEE 754 `f64` (forbids silent Strassen/bilinear rewrites by default).
    StrictIeeeF64,
    /// Strict IEEE 754 `f32` (forbids silent Strassen/bilinear rewrites by default).
    StrictIeeeF32,
    /// Explicit `@approx(...)` IEEE float opt-in with bounded domains and error budget.
    ApproxFloat(FloatStrassenSpec),
}

impl AlgebraicCarrier {
    /// Returns `true` iff this exact carrier admits an exact bilinear identity with
    /// denominator/scale `required_scale >= 1`.
    #[must_use]
    pub fn supports_exact_scale(&self, required_scale: &Int) -> bool {
        if !required_scale.is_positive() {
            return false;
        }
        let is_one = *required_scale == Int::one();
        match self {
            Self::ExactInt | Self::ExactRat => true,
            Self::GeneralCommRing => is_one,
            Self::ModRing { modulus } => {
                if *modulus < 2 {
                    return false;
                }
                if is_one {
                    return true;
                }
                required_scale
                    .to_u64()
                    .is_some_and(|d| gcd_u64(*modulus, d) == 1)
            }
            Self::StrictIeeeF64 | Self::StrictIeeeF32 | Self::ApproxFloat(_) => false,
        }
    }

    /// Canonical tag byte for BLAKE3 domain hashing.
    #[inline]
    #[must_use]
    pub const fn tag(&self) -> u8 {
        match self {
            Self::ExactInt => 1,
            Self::ExactRat => 2,
            Self::ModRing { .. } => 3,
            Self::GeneralCommRing => 4,
            Self::StrictIeeeF64 => 5,
            Self::StrictIeeeF32 => 6,
            Self::ApproxFloat(_) => 7,
        }
    }
}

const fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Specification for explicit `@approx(...)` float Strassen–Winograd lowering
/// verified via `zed-verify::fptaylor`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FloatStrassenSpec {
    /// IEEE float rounding format (`FpFormat::F32` or `FpFormat::F64`).
    pub format: FpFormat,
    /// User-declared `@approx` error budget (must satisfy `>= u`).
    pub budget: ErrorBudget,
    /// Bounded static domain enclosure for every entry of matrix `A`.
    pub a_domain: RatInterval,
    /// Bounded static domain enclosure for every entry of matrix `B`.
    pub b_domain: RatInterval,
}

/// Complexity-floor and crossover policy governing bilinear lowering admission.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BilinearLoweringPolicy {
    /// Explicit `@equivalent` crossover dimension `n` for Strassen–Winograd (`2 <= n <= 2^48`).
    pub strassen_crossover_n: u64,
    /// Whether `@cryptosafe` restrictions apply (forbids `@approx` float shortcuts).
    pub is_cryptosafe: bool,
    /// Must always remain `false`: compile-time tensor-rank search is forbidden.
    pub allow_tensor_rank_search: bool,
    /// Must always remain `false`: border-rank (`eps -> 0`) degenerations are forbidden.
    pub allow_border_rank: bool,
}

impl BilinearLoweringPolicy {
    /// Default normative policy (`strassen_crossover_n = 64`, strict complexity floors).
    #[must_use]
    pub const fn standard(strassen_crossover_n: u64, is_cryptosafe: bool) -> Self {
        Self {
            strassen_crossover_n,
            is_cryptosafe,
            allow_tensor_rank_search: false,
            allow_border_rank: false,
        }
    }

    /// Validates all complexity-floor invariants fail-closed.
    pub fn validate(&self) -> Result<(), BilinearLowerError> {
        if self.allow_tensor_rank_search {
            return Err(BilinearLowerError::ComplexityFloorViolation {
                reason: "compile-time tensor-rank search is forbidden (NP-hard)",
            });
        }
        if self.allow_border_rank {
            return Err(BilinearLowerError::ComplexityFloorViolation {
                reason: "border-rank (eps -> 0) degenerations are numerically unstable and forbidden",
            });
        }
        if self.strassen_crossover_n < 2 {
            return Err(BilinearLowerError::ComplexityFloorViolation {
                reason: "Strassen crossover dimension must be >= 2",
            });
        }
        if self.strassen_crossover_n > MAX_ZED_COLLECTION_LEN {
            return Err(BilinearLowerError::ComplexityFloorViolation {
                reason: "galactic crossover exceeding 2^48 collection limit is forbidden",
            });
        }
        Ok(())
    }
}

/// Reason a matrix multiplication remained schoolbook rather than rewriting to Strassen.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SchoolbookReason {
    /// Problem dimension `problem_size < strassen_crossover_n`.
    BelowEquivalentCrossover,
}

/// Verified `FPTaylor` certificate bundle proving `@approx` float Strassen–Winograd
/// meets the declared error budget across all 4 output entries `c0..c3`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FloatStrassenCertBundle {
    /// Verified float format (`F32` or `F64`).
    pub format: FpFormat,
    /// Underlying `BilinearCert` canonical digest.
    pub bilinear_cert_digest: Digest,
    /// Independently replayed `FpTaylorCert` for each of the 4 output entries `c0..c3`.
    pub entry_certs: [FpTaylorCert; 4],
    /// Worst-case proved absolute rounding error across `c0..c3`.
    pub max_abs_error: Rat,
    /// Worst-case proved relative rounding error across `c0..c3` (when `0 ∉ C_ij` for all 4).
    pub max_rel_error: Option<Rat>,
    /// Framed BLAKE3 digest binding the bilinear cert and all 4 `FpTaylorCert`s.
    pub bundle_digest: [u8; 32],
}

/// Certified bilinear lowering decision returned by [`crate::bilinear_lower::verify_and_lower_bilinear`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BilinearLoweringDecision {
    /// Certified rewrite to the checked-in `BilinearCert` scheme.
    LowerToScheme {
        /// Selected bilinear scheme.
        scheme: BilinearSchemeKind,
        /// Canonical `Domain::Cert` BLAKE3 digest from `zed_verify::verify_bilinear_cert`.
        cert_digest: Digest,
        /// Verified bilinear rank `R`.
        rank_count: u32,
        /// Verified positive exact scale/denominator `D`.
        scale_denom: Int,
        /// Ring validity scope returned by `zed-verify`.
        ring_scope: RingScope,
        /// Present iff lowered for `@approx` IEEE float with `FPTaylor` proof bundle.
        float_bundle: Option<Box<FloatStrassenCertBundle>>,
        /// Canonical BLAKE3 digest over the full lowering decision.
        decision_digest: [u8; 32],
    },
    /// Stayed on schoolbook `O(n^3)` multiplication (below `@equivalent` crossover).
    KeepSchoolbook {
        /// Exact reason schoolbook was kept.
        reason: SchoolbookReason,
        /// Matrix dimension `n`.
        problem_size: u64,
        /// Configured `@equivalent` crossover threshold.
        crossover_n: u64,
        /// Canonical BLAKE3 digest over the decision.
        decision_digest: [u8; 32],
    },
}

/// Fail-closed validation and verification errors for bilinear lowering.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum BilinearLowerError {
    /// Independent `zed-verify::verify_bilinear_cert` replay rejected the certificate.
    #[error("BilinearCert verification failed: {0}")]
    CertVerification(#[from] BilinearError),
    /// Independent `zed-verify::fptaylor` verification rejected float Strassen.
    #[error("FPTaylor verification failed: {0}")]
    FpTaylorVerification(#[from] FpTaylorError),
    /// Exact scheme requires invertible scale `D` not supported by target carrier.
    #[error(
        "scheme {scheme:?} requires invertible/exact scale {required_scale}, incompatible with carrier"
    )]
    RingIncompatibility {
        /// Rejected bilinear scheme.
        scheme: BilinearSchemeKind,
        /// Required positive denominator `D`.
        required_scale: Int,
    },
    /// Strict IEEE float forbids silent fast bilinear / Strassen rewrites by default.
    #[error(
        "strict IEEE float carrier forbids silent bilinear rewrite `{scheme:?}`; \
         explicit @approx + FPTaylor required"
    )]
    StrictFloatForbidden {
        /// Rejected bilinear scheme.
        scheme: BilinearSchemeKind,
    },
    /// `@approx` float lowering only supports Strassen–Winograd `F32`/`F64` tiles.
    #[error("@approx float bilinear lowering does not support scheme {scheme:?}")]
    ApproxFloatUnsupportedScheme {
        /// Rejected scheme.
        scheme: BilinearSchemeKind,
    },
    /// `@approx` float format must be IEEE `F32` or `F64`.
    #[error("@approx float Strassen requires FpFormat::F32 or FpFormat::F64, got {format:?}")]
    UnsupportedFloatFormat {
        /// Rejected format.
        format: FpFormat,
    },
    /// `@approx` budget is below the carrier unit roundoff `u` (`2^-24` or `2^-53`) or non-positive.
    #[error("@approx budget for {format:?} must be strictly positive and >= unit roundoff u")]
    BudgetBelowUnitRoundoff {
        /// Float carrier format.
        format: FpFormat,
    },
    /// `@cryptosafe` forbids approximate float bilinear shortcuts.
    #[error("@cryptosafe forbids @approx floating-point bilinear lowering")]
    CryptosafeApproxForbidden,
    /// Policy violated Zed's hard complexity floors (tensor-rank search, border-rank, galactic crossover).
    #[error("complexity-floor violation: {reason}")]
    ComplexityFloorViolation {
        /// Exact policy refusal reason.
        reason: &'static str,
    },
    /// Invalid problem size (`< 2` or `> 2^48`).
    #[error("invalid bilinear problem size {size} (must be in 2..=2^48)")]
    InvalidProblemSize {
        /// Rejected problem size.
        size: u64,
    },
}
