//! Executable algebraic and I/O complexity-floor policy validator
//! (`R7-00/zed-opt-strategy`, `design/05-03 §5, §6.1`).
//!
//! Enforces Zed's normative linear-algebra and polynomial-convolution floors:
//! 1. **Kerr's `Omega(n^3)` semiring lower bound** when additive inverses are absent,
//! 2. **Strict IEEE 754 `matmul` `Theta(n^3)` default** (bilinear rewrites strictly
//!    gated on checked-in `BilinearCert` + exact-ring `@equivalent` or explicit
//!    `@approx` + `FPTaylor`),
//! 3. **Hong–Kung `Omega(n^3 / sqrt(M))` cache/register tiling** as primary I/O lever,
//! 4. **Exact `O(n log n)` NTT + CRT convolution** over `Int`/`Rat`,
//! 5. **Hard rejection** of compile-time NP-hard tensor-rank search, border-rank
//!    `eps -> 0` degenerations, and galactic crossovers above `2^48`.

#![forbid(unsafe_code)]

use thiserror::Error;

/// Maximum spec-admissible materialized collection size exponent (`2^48`).
pub const MAX_COLLECTION_LOG2: u8 = 48;

/// Normative algebraic and I/O complexity-floor policy for `zed-opt`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ComplexityFloorSpec {
    /// Spec maximum materialized collection size exponent (`2^48`).
    pub max_collection_log2: u8,
    /// Enforces Kerr's `Omega(n^3)` cyclic ringless semiring lower bound.
    pub semiring_kerr_cubic_floor: bool,
    /// Keeps strict IEEE 754 `matmul` at `Theta(n^3)` without `@approx` + `FPTaylor`.
    pub strict_ieee_matmul_cubic_default: bool,
    /// Prioritizes Hong–Kung `Omega(n^3 / sqrt(M))` hierarchical cache/register tiling.
    pub hong_kung_cache_tiling_primary: bool,
    /// Hard-forbids compile-time NP-hard tensor-rank search.
    pub forbid_tensor_rank_search: bool,
    /// Hard-forbids border-rank (`eps -> 0`) approximate degenerations.
    pub forbid_border_rank_degeneration: bool,
    /// Hard-forbids galactic asymptotic crossovers exceeding `2^48`.
    pub forbid_galactic_crossover_above_bound: bool,
}

/// Canonical complexity-floor specification enforced across all `zed-opt` pipelines.
pub const CANONICAL_OPT_COMPLEXITY_FLOOR: ComplexityFloorSpec = ComplexityFloorSpec {
    max_collection_log2: MAX_COLLECTION_LOG2,
    semiring_kerr_cubic_floor: true,
    strict_ieee_matmul_cubic_default: true,
    hong_kung_cache_tiling_primary: true,
    forbid_tensor_rank_search: true,
    forbid_border_rank_degeneration: true,
    forbid_galactic_crossover_above_bound: true,
};

/// Exhaustive algebraic/linear-algebra lowering proposal checked by
/// [`validate_complexity_floor`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum AlgebraicRewriteKind {
    /// Cyclic semiring closure (`X = B + A*X`) on an SCC of dimension `scc_dim`.
    SemiringClosure {
        /// Actual SCC dimension `c`.
        scc_dim: usize,
        /// Configured Kerr `O(c^3)` dimension ceiling.
        max_scc_dim: usize,
        /// Whether the carrier forms a ring with additive inverses.
        has_additive_inverse: bool,
    },
    /// Default strict IEEE 754 `Theta(n^3)` matrix multiplication (cache-blocked).
    StrictIeeeMatmul,
    /// Finite bilinear contraction scheme (e.g., Strassen/Gauss/Karatsuba/Toom-Cook).
    FastBilinearMatmul {
        /// `true` for exact `Int`/`Rat` rings; `false` for IEEE floating point.
        exact_ring: bool,
        /// Checked-in `BilinearCert` verified by `zed-verify`.
        has_bilinear_cert: bool,
        /// Checked-in `@equivalent` crossover manifest present (required for exact rings).
        has_equivalent_crossover: bool,
        /// Explicit `@approx(...)` + `FPTaylor` bound proved (required for floats).
        has_approx_and_fptaylor: bool,
        /// Base-2 logarithm of the crossover dimension (`<= 48`).
        log2_crossover: u8,
    },
    /// Exact NTT + CRT integer/rational discrete convolution (`O(n log n)`).
    ExactNttCrtConvolution {
        /// Base-2 logarithm of transform length (`<= 48`).
        n_log2: u8,
        /// Operand carrier is exact `Int` or `Rat`.
        exact_int_or_rat: bool,
        /// Prime product exceeds `2 * n * M_a * M_b` without overflow.
        crt_modulus_bits_sufficient: bool,
    },
    /// Hierarchical Hong–Kung cache/register tiling and swizzled layout lowering.
    HongKungCacheBlocking {
        /// Static tile edge length (`>= 1`).
        tile_dim: u32,
        /// `true` iff addressing obeys either `is_affine == true` or exact two-level XOR swizzle.
        is_affine_or_exact_swizzle: bool,
    },
    /// Explicitly forbidden: compile-time NP-hard tensor-rank search.
    CompileTimeTensorRankSearch,
    /// Explicitly forbidden: approximate border-rank (`eps -> 0`) degeneration.
    BorderRankDegeneration,
    /// Asymptotic galactic matrix-multiplication crossover at `2^log2_crossover`.
    GalacticAsymptoticCrossover {
        /// Base-2 logarithm of crossover dimension.
        log2_crossover: u8,
    },
}

/// Fail-closed violation returned by [`validate_complexity_floor`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ComplexityFloorError {
    /// Kerr `max_scc_dim` ceiling must be at least 1.
    #[error("Kerr semiring max_scc_dim cap must be at least 1")]
    InvalidKerrCap,
    /// Ringless semiring SCC dimension exceeded the configured Kerr `O(c^3)` cap.
    #[error("ringless semiring SCC dim {scc_dim} exceeds Kerr cap {max_scc_dim}")]
    KerrSemiringSccExceeded {
        /// Observed cyclic SCC dimension.
        scc_dim: usize,
        /// Configured Kerr cap.
        max_scc_dim: usize,
    },
    /// Fast bilinear contraction requires a checked-in `BilinearCert`.
    #[error("fast bilinear matmul rewrite requires a verified BilinearCert")]
    MissingBilinearCert,
    /// Exact-ring fast bilinear contraction requires a checked-in `@equivalent` crossover.
    #[error("exact-ring bilinear matmul rewrite requires a checked-in @equivalent crossover")]
    MissingExactRingEquivalentCrossover,
    /// Floating-point bilinear contraction is forbidden under strict IEEE default without `@approx` + `FPTaylor`.
    #[error("strict IEEE 754 matmul forbids bilinear rewrite without @approx and FPTaylor proof")]
    StrictIeeeMatmulForbiddenWithoutApproxAndFpTaylor,
    /// Crossover dimension exceeded Zed's `2^48` collection bound.
    #[error("crossover 2^{log2_crossover} exceeds collection bound 2^{max_collection_log2}")]
    GalacticCrossoverExceedsCollectionBound {
        /// Requested crossover exponent.
        log2_crossover: u8,
        /// Policy collection bound exponent.
        max_collection_log2: u8,
    },
    /// NTT + CRT convolution rejected due to non-exact carrier, insufficient primes, or bound overflow.
    #[error("NTT+CRT convolution rejected: {reason}")]
    InvalidNttCrtConvolution {
        /// Exact fail-closed reason.
        reason: &'static str,
    },
    /// Hong–Kung cache blocking rejected due to zero tile dimension or uncertified non-affine stride.
    #[error("Hong-Kung cache blocking rejected: {reason}")]
    InvalidCacheBlockingTile {
        /// Exact fail-closed reason.
        reason: &'static str,
    },
    /// Compile-time NP-hard tensor-rank search is strictly forbidden.
    #[error("compile-time NP-hard tensor-rank search is forbidden")]
    ForbiddenTensorRankSearch,
    /// Border-rank (`eps -> 0`) approximate degeneration is strictly forbidden.
    #[error("border-rank (eps -> 0) degeneration is forbidden")]
    ForbiddenBorderRankDegeneration,
}

const fn effective_collection_bound(policy: &ComplexityFloorSpec) -> u8 {
    if policy.max_collection_log2 < MAX_COLLECTION_LOG2 {
        policy.max_collection_log2
    } else {
        MAX_COLLECTION_LOG2
    }
}

const fn check_fast_bilinear(
    policy: &ComplexityFloorSpec,
    exact_ring: bool,
    has_bilinear_cert: bool,
    has_equivalent_crossover: bool,
    has_approx_and_fptaylor: bool,
    log2_crossover: u8,
) -> Result<(), ComplexityFloorError> {
    if !has_bilinear_cert {
        return Err(ComplexityFloorError::MissingBilinearCert);
    }
    let bound = effective_collection_bound(policy);
    if log2_crossover > bound {
        return Err(
            ComplexityFloorError::GalacticCrossoverExceedsCollectionBound {
                log2_crossover,
                max_collection_log2: bound,
            },
        );
    }
    if exact_ring {
        if !has_equivalent_crossover {
            return Err(ComplexityFloorError::MissingExactRingEquivalentCrossover);
        }
    } else if policy.strict_ieee_matmul_cubic_default && !has_approx_and_fptaylor {
        return Err(ComplexityFloorError::StrictIeeeMatmulForbiddenWithoutApproxAndFpTaylor);
    }
    Ok(())
}

const fn check_ntt_crt(
    policy: &ComplexityFloorSpec,
    n_log2: u8,
    exact_int_or_rat: bool,
    crt_modulus_bits_sufficient: bool,
) -> Result<(), ComplexityFloorError> {
    if !exact_int_or_rat {
        return Err(ComplexityFloorError::InvalidNttCrtConvolution {
            reason: "NTT+CRT requires exact Int or Rat carrier",
        });
    }
    if !crt_modulus_bits_sufficient {
        return Err(ComplexityFloorError::InvalidNttCrtConvolution {
            reason: "CRT prime product does not exceed 2*n*M_a*M_b",
        });
    }
    let bound = effective_collection_bound(policy);
    if n_log2 > bound {
        return Err(ComplexityFloorError::InvalidNttCrtConvolution {
            reason: "transform length exceeds 2^48 collection bound",
        });
    }
    Ok(())
}

const fn check_cache_blocking(
    tile_dim: u32,
    is_affine_or_exact_swizzle: bool,
) -> Result<(), ComplexityFloorError> {
    if tile_dim == 0 {
        return Err(ComplexityFloorError::InvalidCacheBlockingTile {
            reason: "tile_dim must be at least 1",
        });
    }
    if !is_affine_or_exact_swizzle {
        return Err(ComplexityFloorError::InvalidCacheBlockingTile {
            reason: "requires cert.is_affine==true or exact two-level affine+XOR swizzle",
        });
    }
    Ok(())
}

/// Strictly `O(1)` zero-allocation complexity-floor validator enforcing
/// Kerr, Hong–Kung, strict IEEE 754, NTT+CRT, and anti-galactic invariants.
pub const fn validate_complexity_floor(
    policy: &ComplexityFloorSpec,
    proposal: AlgebraicRewriteKind,
) -> Result<(), ComplexityFloorError> {
    match proposal {
        AlgebraicRewriteKind::SemiringClosure {
            scc_dim,
            max_scc_dim,
            has_additive_inverse,
        } => {
            if max_scc_dim == 0 {
                return Err(ComplexityFloorError::InvalidKerrCap);
            }
            if policy.semiring_kerr_cubic_floor && !has_additive_inverse && scc_dim > max_scc_dim {
                return Err(ComplexityFloorError::KerrSemiringSccExceeded {
                    scc_dim,
                    max_scc_dim,
                });
            }
            Ok(())
        }
        AlgebraicRewriteKind::StrictIeeeMatmul => Ok(()),
        AlgebraicRewriteKind::FastBilinearMatmul {
            exact_ring,
            has_bilinear_cert,
            has_equivalent_crossover,
            has_approx_and_fptaylor,
            log2_crossover,
        } => check_fast_bilinear(
            policy,
            exact_ring,
            has_bilinear_cert,
            has_equivalent_crossover,
            has_approx_and_fptaylor,
            log2_crossover,
        ),
        AlgebraicRewriteKind::ExactNttCrtConvolution {
            n_log2,
            exact_int_or_rat,
            crt_modulus_bits_sufficient,
        } => check_ntt_crt(
            policy,
            n_log2,
            exact_int_or_rat,
            crt_modulus_bits_sufficient,
        ),
        AlgebraicRewriteKind::HongKungCacheBlocking {
            tile_dim,
            is_affine_or_exact_swizzle,
        } => check_cache_blocking(tile_dim, is_affine_or_exact_swizzle),
        AlgebraicRewriteKind::CompileTimeTensorRankSearch => {
            Err(ComplexityFloorError::ForbiddenTensorRankSearch)
        }
        AlgebraicRewriteKind::BorderRankDegeneration => {
            Err(ComplexityFloorError::ForbiddenBorderRankDegeneration)
        }
        AlgebraicRewriteKind::GalacticAsymptoticCrossover { log2_crossover } => {
            let bound = effective_collection_bound(policy);
            if log2_crossover > bound {
                Err(
                    ComplexityFloorError::GalacticCrossoverExceedsCollectionBound {
                        log2_crossover,
                        max_collection_log2: bound,
                    },
                )
            } else {
                Ok(())
            }
        }
    }
}

/// Convenience `O(1)` zero-allocation check against [`CANONICAL_OPT_COMPLEXITY_FLOOR`].
#[inline]
pub const fn validate_complexity_floor_canonical(
    proposal: AlgebraicRewriteKind,
) -> Result<(), ComplexityFloorError> {
    validate_complexity_floor(&CANONICAL_OPT_COMPLEXITY_FLOOR, proposal)
}
