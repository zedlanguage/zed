//! Exact-integer `O(|cert|)` replayer for finite bilinear-contraction
//! certificates (`BilinearCert`, `R6-03`).
//!
//! Independently verifies the exact sparse tensor identity
//! `D * T[i, j, k] = sum_{r=0}^{R-1} U[i, r] * V[j, r] * W[k, r]`
//! over arbitrary-precision integers [`zed_num::Int`] (`D > 0`).
//!
//! When `D == 1`, the factorization is valid over every commutative ring; when
//! `D > 1` (for example Toom-Cook 3-way with `D == 6`), it is valid over every
//! commutative ring in which `D` is invertible.

pub mod codec;

use std::collections::hash_map::Entry;

use thiserror::Error;
use zed_hash::{Digest, FastHashMap};
use zed_num::Int;

use crate::Grade;

pub use codec::{
    BILINEAR_CERT_HASH_TAG, KIND_BILINEAR_CERT, bilinear_cert_digest, decode_bilinear_cert,
    encode_bilinear_cert,
};

/// Default anti-OOM ceiling on total rank-1 scalar triple products evaluated
/// during a single [`verify_bilinear_cert`] replay.
pub const DEFAULT_MAX_PRODUCT_TERMS: u64 = 1 << 20;

/// One nonzero entry `T[i, j, k] = value` of a target bilinear tensor.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct TensorEntry {
    /// First input index (`0 <= i < dim_a`).
    pub i: u32,
    /// Second input index (`0 <= j < dim_b`).
    pub j: u32,
    /// Output index (`0 <= k < dim_c`).
    pub k: u32,
    /// Exact nonzero integer tensor coefficient.
    pub value: Int,
}

impl TensorEntry {
    /// Constructs a tensor entry from `i64` coordinates and value.
    #[must_use]
    pub fn new(i: u32, j: u32, k: u32, value: i64) -> Self {
        Self {
            i,
            j,
            k,
            value: Int::from(value),
        }
    }

    /// Coordinate key `(i, j, k)`.
    #[must_use]
    pub const fn coords(&self) -> (u32, u32, u32) {
        (self.i, self.j, self.k)
    }
}

/// One nonzero entry `M[index, rank] = value` of a sparse factor matrix (`U`,
/// `V`, or `W`).
///
/// Canonical ordering is strictly ascending by `(rank, index)` so every rank
/// forms one contiguous slice with zero auxiliary grouping allocations.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FactorEntry {
    /// Rank index (`0 <= rank < rank_count`).
    pub rank: u32,
    /// Row index (`0 <= index < dim_*`).
    pub index: u32,
    /// Exact nonzero integer factor coefficient.
    pub value: Int,
}

impl FactorEntry {
    /// Constructs a factor entry from `u32` indices and an `i64` value.
    #[must_use]
    pub fn new(rank: u32, index: u32, value: i64) -> Self {
        Self {
            rank,
            index,
            value: Int::from(value),
        }
    }
}

/// Which factor matrix failed structural validation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FactorRole {
    /// Left input factor `U` (`dim_a x rank_count`).
    U,
    /// Right input factor `V` (`dim_b x rank_count`).
    V,
    /// Output recombination factor `W` (`dim_c x rank_count`).
    W,
}

/// Commutative-ring universality guaranteed by an accepted [`BilinearCert`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RingScope {
    /// `D == 1`: holds identically over every commutative ring.
    AllCommutativeRings,
    /// `D > 1`: holds over every commutative ring where `scale` is invertible.
    RequiresInvertibleScale(Int),
}

/// Sparse exact-integer bilinear-contraction certificate witnessing
/// `scale * target[i, j, k] = sum_r u[i, r] * v[j, r] * w[k, r]`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BilinearCert {
    /// Dimension of left input vector `A`.
    pub dim_a: u32,
    /// Dimension of right input vector `B`.
    pub dim_b: u32,
    /// Dimension of output vector `C`.
    pub dim_c: u32,
    /// Number of rank-1 bilinear products `R`.
    pub rank_count: u32,
    /// Strictly positive exact integer denominator/scale `D`.
    pub scale: Int,
    /// Canonical nonzero entries of `T` in strictly ascending `(i, j, k)` order.
    pub target: Vec<TensorEntry>,
    /// Canonical nonzero entries of `U` in strictly ascending `(rank, index)` order.
    pub u: Vec<FactorEntry>,
    /// Canonical nonzero entries of `V` in strictly ascending `(rank, index)` order.
    pub v: Vec<FactorEntry>,
    /// Canonical nonzero entries of `W` in strictly ascending `(rank, index)` order.
    pub w: Vec<FactorEntry>,
}

/// Verified audit report returned by [`verify_bilinear_cert`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BilinearReport {
    /// Achieved verification grade (always [`Grade::Proved`] on acceptance).
    pub grade: Grade,
    /// Algebraic ring validity scope implied by `scale`.
    pub ring_scope: RingScope,
    /// Canonical `Domain::Cert` BLAKE3 digest of the verified certificate.
    pub cert_digest: Digest,
    /// Number of rank-1 products verified.
    pub rank_count: u32,
    /// Number of nonzero target tensor entries matched.
    pub target_nnz: usize,
    /// Total scalar triple products accumulated across all ranks.
    pub evaluated_terms: u64,
}

/// Rejection reasons of the exact-integer [`BilinearCert`] replayer.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum BilinearError {
    /// One of `dim_a`, `dim_b`, or `dim_c` is zero.
    #[error("bilinear tensor dimensions must all be positive ({dim_a}x{dim_b}->{dim_c})")]
    ZeroDimension {
        /// Left dimension.
        dim_a: u32,
        /// Right dimension.
        dim_b: u32,
        /// Output dimension.
        dim_c: u32,
    },
    /// Scale factor `D` is zero or negative.
    #[error("bilinear certificate scale D must be strictly positive")]
    NonPositiveScale,
    /// Target tensor entry at `position` has an out-of-range coordinate.
    #[error("target entry {position} coordinate ({i}, {j}, {k}) out of bounds")]
    TargetIndexOutOfRange {
        /// Zero-based position in `target`.
        position: usize,
        /// Left index.
        i: u32,
        /// Right index.
        j: u32,
        /// Output index.
        k: u32,
    },
    /// Target tensor entry at `position` carries a zero coefficient.
    #[error("target entry {position} has zero value")]
    TargetZeroEntry {
        /// Zero-based position in `target`.
        position: usize,
    },
    /// Target tensor entry at `position` is unsorted or duplicates a prior coordinate.
    #[error("target entry {position} is unsorted or duplicate")]
    TargetUnsortedOrDuplicate {
        /// Zero-based position in `target`.
        position: usize,
    },
    /// Factor matrix entry at `position` has an out-of-range rank or row index.
    #[error("factor {role:?} entry {position} (rank={rank}, index={index}) out of bounds")]
    FactorIndexOutOfRange {
        /// Factor matrix role.
        role: FactorRole,
        /// Zero-based position in factor list.
        position: usize,
        /// Offending rank index.
        rank: u32,
        /// Offending row index.
        index: u32,
    },
    /// Factor matrix entry at `position` carries a zero coefficient.
    #[error("factor {role:?} entry {position} has zero value")]
    FactorZeroEntry {
        /// Factor matrix role.
        role: FactorRole,
        /// Zero-based position in factor list.
        position: usize,
    },
    /// Factor matrix entry at `position` is unsorted or duplicates a prior `(rank, index)`.
    #[error("factor {role:?} entry {position} is unsorted or duplicate")]
    FactorUnsortedOrDuplicate {
        /// Factor matrix role.
        role: FactorRole,
        /// Zero-based position in factor list.
        position: usize,
    },
    /// Outer-product expansion exceeds the anti-OOM scalar-product budget.
    #[error("bilinear expansion requires {required} scalar products, exceeding limit {limit}")]
    ProductBudgetExceeded {
        /// Required scalar triple products (saturated on `u64` overflow).
        required: u64,
        /// Configured budget ceiling.
        limit: u64,
    },
    /// Accumulated sum disagrees with `D * T[i, j, k]` at coordinate `(i, j, k)`.
    #[error("bilinear mismatch at ({i}, {j}, {k}): expected {expected:?}, accumulated {actual:?}")]
    EntryMismatch {
        /// Left index.
        i: u32,
        /// Right index.
        j: u32,
        /// Output index.
        k: u32,
        /// Exact expected value `D * T[i, j, k]`.
        expected: Int,
        /// Exact accumulated sum `sum_r U[i, r] * V[j, r] * W[k, r]`.
        actual: Int,
    },
}

/// Verifies `cert` using [`DEFAULT_MAX_PRODUCT_TERMS`].
///
/// # Errors
/// Returns a [`BilinearError`] on any structural defect, budget overflow, or
/// exact arithmetic mismatch.
pub fn verify_bilinear_cert(cert: &BilinearCert) -> Result<BilinearReport, BilinearError> {
    verify_bilinear_cert_with_limit(cert, DEFAULT_MAX_PRODUCT_TERMS)
}

/// Verifies `cert` with an explicit ceiling `max_product_terms` on total scalar
/// triple products evaluated across all ranks.
///
/// # Errors
/// Returns a [`BilinearError`] on any structural defect, budget overflow, or
/// exact arithmetic mismatch.
pub fn verify_bilinear_cert_with_limit(
    cert: &BilinearCert,
    max_product_terms: u64,
) -> Result<BilinearReport, BilinearError> {
    validate_structure(cert)?;
    let total_terms = count_product_terms(cert, max_product_terms)?;
    let mut acc = accumulate_ranks(cert);
    compare_against_target(cert, &mut acc)?;
    let ring_scope = if cert.scale == Int::one() {
        RingScope::AllCommutativeRings
    } else {
        RingScope::RequiresInvertibleScale(cert.scale.clone())
    };
    Ok(BilinearReport {
        grade: Grade::Proved,
        ring_scope,
        cert_digest: bilinear_cert_digest(cert),
        rank_count: cert.rank_count,
        target_nnz: cert.target.len(),
        evaluated_terms: total_terms,
    })
}

fn validate_structure(cert: &BilinearCert) -> Result<(), BilinearError> {
    if cert.dim_a == 0 || cert.dim_b == 0 || cert.dim_c == 0 {
        return Err(BilinearError::ZeroDimension {
            dim_a: cert.dim_a,
            dim_b: cert.dim_b,
            dim_c: cert.dim_c,
        });
    }
    if !cert.scale.is_positive() {
        return Err(BilinearError::NonPositiveScale);
    }
    validate_target(cert)?;
    validate_factor(FactorRole::U, &cert.u, cert.rank_count, cert.dim_a)?;
    validate_factor(FactorRole::V, &cert.v, cert.rank_count, cert.dim_b)?;
    validate_factor(FactorRole::W, &cert.w, cert.rank_count, cert.dim_c)?;
    Ok(())
}

fn validate_target(cert: &BilinearCert) -> Result<(), BilinearError> {
    let mut prev: Option<(u32, u32, u32)> = None;
    for (position, entry) in cert.target.iter().enumerate() {
        if entry.i >= cert.dim_a || entry.j >= cert.dim_b || entry.k >= cert.dim_c {
            return Err(BilinearError::TargetIndexOutOfRange {
                position,
                i: entry.i,
                j: entry.j,
                k: entry.k,
            });
        }
        if entry.value.is_zero() {
            return Err(BilinearError::TargetZeroEntry { position });
        }
        let coords = entry.coords();
        if prev.is_some_and(|p| coords <= p) {
            return Err(BilinearError::TargetUnsortedOrDuplicate { position });
        }
        prev = Some(coords);
    }
    Ok(())
}

fn validate_factor(
    role: FactorRole,
    entries: &[FactorEntry],
    rank_count: u32,
    dim: u32,
) -> Result<(), BilinearError> {
    let mut prev: Option<(u32, u32)> = None;
    for (position, entry) in entries.iter().enumerate() {
        if entry.rank >= rank_count || entry.index >= dim {
            return Err(BilinearError::FactorIndexOutOfRange {
                role,
                position,
                rank: entry.rank,
                index: entry.index,
            });
        }
        if entry.value.is_zero() {
            return Err(BilinearError::FactorZeroEntry { role, position });
        }
        let key = (entry.rank, entry.index);
        if prev.is_some_and(|p| key <= p) {
            return Err(BilinearError::FactorUnsortedOrDuplicate { role, position });
        }
        prev = Some(key);
    }
    Ok(())
}

fn next_rank_slice<'a>(
    entries: &'a [FactorEntry],
    cursor: &mut usize,
    rank: u32,
) -> &'a [FactorEntry] {
    while *cursor < entries.len() && entries[*cursor].rank < rank {
        *cursor += 1;
    }
    let start = *cursor;
    while *cursor < entries.len() && entries[*cursor].rank == rank {
        *cursor += 1;
    }
    &entries[start..*cursor]
}

fn count_product_terms(cert: &BilinearCert, limit: u64) -> Result<u64, BilinearError> {
    let (mut iu, mut iv, mut iw) = (0usize, 0usize, 0usize);
    let mut total: u64 = 0;
    while iu < cert.u.len() && iv < cert.v.len() && iw < cert.w.len() {
        let rank = cert.u[iu].rank.max(cert.v[iv].rank).max(cert.w[iw].rank);
        let us = next_rank_slice(&cert.u, &mut iu, rank);
        let vs = next_rank_slice(&cert.v, &mut iv, rank);
        let ws = next_rank_slice(&cert.w, &mut iw, rank);
        let prod = (us.len() as u64)
            .saturating_mul(vs.len() as u64)
            .saturating_mul(ws.len() as u64);
        total = total.saturating_add(prod);
        if total > limit {
            return Err(BilinearError::ProductBudgetExceeded {
                required: total,
                limit,
            });
        }
    }
    Ok(total)
}

fn accumulate_ranks(cert: &BilinearCert) -> FastHashMap<(u32, u32, u32), Int> {
    let mut acc: FastHashMap<(u32, u32, u32), Int> =
        FastHashMap::with_capacity_and_hasher(cert.target.len(), Default::default());
    let (mut iu, mut iv, mut iw) = (0usize, 0usize, 0usize);
    while iu < cert.u.len() && iv < cert.v.len() && iw < cert.w.len() {
        let rank = cert.u[iu].rank.max(cert.v[iv].rank).max(cert.w[iw].rank);
        let us = next_rank_slice(&cert.u, &mut iu, rank);
        let vs = next_rank_slice(&cert.v, &mut iv, rank);
        let ws = next_rank_slice(&cert.w, &mut iw, rank);
        if us.is_empty() || vs.is_empty() || ws.is_empty() {
            continue;
        }
        for ue in us {
            for ve in vs {
                let uv = ue.value.mul(&ve.value);
                for we in ws {
                    let prod = uv.mul(&we.value);
                    let key = (ue.index, ve.index, we.index);
                    match acc.entry(key) {
                        Entry::Occupied(mut occ) => {
                            let sum = occ.get().add(&prod);
                            if sum.is_zero() {
                                occ.remove();
                            } else {
                                *occ.get_mut() = sum;
                            }
                        }
                        Entry::Vacant(vac) => {
                            vac.insert(prod);
                        }
                    }
                }
            }
        }
    }
    acc
}

fn compare_against_target(
    cert: &BilinearCert,
    acc: &mut FastHashMap<(u32, u32, u32), Int>,
) -> Result<(), BilinearError> {
    for entry in &cert.target {
        let expected = cert.scale.mul(&entry.value);
        let actual = acc.remove(&entry.coords()).unwrap_or_else(Int::zero);
        if actual != expected {
            return Err(BilinearError::EntryMismatch {
                i: entry.i,
                j: entry.j,
                k: entry.k,
                expected,
                actual,
            });
        }
    }
    if let Some(((i, j, k), actual)) = acc.iter().min_by_key(|&(coords, _)| *coords) {
        return Err(BilinearError::EntryMismatch {
            i: *i,
            j: *j,
            k: *k,
            expected: Int::zero(),
            actual: actual.clone(),
        });
    }
    Ok(())
}
