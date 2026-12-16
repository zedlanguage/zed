//! Bank-conflict-free GF(2) bit-swizzle descriptors, stack-only `O(W^2)` GF(2)
//! Gauss-Jordan invertibility verification, and Catalog Entry 10 certificates
//! (`design/04-05 §8.4`, `design/03-03 §3.2`).

#![forbid(unsafe_code)]

use std::fmt;

use zed_intern::Interner;
use zed_num::Int;

use crate::remap::{
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirWitnessDetail, is_zir_diagonal_identity, verify_zir_gf2_inverse,
};
use crate::remap_hash::hash_cert_canonical;

use super::LayoutError;

/// Maximum GF(2) swizzle bit-width (`W <= 64`).
pub const MAX_LAYOUT_SWIZZLE_BITS: u8 = 64;

/// CuTe-style XOR bit-swizzle specification `swizzle(bits, base, shift)` over `width_bits`:
/// `y = x ^ ((x >> shift) & (((1 << bits) - 1) << base))`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SwizzleSpec {
    /// Number of swizzled bits (`1 <= bits <= width_bits <= 64`).
    pub bits: u8,
    /// Destination LSB position (`base + bits <= width_bits`).
    pub base: u8,
    /// Right-shift from source bits into destination bits (`shift >= bits` for disjointness).
    pub shift: u8,
    /// Bit width of the swizzled inner tile address space (`1 <= width_bits <= 64`).
    pub width_bits: u8,
}

impl SwizzleSpec {
    /// Validates and constructs a disjoint-range bank-conflict-free `SwizzleSpec`.
    pub fn new(bits: u8, base: u8, shift: u8, width_bits: u8) -> Result<Self, LayoutError> {
        if !(1..=MAX_LAYOUT_SWIZZLE_BITS).contains(&width_bits) {
            return Err(LayoutError::InvalidSwizzle {
                reason: format!("swizzle width `{width_bits}` must lie in 1..=64"),
            });
        }
        if bits == 0 || u16::from(base) + u16::from(bits) > u16::from(width_bits) {
            return Err(LayoutError::InvalidSwizzle {
                reason: format!(
                    "swizzle field bits={bits}, base={base} out of range for width {width_bits}"
                ),
            });
        }
        if shift < bits {
            return Err(LayoutError::InvalidSwizzle {
                reason: format!(
                    "swizzle shift `{shift}` must be >= bits `{bits}` for disjoint bijective XOR ranges"
                ),
            });
        }
        if u16::from(base) + u16::from(shift) + u16::from(bits) > u16::from(width_bits) {
            return Err(LayoutError::InvalidSwizzle {
                reason: format!(
                    "swizzle source bits [{}, {}) exceed declared width {width_bits}",
                    u16::from(base) + u16::from(shift),
                    u16::from(base) + u16::from(shift) + u16::from(bits)
                ),
            });
        }
        Ok(Self {
            bits,
            base,
            shift,
            width_bits,
        })
    }

    /// Builds exact GF(2) column basis masks for `self`.
    #[must_use]
    pub fn basis_masks(self) -> Vec<u64> {
        let width = self.width_bits.min(MAX_LAYOUT_SWIZZLE_BITS);
        let wmask = width_mask(width);
        let field_mask = if self.base < MAX_LAYOUT_SWIZZLE_BITS {
            (width_mask(self.bits) << self.base) & wmask
        } else {
            0
        };
        let mut out = Vec::with_capacity(usize::from(width));
        for j in 0..usize::from(width) {
            let x = 1u64 << j;
            let shifted = if self.shift < MAX_LAYOUT_SWIZZLE_BITS {
                x >> self.shift
            } else {
                0
            };
            out.push((x ^ (shifted & field_mask)) & wmask);
        }
        out
    }
}

impl fmt::Display for SwizzleSpec {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "swizzle(bits={}, base={}, shift={}, width={})",
            self.bits, self.base, self.shift, self.width_bits
        )
    }
}

/// Verified GF(2)-bijective swizzle attached to a [`super::ZirLayout`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct LayoutSwizzle {
    /// Original parametric specification when built from `swizzle(bits, base, shift)`.
    pub spec: Option<SwizzleSpec>,
    /// Inner swizzle bit width `1..=64`.
    pub width_bits: u8,
    /// Verified full-rank forward GF(2) column basis masks.
    pub basis_masks: Vec<u64>,
    /// Verified exact inverse GF(2) column basis masks.
    pub inverse_masks: Vec<u64>,
    /// `true` iff `basis_masks` is the diagonal identity matrix (so `is_affine() == true`).
    pub is_identity: bool,
}

impl LayoutSwizzle {
    /// Validates `spec`, runs stack-only GF(2) Gauss-Jordan elimination, and builds a verified swizzle.
    pub fn from_spec(spec: SwizzleSpec) -> Result<Self, LayoutError> {
        let _ = SwizzleSpec::new(spec.bits, spec.base, spec.shift, spec.width_bits)?;
        let masks = spec.basis_masks();
        let mut sw = Self::from_gf2_masks(spec.width_bits, masks)?;
        sw.spec = Some(spec);
        Ok(sw)
    }

    /// Validates arbitrary GF(2) basis masks over `1..=64` via exact stack-only `O(W^2)` elimination.
    pub fn from_gf2_masks(width_bits: u8, basis_masks: Vec<u64>) -> Result<Self, LayoutError> {
        let solved = solve_layout_gf2_stack(width_bits, &basis_masks)?;
        if solved.rank != width_bits {
            return Err(LayoutError::RankDeficientSwizzle {
                width_bits,
                rank: solved.rank,
                kernel_vec: solved.kernel_vec,
            });
        }
        let inverse_masks = solved.inverse_cols[..usize::from(width_bits)].to_vec();
        if !verify_zir_gf2_inverse(width_bits, &basis_masks, &inverse_masks) {
            return Err(LayoutError::InvalidSwizzle {
                reason: "GF(2) inverse replay check failed".to_owned(),
            });
        }
        let is_identity = is_zir_diagonal_identity(width_bits, &basis_masks);
        Ok(Self {
            spec: None,
            width_bits,
            basis_masks,
            inverse_masks,
            is_identity,
        })
    }

    /// Re-verifies full GF(2) rank, inverse replay, `is_identity` honesty, and `spec` consistency.
    pub fn validate(&self) -> Result<(), LayoutError> {
        if let Some(sp) = self.spec {
            let _ = SwizzleSpec::new(sp.bits, sp.base, sp.shift, sp.width_bits)?;
            if sp.width_bits != self.width_bits || sp.basis_masks() != self.basis_masks {
                return Err(LayoutError::InvalidSwizzle {
                    reason: "swizzle basis_masks diverge from declared SwizzleSpec".to_owned(),
                });
            }
        }
        let solved = solve_layout_gf2_stack(self.width_bits, &self.basis_masks)?;
        if solved.rank != self.width_bits {
            return Err(LayoutError::RankDeficientSwizzle {
                width_bits: self.width_bits,
                rank: solved.rank,
                kernel_vec: solved.kernel_vec,
            });
        }
        if !verify_zir_gf2_inverse(self.width_bits, &self.basis_masks, &self.inverse_masks) {
            return Err(LayoutError::InvalidSwizzle {
                reason: "GF(2) inverse replay check failed".to_owned(),
            });
        }
        if self.is_identity != is_zir_diagonal_identity(self.width_bits, &self.basis_masks) {
            return Err(LayoutError::InvalidSwizzle {
                reason: "GF(2) swizzle `is_identity` flag contradicts basis_masks".to_owned(),
            });
        }
        Ok(())
    }

    /// Returns `true` iff this swizzle is the diagonal identity (safe for affine stride stepping).
    #[must_use]
    pub const fn is_affine(&self) -> bool {
        self.is_identity
    }

    /// Applies the forward GF(2) swizzle to the low `width_bits` bits of `offset`.
    #[must_use]
    pub fn apply(&self, offset: u64) -> u64 {
        let wmask = width_mask(self.width_bits);
        let lo = offset & wmask;
        let hi = offset & !wmask;
        hi | apply_gf2_masks(lo, &self.basis_masks)
    }

    /// Applies the exact inverse GF(2) swizzle (`apply_inverse(apply(x)) == x`).
    #[must_use]
    pub fn apply_inverse(&self, swizzled: u64) -> u64 {
        let wmask = width_mask(self.width_bits);
        let lo = swizzled & wmask;
        let hi = swizzled & !wmask;
        hi | apply_gf2_masks(lo, &self.inverse_masks)
    }

    /// Applies the forward swizzle to a non-negative `Int` offset.
    pub fn apply_int(&self, offset: &Int) -> Result<Int, LayoutError> {
        let raw = int_to_u64_nonneg(offset)?;
        Ok(Int::from(self.apply(raw)))
    }

    /// Emits a canonical Witness Catalog Entry 10 [`ZirInjectivityCert`] for this swizzle.
    #[must_use]
    pub fn to_injectivity_cert(&self, outer_affine: Option<(Int, Int)>) -> ZirInjectivityCert {
        let mut cert = ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::BitSwizzleAffine,
            invertibility: ZirEdgeInvertibility::Bijective,
            requires_collision_atom: false,
            digest: zed_hash::Digest::ZERO,
            detail: ZirWitnessDetail::BitSwizzle {
                width_bits: self.width_bits,
                basis_masks: self.basis_masks.clone(),
                inverse_masks: self.inverse_masks.clone(),
                outer_affine,
            },
            sub_witnesses: Vec::new(),
        };
        cert.digest = hash_cert_canonical(&cert, &Interner::new());
        cert
    }
}

/// Outcome of stack-only `O(W^2)` GF(2) Gauss-Jordan elimination (`0` heap bytes).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LayoutGf2Solve {
    /// Swizzle bit width (`1..=64`).
    pub width_bits: u8,
    /// Matrix rank over GF(2) (`rank == width_bits` iff invertible).
    pub rank: u8,
    /// Minimal nonzero kernel collision vector when `rank < width_bits` (`0` when full rank).
    pub kernel_vec: u64,
    /// Exact inverse column masks in `0..width_bits` when full rank.
    pub inverse_cols: [u64; 64],
}

fn validate_gf2_basis(width_bits: u8, basis_masks: &[u64]) -> Result<usize, LayoutError> {
    if !(1..=MAX_LAYOUT_SWIZZLE_BITS).contains(&width_bits) {
        return Err(LayoutError::InvalidSwizzle {
            reason: format!("GF(2) width `{width_bits}` must lie in 1..=64"),
        });
    }
    let w = usize::from(width_bits);
    if basis_masks.len() != w {
        return Err(LayoutError::InvalidSwizzle {
            reason: format!(
                "GF(2) basis mask count `{}` != width `{width_bits}`",
                basis_masks.len()
            ),
        });
    }
    let excess = !width_mask(width_bits);
    if basis_masks.iter().any(|&m| (m & excess) != 0) {
        return Err(LayoutError::InvalidSwizzle {
            reason: "GF(2) basis mask sets bits outside declared width".to_owned(),
        });
    }
    Ok(w)
}

/// Stack-only `O(W^2)` GF(2) Gauss-Jordan elimination allocating strictly `0` heap bytes.
pub fn solve_layout_gf2_stack(
    width_bits: u8,
    basis_masks: &[u64],
) -> Result<LayoutGf2Solve, LayoutError> {
    let w = validate_gf2_basis(width_bits, basis_masks)?;
    let (mut mat, mut inv) = ([0u64; 64], [0u64; 64]);
    for r in 0..w {
        inv[r] = 1u64 << r;
        let mut row = 0u64;
        for (c, &col_mask) in basis_masks.iter().enumerate() {
            row |= ((col_mask >> r) & 1) << c;
        }
        mat[r] = row;
    }
    let (mut pivot_row, mut pivot_col, mut pivot_mask) = (0usize, [usize::MAX; 64], 0u64);
    for col in 0..w {
        if let Some(r) = (pivot_row..w).find(|&r| ((mat[r] >> col) & 1) == 1) {
            mat.swap(pivot_row, r);
            inv.swap(pivot_row, r);
            let (pm, pi) = (mat[pivot_row], inv[pivot_row]);
            for other in 0..w {
                if other != pivot_row && ((mat[other] >> col) & 1) == 1 {
                    mat[other] ^= pm;
                    inv[other] ^= pi;
                }
            }
            pivot_col[pivot_row] = col;
            pivot_mask |= 1u64 << col;
            pivot_row += 1;
        }
    }
    if pivot_row == w {
        let mut inverse_cols = [0u64; 64];
        for (i, &row_bits) in inv[..w].iter().enumerate() {
            let mut bits = row_bits;
            while bits != 0 {
                let j = bits.trailing_zeros() as usize;
                inverse_cols[j] |= 1u64 << i;
                bits &= bits - 1;
            }
        }
        return Ok(LayoutGf2Solve {
            width_bits,
            rank: width_bits,
            kernel_vec: 0,
            inverse_cols,
        });
    }
    let free_col = (0..w).find(|&c| ((pivot_mask >> c) & 1) == 0).unwrap_or(0);
    let mut kernel_vec = 1u64 << free_col;
    for r in 0..pivot_row {
        if ((mat[r] >> free_col) & 1) == 1 {
            kernel_vec |= 1u64 << pivot_col[r];
        }
    }
    Ok(LayoutGf2Solve {
        width_bits,
        rank: pivot_row as u8,
        kernel_vec,
        inverse_cols: [0u64; 64],
    })
}

/// Bitmask covering the lowest `width_bits` bits (`0 -> 0`, `64 -> u64::MAX`).
#[must_use]
pub const fn width_mask(width_bits: u8) -> u64 {
    if width_bits == 0 {
        0
    } else if width_bits >= MAX_LAYOUT_SWIZZLE_BITS {
        u64::MAX
    } else {
        (1u64 << width_bits) - 1
    }
}

/// Evaluates the GF(2)-linear map defined by column basis `masks` at `x` (`0` heap bytes).
#[must_use]
pub fn apply_gf2_masks(mut x: u64, masks: &[u64]) -> u64 {
    let mut acc = 0u64;
    while x != 0 {
        let j = x.trailing_zeros() as usize;
        if let Some(&m) = masks.get(j) {
            acc ^= m;
        }
        x &= x - 1;
    }
    acc
}

fn int_to_u64_nonneg(value: &Int) -> Result<u64, LayoutError> {
    if value.is_negative() {
        return Err(LayoutError::NegativeDimension {
            value: value.clone(),
        });
    }
    let raw = value.to_u64().ok_or_else(|| LayoutError::InvalidSwizzle {
        reason: format!("offset `{value}` exceeds 64-bit swizzle domain"),
    })?;
    Ok(raw)
}
