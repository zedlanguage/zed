//! Catalog Entry 10 core: exact `O(W^2)` (`W <= 64`) stack-only GF(2)
//! Gaussian elimination and zero-allocation inverse certificate replay
//! (`#![forbid(unsafe_code)]`, zero heap allocations in solver and replay).

#![forbid(unsafe_code)]

/// Maximum supported bit width for Entry 10 GF(2) bit-swizzle maps.
pub const MAX_SWIZZLE_WIDTH: u8 = 64;

/// Outcome of stack-only `O(W^2)` GF(2) Gaussian elimination (`0` heap bytes).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Gf2SolveResult {
    /// Bit width `1..=64`.
    pub width_bits: u8,
    /// Matrix rank over GF(2) (`rank == width_bits` iff invertible).
    pub rank: u8,
    /// Minimal non-zero kernel vector `v` when `rank < width_bits` (`0` when full rank).
    pub kernel_vec: u64,
    /// Exact inverse column basis masks in slots `0..width_bits` when full rank.
    pub inverse_cols: [u64; 64],
}

impl Gf2SolveResult {
    /// Returns `true` iff the GF(2) map has full rank `width_bits`.
    #[must_use]
    pub const fn is_invertible(&self) -> bool {
        self.rank == self.width_bits
    }

    /// Returns the active inverse column masks `&inverse_cols[..width_bits]` when invertible.
    #[must_use]
    pub fn inverse_slice(&self) -> Option<&[u64]> {
        self.is_invertible()
            .then(|| &self.inverse_cols[..usize::from(self.width_bits)])
    }
}

/// Bitmask covering the lowest `width_bits` bits (`0` -> `0`, `64` -> `u64::MAX`).
#[must_use]
pub const fn width_mask(width_bits: u8) -> u64 {
    if width_bits == 0 {
        0
    } else if width_bits >= MAX_SWIZZLE_WIDTH {
        u64::MAX
    } else {
        (1u64 << width_bits) - 1
    }
}

/// Returns `true` iff `basis_masks` is the `width_bits`-bit diagonal identity matrix.
#[must_use]
pub fn is_diagonal_identity_basis(width_bits: u8, basis_masks: &[u64]) -> bool {
    let w = usize::from(width_bits);
    (1..=MAX_SWIZZLE_WIDTH).contains(&width_bits)
        && basis_masks.len() == w
        && basis_masks
            .iter()
            .enumerate()
            .all(|(j, &m)| m == (1u64 << j))
}

/// Evaluates the GF(2)-linear map defined by column basis `masks` at `x`.
#[must_use]
pub fn apply_gf2_masks(x: u64, masks: &[u64]) -> u64 {
    let mut bits = x;
    let mut acc = 0u64;
    while bits != 0 {
        let j = bits.trailing_zeros() as usize;
        if let Some(&m) = masks.get(j) {
            acc ^= m;
        }
        bits &= bits - 1;
    }
    acc
}

/// Builds column basis masks for `Swizzle(bits, base, shift)` (`r ^ ((r >> shift) & mask)`).
#[must_use]
pub fn swizzle_basis_masks(bits: u8, base: u8, shift: u8, width_bits: u8) -> Option<Vec<u64>> {
    if !(1..=MAX_SWIZZLE_WIDTH).contains(&width_bits)
        || bits == 0
        || u16::from(base) + u16::from(bits) > u16::from(width_bits)
    {
        return None;
    }
    let wmask = width_mask(width_bits);
    let field_mask = (width_mask(bits) << base) & wmask;
    let mut out = Vec::with_capacity(usize::from(width_bits));
    for j in 0..usize::from(width_bits) {
        let x = 1u64 << j;
        let shifted = if shift < 64 { x >> shift } else { 0 };
        out.push((x ^ (shifted & field_mask)) & wmask);
    }
    Some(out)
}

/// Stack-only `O(W^2)` GF(2) Gauss-Jordan solver allocating strictly `0` heap bytes.
pub fn solve_gf2_stack(
    width_bits: u8,
    basis_masks: &[u64],
) -> Result<Gf2SolveResult, &'static str> {
    let w = validate_basis(width_bits, basis_masks)?;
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
        return Ok(Gf2SolveResult {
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
    Ok(Gf2SolveResult {
        width_bits,
        rank: pivot_row as u8,
        kernel_vec,
        inverse_cols: [0u64; 64],
    })
}

/// Zero-allocation two-sided certificate replay check (`M * M^{-1} == M^{-1} * M == I_W`).
#[must_use]
pub fn verify_gf2_inverse(width_bits: u8, basis_masks: &[u64], inverse_masks: &[u64]) -> bool {
    let Ok(w) = validate_basis(width_bits, basis_masks) else {
        return false;
    };
    if validate_basis(width_bits, inverse_masks).is_err() {
        return false;
    }
    (0..w).all(|j| {
        let e = 1u64 << j;
        apply_gf2_masks(basis_masks[j], inverse_masks) == e
            && apply_gf2_masks(inverse_masks[j], basis_masks) == e
    })
}

pub(crate) fn validate_basis(width_bits: u8, basis_masks: &[u64]) -> Result<usize, &'static str> {
    if !(1..=MAX_SWIZZLE_WIDTH).contains(&width_bits) {
        return Err("GF(2) bit-swizzle width must lie in 1..=64");
    }
    let w = usize::from(width_bits);
    if basis_masks.len() != w {
        return Err("GF(2) bit-swizzle basis mask count must equal width_bits");
    }
    let excess = !width_mask(width_bits);
    if basis_masks.iter().any(|&m| (m & excess) != 0) {
        return Err("GF(2) bit-swizzle basis mask sets bits outside declared width");
    }
    Ok(w)
}
