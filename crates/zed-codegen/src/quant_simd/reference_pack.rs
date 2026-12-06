//! Packed quantized weight encoders and T-MAC split-`i16` dynamic LUT builders
//! (`R7-02b/quant-lut`, `design/04-05 §6.1`, `100% #![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use super::types::{LutQuantFormat, QuantLowerError};

/// Packs a slice of binary signs (`-1` or `+1`) into little-endian bit-packed bytes
/// (`+1 => bit 1`, `-1 => bit 0`, unused trailing bits zeroed).
pub fn pack_i1_bits(signs: &[i8]) -> Result<Vec<u8>, QuantLowerError> {
    let mut out = vec![0u8; signs.len().div_ceil(8)];
    for (idx, &s) in signs.iter().enumerate() {
        match s {
            1 => out[idx / 8] |= 1u8 << (idx % 8),
            -1 => {}
            _ => {
                return Err(QuantLowerError::InvalidPackData {
                    reason: "i1 binary alphabet requires every element in {-1, +1}",
                });
            }
        }
    }
    Ok(out)
}

/// Packs `#t1_58` ternary trits (`{-1, 0, +1}`) at 2.0 bits/elem (4 trits per byte).
pub fn pack_t1_58_two_bit(trits: &[i8]) -> Result<Vec<u8>, QuantLowerError> {
    let mut out = vec![0u8; trits.len().div_ceil(4)];
    for (idx, &t) in trits.iter().enumerate() {
        let code: u8 = match t {
            0 => 0,
            1 => 1,
            -1 => 2,
            _ => {
                return Err(QuantLowerError::InvalidPackData {
                    reason: "t1_58 ternary alphabet requires every element in {-1, 0, +1}",
                });
            }
        };
        out[idx / 4] |= code << ((idx % 4) * 2);
    }
    Ok(out)
}

/// Packs `#t1_58` ternary trits (`{-1, 0, +1}`) at 1.6 bits/elem (5 trits in base-3 per byte,
/// `0..243`, digit `0 => -1, 1 => 0, 2 => +1`; trailing partial slots padded with `0` = digit `1`).
pub fn pack_t1_58_base3(trits: &[i8]) -> Result<Vec<u8>, QuantLowerError> {
    let n_bytes = trits.len().div_ceil(5);
    let mut out = Vec::with_capacity(n_bytes);
    for b_idx in 0..n_bytes {
        let mut acc: u8 = 0;
        let mut pow3: u8 = 1;
        for lane in 0..5 {
            let t = trits.get(b_idx * 5 + lane).copied().unwrap_or(0);
            let digit: u8 = match t {
                -1 => 0,
                0 => 1,
                1 => 2,
                _ => {
                    return Err(QuantLowerError::InvalidPackData {
                        reason: "t1_58 base-3 alphabet requires every element in {-1, 0, +1}",
                    });
                }
            };
            acc += digit * pow3;
            pow3 = pow3.wrapping_mul(3);
        }
        out.push(acc);
    }
    Ok(out)
}

fn encode_lut_elem(format: LutQuantFormat, v: i8) -> Result<u8, QuantLowerError> {
    match format {
        LutQuantFormat::T158Pair => match v {
            0 => Ok(0),
            1 => Ok(1),
            -1 => Ok(2),
            _ => Err(QuantLowerError::InvalidPackData {
                reason: "t1_58 element outside {-1, 0, +1}",
            }),
        },
        LutQuantFormat::I2Pair => match v {
            0 => Ok(0),
            1 => Ok(1),
            -2 => Ok(2),
            -1 => Ok(3),
            _ => Err(QuantLowerError::InvalidPackData {
                reason: "i2 element outside [-2, 1]",
            }),
        },
        LutQuantFormat::U2Pair => {
            if (0..=3).contains(&v) {
                Ok(v as u8)
            } else {
                Err(QuantLowerError::InvalidPackData {
                    reason: "u2 element outside [0, 3]",
                })
            }
        }
        LutQuantFormat::I4 => {
            if (-8..=7).contains(&v) {
                Ok((v as u8) & 0x0F)
            } else {
                Err(QuantLowerError::InvalidPackData {
                    reason: "i4 element outside [-8, 7]",
                })
            }
        }
        LutQuantFormat::U4 => {
            if (0..=15).contains(&v) {
                Ok(v as u8)
            } else {
                Err(QuantLowerError::InvalidPackData {
                    reason: "u4 element outside [0, 15]",
                })
            }
        }
    }
}

/// Packs 1D quantized weights (`t1_58`/`i2`/`u2`: 4/byte; `i4`/`u4`: 2/byte).
pub fn pack_lut_quant_1d(format: LutQuantFormat, vals: &[i8]) -> Result<Vec<u8>, QuantLowerError> {
    let epb = format.elems_per_byte();
    let bits = 8 / epb;
    let mut out = vec![0u8; vals.len().div_ceil(epb)];
    for (idx, &v) in vals.iter().enumerate() {
        let code = encode_lut_elem(format, v)?;
        out[idx / epb] |= code << ((idx % epb) * bits);
    }
    Ok(out)
}

fn encode_group_nibble(
    format: LutQuantFormat,
    weights: &[i8],
    row_base: usize,
    cols: usize,
    group: usize,
) -> Result<u8, QuantLowerError> {
    let epn = format.elems_per_nibble();
    let c0 = group * epn;
    let w0 = if c0 < cols { weights[row_base + c0] } else { 0 };
    let e0 = encode_lut_elem(format, w0)?;
    if epn == 1 {
        return Ok(e0);
    }
    let c1 = c0 + 1;
    let w1 = if c1 < cols { weights[row_base + c1] } else { 0 };
    let e1 = encode_lut_elem(format, w1)?;
    Ok(e0 | (e1 << 2))
}

/// Packs a row-major `rows x cols` weight matrix into group-pair-major T-MAC nibble layout:
/// for each group pair `p in 0..ceil(n_groups / 2)` and row `r in 0..rows`, byte `p * rows + r`
/// holds `low_nibble(row r, group 2p) | (high_nibble(row r, group 2p + 1) << 4)`.
pub fn pack_lut_matvec_weights(
    format: LutQuantFormat,
    rows: usize,
    cols: usize,
    weights_row_major: &[i8],
) -> Result<Vec<u8>, QuantLowerError> {
    let expected_len = rows
        .checked_mul(cols)
        .ok_or(QuantLowerError::ExecutionMismatch {
            reason: "rows * cols overflowed usize",
        })?;
    if weights_row_major.len() != expected_len {
        return Err(QuantLowerError::ExecutionMismatch {
            reason: "weights_row_major length must equal rows * cols",
        });
    }
    let epn = format.elems_per_nibble();
    let n_groups = cols.div_ceil(epn);
    let n_pairs = n_groups.div_ceil(2);
    let mut out = vec![0u8; n_pairs.saturating_mul(rows)];
    for p in 0..n_pairs {
        for r in 0..rows {
            let row_base = r * cols;
            let lo = encode_group_nibble(format, weights_row_major, row_base, cols, 2 * p)?;
            let hi = if 2 * p + 1 < n_groups {
                encode_group_nibble(format, weights_row_major, row_base, cols, 2 * p + 1)?
            } else {
                0
            };
            out[p * rows + r] = lo | (hi << 4);
        }
    }
    Ok(out)
}

/// Fills a pre-allocated split-`i16` T-MAC LUT buffer (`32 * ceil(acts.len() / elems_per_nibble)` bytes)
/// with zero heap allocation (`16` lo bytes + `16` hi bytes per nibble group).
pub fn fill_lut_matvec_tables(
    format: LutQuantFormat,
    acts: &[i8],
    out_luts: &mut [u8],
) -> Result<(), QuantLowerError> {
    let epn = format.elems_per_nibble();
    let n_groups = acts.len().div_ceil(epn);
    let need = n_groups
        .checked_mul(32)
        .ok_or(QuantLowerError::ExecutionMismatch {
            reason: "LUT byte size overflowed usize",
        })?;
    if out_luts.len() < need {
        return Err(QuantLowerError::ExecutionMismatch {
            reason: "out_luts buffer shorter than n_groups * 32",
        });
    }
    for g in 0..n_groups {
        let a0 = i16::from(acts.get(g * epn).copied().unwrap_or(0));
        let a1 = if epn == 2 {
            i16::from(acts.get(g * epn + 1).copied().unwrap_or(0))
        } else {
            0
        };
        let base = g * 32;
        for nib in 0..16u8 {
            let (w0, w1) = format.decode_nibble_weights(nib);
            let val: i16 = i16::from(w0) * a0 + i16::from(w1) * a1;
            let raw = val as u16;
            out_luts[base + usize::from(nib)] = (raw & 0xFF) as u8;
            out_luts[base + 16 + usize::from(nib)] = (raw >> 8) as u8;
        }
    }
    Ok(())
}

/// Allocates and builds the split-`i16` T-MAC LUT buffer for `acts`.
#[must_use]
pub fn build_lut_matvec_tables(format: LutQuantFormat, acts: &[i8]) -> Vec<u8> {
    let n_groups = acts.len().div_ceil(format.elems_per_nibble());
    let mut buf = vec![0u8; n_groups * 32];
    let _ = fill_lut_matvec_tables(format, acts, &mut buf);
    buf
}
