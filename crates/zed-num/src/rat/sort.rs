//! Fast `O(n)`-typical / `O(n log n)`-worst-case exact sorting for [`Rat`].
//!
//! Computes a provably monotone 32-bit key for every rational, performs a
//! 4-pass 8-bit LSD radix sort on `(key, index)`, permutes the slice, and
//! refines only equal-key tie runs with exact [`Rat::cmp`].

use num_traits::ToPrimitive;

use crate::float::CanonF64;
use crate::int::Int;
use crate::rat::Rat;

/// Threshold above which `i64` values convert exactly to `f64` (`2^53`).
const EXACT_F64_INT_LIMIT: i64 = 1i64 << 53;

impl Rat {
    /// Sorts a slice of [`Rat`] in exact mathematical ascending order.
    ///
    /// Uses a 4-pass radix sort on a provably monotone 32-bit key followed by
    /// exact [`Rat::cmp`] refinement inside equal-key buckets, achieving
    /// linear `O(n)` scaling on typical inputs while preserving `O(n log n)`
    /// worst-case exactness on adversarial ties.
    pub fn sort_slice(slice: &mut [Self]) {
        // Rule 4 equal-output crossovers (`C1-13`):
        // 1. Every `Rat` is canonical (`den > 0`, `gcd(|num|, den) == 1`, canonical `Int`),
        //    so `Eq` is structural identity and unstable tie order is unobservable:
        //    `sort_unstable(x) == radix_plus_tie_refine(x)` for all slices `x`.
        // 2. Both `exact_f64_top32_key` (when `|num|, den <= 2^53`) and `trunc_f32_total_key`
        //    are provably weakly monotone in mathematical `Rat::cmp`, and equal-key tie runs
        //    are refined by exact `Rat::cmp`, yielding the identical sorted sequence.
        if slice.len() < 128 {
            slice.sort_unstable();
            return;
        }
        let all_exact_f64 = slice.iter().all(Self::fits_exact_f64_pair);
        let n = slice.len();
        let mut pairs: Vec<(u32, usize)> = Vec::with_capacity(n);
        if all_exact_f64 {
            for (idx, r) in slice.iter().enumerate() {
                pairs.push((r.exact_f64_top32_key(), idx));
            }
        } else {
            for (idx, r) in slice.iter().enumerate() {
                pairs.push((r.trunc_f32_total_key(), idx));
            }
        }

        radix_sort_pairs(&mut pairs);

        // Permute `slice` in O(n) via a temporary buffer so we never clone BigInts unnecessarily.
        let mut ordered: Vec<Self> = Vec::with_capacity(n);
        for &(_, idx) in &pairs {
            ordered.push(std::mem::take(&mut slice[idx]));
        }

        // Refine any equal-key tie runs with exact mathematical `Rat::cmp`.
        let mut run_start = 0usize;
        while run_start < n {
            let key = pairs[run_start].0;
            let mut run_end = run_start + 1;
            while run_end < n && pairs[run_end].0 == key {
                run_end += 1;
            }
            if run_end - run_start > 1 {
                ordered[run_start..run_end].sort_unstable();
            }
            run_start = run_end;
        }

        for (dst, val) in slice.iter_mut().zip(ordered) {
            *dst = val;
        }
    }

    fn fits_exact_f64_pair(&self) -> bool {
        match (self.num_ref().as_small(), self.den_ref().as_small()) {
            (Some(n), Some(d)) => {
                (-EXACT_F64_INT_LIMIT..=EXACT_F64_INT_LIMIT).contains(&n)
                    && d <= EXACT_F64_INT_LIMIT
            }
            _ => false,
        }
    }

    /// Provably monotone top-32 bits of IEEE `totalOrder` for rationals whose
    /// numerator and denominator both convert losslessly to `f64`.
    fn exact_f64_top32_key(&self) -> u32 {
        let n = self.num_ref().as_small().unwrap_or(0) as f64;
        let d = self.den_ref().as_small().unwrap_or(1) as f64;
        (CanonF64::new(n / d).total_order_key() >> 32) as u32
    }

    /// Provably monotone 32-bit round-toward-zero key valid for arbitrary-size rationals.
    fn trunc_f32_total_key(&self) -> u32 {
        if self.is_zero() {
            return 0x8000_0000;
        }
        let neg = self.is_negative();
        let nb = self.num_ref().bit_len() as i64;
        let db = self.den_ref().bit_len() as i64;
        let approx_e = nb - db;
        let raw: u32 = if approx_e > 128 {
            0x7f80_0000
        } else if approx_e < -127 {
            0x0000_0001
        } else {
            let shift = 24 - approx_e;
            let q = scaled_ratio_top25(self.num_ref(), self.den_ref(), shift);
            let (exp, mant) = if q >= (1u32 << 24) {
                (approx_e, (q >> 1) & 0x007f_ffff)
            } else {
                (approx_e - 1, q & 0x007f_ffff)
            };
            if exp >= 128 {
                0x7f80_0000
            } else if exp < -126 {
                0x0000_0001
            } else {
                (((exp + 127) as u32) << 23) | mant
            }
        };
        if neg {
            (!raw) & 0x7fff_ffff
        } else {
            raw | 0x8000_0000
        }
    }
}

/// Computes `floor((|num| / den) * 2^shift)` without cloning `BigInt` operands.
///
/// Precondition: `num != 0`, `den > 0`, and `shift == 24 - (bit_len(|num|) - bit_len(den))`,
/// guaranteeing the exact quotient lies in `[2^23, 2^25 - 1]`.
fn scaled_ratio_top25(num: &Int, den: &Int, shift: i64) -> u32 {
    if let (Some(n), Some(d)) = (num.as_small(), den.as_small()) {
        let un = u128::from(n.unsigned_abs());
        let ud = u128::from(d as u64);
        let q = if shift >= 0 {
            (un << (shift as u32)) / ud
        } else {
            un / (ud << ((-shift) as u32))
        };
        return q as u32;
    }
    num.with_bigint(|nb| {
        den.with_bigint(|db| {
            let num_mag = nb.magnitude();
            let den_mag = db.magnitude();
            let q_mag = if shift >= 0 {
                (num_mag << (shift as usize)) / den_mag
            } else {
                num_mag / (den_mag << ((-shift) as usize))
            };
            q_mag.to_u32().unwrap_or(1u32 << 24)
        })
    })
}

fn radix_sort_pairs(pairs: &mut [(u32, usize)]) {
    let n = pairs.len();
    let mut scratch = vec![(0u32, 0usize); n];
    let mut src_is_pairs = true;
    for shift in (0..32u32).step_by(8) {
        let mut counts = [0usize; 256];
        let (src, dst) = if src_is_pairs {
            (&pairs[..], &mut scratch[..])
        } else {
            (&scratch[..], &mut pairs[..])
        };
        for &(key, _) in src {
            counts[((key >> shift) & 0xff) as usize] += 1;
        }
        if counts.contains(&n) {
            continue;
        }
        let mut sum = 0usize;
        for count in &mut counts {
            let c = *count;
            *count = sum;
            sum += c;
        }
        for &item in src {
            let bucket = ((item.0 >> shift) & 0xff) as usize;
            let pos = counts[bucket];
            dst[pos] = item;
            counts[bucket] = pos + 1;
        }
        src_is_pairs = !src_is_pairs;
    }
    if !src_is_pairs {
        pairs.copy_from_slice(&scratch);
    }
}
