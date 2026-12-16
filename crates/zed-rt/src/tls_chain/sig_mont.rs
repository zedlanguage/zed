//! Constant-time Montgomery modular exponentiation for RSA signing and verification.

#![forbid(unsafe_code)]

use std::cmp::Ordering;

pub(super) fn strip_leading_zeros(bytes: &[u8]) -> &[u8] {
    match bytes.iter().position(|&b| b != 0) {
        Some(idx) => &bytes[idx..],
        None => &[],
    }
}

fn bytes_be_to_limbs(be: &[u8], min_limbs: usize, strip_zeros: bool) -> Vec<u64> {
    let slice = if strip_zeros {
        strip_leading_zeros(be)
    } else {
        be
    };
    let needed = slice.len().div_ceil(8).max(min_limbs).max(1);
    let mut limbs = vec![0u64; needed];
    for (i, &b) in slice.iter().rev().enumerate() {
        limbs[i / 8] |= u64::from(b) << ((i % 8) * 8);
    }
    limbs
}

fn limbs_to_bytes_be(limbs: &[u64], width: usize) -> Vec<u8> {
    let mut out = vec![0u8; width];
    for i in 0..width {
        let byte = limbs
            .get(i / 8)
            .map_or(0, |&w| ((w >> ((i % 8) * 8)) & 0xff) as u8);
        out[width - 1 - i] = byte;
    }
    out
}

fn cmp_limbs(a: &[u64], b: &[u64]) -> Ordering {
    let len = a.len().max(b.len());
    for i in (0..len).rev() {
        let av = a.get(i).copied().unwrap_or(0);
        let bv = b.get(i).copied().unwrap_or(0);
        let ord = av.cmp(&bv);
        if ord != Ordering::Equal {
            return ord;
        }
    }
    Ordering::Equal
}

fn sub_limbs_in_place(a: &mut [u64], b: &[u64]) {
    let mut borrow = 0u64;
    for (ai, &bi) in a.iter_mut().zip(b.iter()) {
        let (d1, b1) = ai.overflowing_sub(bi);
        let (d2, b2) = d1.overflowing_sub(borrow);
        *ai = d2;
        borrow = u64::from(b1) + u64::from(b2);
    }
}

fn mont_n0_inv(m0: u64) -> u64 {
    let mut inv = 1u64;
    for _ in 0..6 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(m0.wrapping_mul(inv)));
    }
    inv.wrapping_neg()
}

fn mont_r2(m: &[u64]) -> Vec<u64> {
    let n = m.len();
    let mut cur = vec![0u64; n];
    cur[0] = 1;
    for _ in 0..(n * 128) {
        let mut carry = 0u64;
        for slot in &mut cur {
            let next = *slot >> 63;
            *slot = (*slot << 1) | carry;
            carry = next;
        }
        if carry != 0 || cmp_limbs(&cur, m) != Ordering::Less {
            sub_limbs_in_place(&mut cur, m);
        }
    }
    cur
}

fn wipe_u64s(buf: &mut [u64]) {
    buf.fill(0);
    std::hint::black_box(buf);
}

fn ct_cswap_limbs(a: &mut [u64], b: &mut [u64], swap_bit: u64) {
    let mask = 0u64.wrapping_sub(swap_bit & 1);
    for (x, y) in a.iter_mut().zip(b.iter_mut()) {
        let diff = (*x ^ *y) & mask;
        *x ^= diff;
        *y ^= diff;
    }
}

fn mont_mul(a: &[u64], b: &[u64], m: &[u64], n0_inv: u64) -> Vec<u64> {
    let n = m.len();
    let mut t = vec![0u64; n + 2];
    for &ai in a.iter().take(n) {
        let mut carry = 0u128;
        for (tj, &bj) in t[..n].iter_mut().zip(b.iter()) {
            let prod = u128::from(*tj) + u128::from(ai) * u128::from(bj) + carry;
            *tj = prod as u64;
            carry = prod >> 64;
        }
        let sum = u128::from(t[n]) + carry;
        t[n] = sum as u64;
        t[n + 1] = (sum >> 64) as u64;

        let u = t[0].wrapping_mul(n0_inv);
        let first = u128::from(t[0]) + u128::from(u) * u128::from(m[0]);
        let mut red_carry = first >> 64;
        for j in 1..n {
            let prod = u128::from(t[j]) + u128::from(u) * u128::from(m[j]) + red_carry;
            t[j - 1] = prod as u64;
            red_carry = prod >> 64;
        }
        let sum_n = u128::from(t[n]) + red_carry;
        t[n - 1] = sum_n as u64;
        t[n] = t[n + 1].wrapping_add((sum_n >> 64) as u64);
        t[n + 1] = 0;
    }
    let mut diff = vec![0u64; n];
    let mut borrow = 0u64;
    for i in 0..n {
        let (d1, b1) = t[i].overflowing_sub(m[i]);
        let (d2, b2) = d1.overflowing_sub(borrow);
        diff[i] = d2;
        borrow = u64::from(b1) + u64::from(b2);
    }
    let mask = 0u64.wrapping_sub(u64::from((t[n] != 0) | (borrow == 0)));
    let mut out = vec![0u64; n];
    for i in 0..n {
        out[i] = (t[i] & !mask) | (diff[i] & mask);
    }
    wipe_u64s(&mut t);
    wipe_u64s(&mut diff);
    out
}

fn pow_mod_be_impl(
    base_be: &[u8],
    exp_be: &[u8],
    modulus_be: &[u8],
    constant_time: bool,
) -> Option<Vec<u8>> {
    let m = bytes_be_to_limbs(modulus_be, 0, true);
    if m.is_empty() || (m[0] & 1) == 0 {
        return None;
    }
    let n = m.len();
    let base = bytes_be_to_limbs(base_be, n, true);
    if cmp_limbs(&base, &m) != Ordering::Less {
        return None;
    }
    let mut exp = bytes_be_to_limbs(exp_be, if constant_time { n } else { 1 }, !constant_time);
    let n0_inv = mont_n0_inv(m[0]);
    let r2 = mont_r2(&m);
    let mut one = vec![0u64; n];
    one[0] = 1;
    let mut r0 = mont_mul(&one, &r2, &m, n0_inv);
    let mut r1 = mont_mul(&base, &r2, &m, n0_inv);
    if constant_time {
        for &w in exp.iter().rev() {
            for bit in (0..64).rev() {
                let b = (w >> bit) & 1;
                ct_cswap_limbs(&mut r0, &mut r1, b);
                let sum = mont_mul(&r0, &r1, &m, n0_inv);
                let dbl = mont_mul(&r0, &r0, &m, n0_inv);
                wipe_u64s(&mut r0);
                wipe_u64s(&mut r1);
                r0 = dbl;
                r1 = sum;
                ct_cswap_limbs(&mut r0, &mut r1, b);
            }
        }
    } else {
        let mut started = false;
        for &w in exp.iter().rev() {
            for bit in (0..64).rev() {
                let set = ((w >> bit) & 1) != 0;
                if !started {
                    if !set {
                        continue;
                    }
                    started = true;
                }
                r0 = mont_mul(&r0, &r0, &m, n0_inv);
                if set {
                    r0 = mont_mul(&r0, &r1, &m, n0_inv);
                }
            }
        }
    }
    let mut out = mont_mul(&r0, &one, &m, n0_inv);
    let res = limbs_to_bytes_be(&out, modulus_be.len());
    wipe_u64s(&mut exp);
    wipe_u64s(&mut r0);
    wipe_u64s(&mut r1);
    wipe_u64s(&mut out);
    Some(res)
}

/// Computes `base^exp mod modulus` in big-endian bytes of exact length `modulus_be.len()`.
pub(crate) fn pow_mod_be(base_be: &[u8], exp_be: &[u8], modulus_be: &[u8]) -> Option<Vec<u8>> {
    pow_mod_be_impl(base_be, exp_be, modulus_be, false)
}

/// Constant-time Montgomery-ladder modular exponentiation for private-key RSA signing.
pub(crate) fn pow_mod_be_ct(base_be: &[u8], exp_be: &[u8], modulus_be: &[u8]) -> Option<Vec<u8>> {
    pow_mod_be_impl(base_be, exp_be, modulus_be, true)
}
