//! Exact number-theoretic operations: `gcd`, `lcm`, extended Euclidean `egcd`,
//! refusal-safe Chinese Remainder Theorem (`crt`), integer roots (`isqrt`,
//! `iroot`), and exact `floor_div` / `ceil_div`.

use crate::NumError;
use crate::int::Int;

/// Default maximum combined modulus bit width accepted by [`crt`] and [`crt_many`].
pub const DEFAULT_CRT_MAX_BITS: u64 = 4096;

/// Non-negative greatest common divisor (`gcd(0, 0) == 0`).
#[must_use]
pub fn gcd(a: &Int, b: &Int) -> Int {
    a.gcd(b)
}

/// Non-negative least common multiple (`0` if either operand is `0`).
#[must_use]
pub fn lcm(a: &Int, b: &Int) -> Int {
    a.lcm(b)
}

/// Non-negative least common multiple with an explicit maximum bit-width check
/// (`Err(NumError::ModulusOverflow)` instead of unbounded allocation).
pub fn lcm_checked(a: &Int, b: &Int, max_bits: u64) -> Result<Int, NumError> {
    if a.is_zero() || b.is_zero() {
        return Ok(Int::zero());
    }
    let g = a.gcd(b);
    let a_div_g = a.div_floor_nonzero(&g);
    let min_bits = a_div_g.bit_len() + b.bit_len() - 1;
    if min_bits > max_bits {
        return Err(NumError::ModulusOverflow { max_bits });
    }
    let result = a_div_g.mul(b).abs();
    if result.bit_len() > max_bits {
        return Err(NumError::ModulusOverflow { max_bits });
    }
    Ok(result)
}

/// Extended Euclidean algorithm returning `(g, x, y)` such that `g >= 0`,
/// `g == gcd(a, b)`, and `a * x + b * y == g`.
#[must_use]
pub fn egcd(a: &Int, b: &Int) -> (Int, Int, Int) {
    if let (Some(sa), Some(sb)) = (a.as_small(), b.as_small()) {
        let (g, x, y) = egcd_i128(i128::from(sa), i128::from(sb));
        return (Int::from(g), Int::from(x), Int::from(y));
    }
    let (mut old_r, mut r) = (a.abs(), b.abs());
    let (mut old_s, mut s) = (Int::one(), Int::zero());
    let (mut old_t, mut t) = (Int::zero(), Int::one());
    while !r.is_zero() {
        let q = old_r.div_floor_nonzero(&r);
        let next_r = old_r.sub(&q.mul(&r));
        let next_s = old_s.sub(&q.mul(&s));
        let next_t = old_t.sub(&q.mul(&t));
        old_r = r;
        r = next_r;
        old_s = s;
        s = next_s;
        old_t = t;
        t = next_t;
    }
    let x = if a.is_negative() { old_s.neg() } else { old_s };
    let y = if b.is_negative() { old_t.neg() } else { old_t };
    (old_r, x, y)
}

fn egcd_i128(a: i128, b: i128) -> (i128, i128, i128) {
    let (mut old_r, mut r) = (a.abs(), b.abs());
    let (mut old_s, mut s) = (1i128, 0i128);
    let (mut old_t, mut t) = (0i128, 1i128);
    while r != 0 {
        let q = old_r / r;
        let next_r = old_r - q * r;
        let next_s = old_s - q * s;
        let next_t = old_t - q * t;
        old_r = r;
        r = next_r;
        old_s = s;
        s = next_s;
        old_t = t;
        t = next_t;
    }
    let x = if a < 0 { -old_s } else { old_s };
    let y = if b < 0 { -old_t } else { old_t };
    (old_r, x, y)
}

/// Chinese Remainder Theorem for two congruences `x ≡ r1 (mod m1)` and
/// `x ≡ r2 (mod m2)` (supports both coprime and non-coprime positive moduli).
///
/// Returns:
/// - `Err(NumError::NonPositiveModulus)` if `m1 <= 0` or `m2 <= 0`.
/// - `Err(NumError::ModulusOverflow)` if `lcm(m1, m2)` exceeds `max_bits` bits.
/// - `Ok(None)` if the congruences are inconsistent (`(r2 - r1) % gcd(m1, m2) != 0`).
/// - `Ok(Some((r, m)))` with `m = lcm(m1, m2)` and `0 <= r < m`.
pub fn crt(
    r1: &Int,
    m1: &Int,
    r2: &Int,
    m2: &Int,
    max_bits: u64,
) -> Result<Option<(Int, Int)>, NumError> {
    if !m1.is_positive() || !m2.is_positive() {
        return Err(NumError::NonPositiveModulus);
    }
    let r1_norm = r1.mod_floor_nonzero(m1);
    let r2_norm = r2.mod_floor_nonzero(m2);
    let (g, s, _) = egcd(m1, m2);
    let diff = r2_norm.sub(&r1_norm);
    if !diff.mod_floor_nonzero(&g).is_zero() {
        return Ok(None);
    }
    let m1_div_g = m1.div_floor_nonzero(&g);
    let m2_div_g = m2.div_floor_nonzero(&g);
    let min_bits = m1_div_g.bit_len() + m2.bit_len() - 1;
    if min_bits > max_bits {
        return Err(NumError::ModulusOverflow { max_bits });
    }
    let combined_mod = m1_div_g.mul(m2);
    if combined_mod.bit_len() > max_bits {
        return Err(NumError::ModulusOverflow { max_bits });
    }
    let step = diff.div_floor_nonzero(&g);
    let k = step.mul(&s).mod_floor_nonzero(&m2_div_g);
    let residue = r1_norm.add(&m1.mul(&k)).mod_floor_nonzero(&combined_mod);
    Ok(Some((residue, combined_mod)))
}

/// Solves a slice of congruences `[(r_i, m_i)]` via iterative [`crt`], refusing
/// cleanly if any intermediate combined modulus exceeds `max_bits`.
///
/// An empty slice represents the unconstrained congruence `x ≡ 0 (mod 1)`.
pub fn crt_many(congruences: &[(Int, Int)], max_bits: u64) -> Result<Option<(Int, Int)>, NumError> {
    let mut acc_r = Int::zero();
    let mut acc_m = Int::one();
    for (r, m) in congruences {
        match crt(&acc_r, &acc_m, r, m, max_bits)? {
            Some((next_r, next_m)) => {
                acc_r = next_r;
                acc_m = next_m;
            }
            None => return Ok(None),
        }
    }
    Ok(Some((acc_r, acc_m)))
}

/// Exact integer square root `floor(sqrt(n))` for `n >= 0`.
pub fn isqrt(n: &Int) -> Result<Int, NumError> {
    if n.is_negative() {
        return Err(NumError::NegativeRoot);
    }
    if let Some(v) = n.as_small() {
        return Ok(Int::from((v as u64).isqrt()));
    }
    Ok(n.with_bigint(|b| Int::from_bigint(b.sqrt())))
}

/// Exact truncating `k`-th integer root of `n`.
///
/// For `n >= 0`, returns the largest `r >= 0` with `r^k <= n`.
/// For `n < 0` and odd `k`, returns `-iroot(|n|, k)`.
/// Returns `Err(NumError::NonPositiveDegree)` if `k == 0`, and
/// `Err(NumError::NegativeRoot)` if `n < 0` and `k` is even.
pub fn iroot(n: &Int, k: u32) -> Result<Int, NumError> {
    if k == 0 {
        return Err(NumError::NonPositiveDegree);
    }
    if k == 1 {
        return Ok(n.clone());
    }
    if k == 2 {
        return isqrt(n);
    }
    if n.is_negative() && (k & 1) == 0 {
        return Err(NumError::NegativeRoot);
    }
    if n.is_zero() {
        return Ok(Int::zero());
    }
    if let Some(v) = n.as_small() {
        let root_mag = iroot_u64(v.unsigned_abs(), k);
        let signed = if v < 0 {
            Int::from(root_mag).neg()
        } else {
            Int::from(root_mag)
        };
        return Ok(signed);
    }
    Ok(n.with_bigint(|b| Int::from_bigint(b.nth_root(k))))
}

fn iroot_u64(n: u64, k: u32) -> u64 {
    let bits = 64 - n.leading_zeros();
    if k >= bits {
        return 1;
    }
    let shift = bits.div_ceil(k);
    let mut lo = 1u64;
    let mut hi = 1u64 << shift;
    while lo < hi {
        let mid = lo + (hi - lo).div_ceil(2);
        match mid.checked_pow(k) {
            Some(p) if p <= n => lo = mid,
            _ => hi = mid - 1,
        }
    }
    lo
}

/// Exact floor division `floor(a / b)` (rounds toward `-inf`).
pub fn floor_div(a: &Int, b: &Int) -> Result<Int, NumError> {
    a.div_floor(b)
}

/// Exact ceiling division `ceil(a / b)` (rounds toward `+inf`).
pub fn ceil_div(a: &Int, b: &Int) -> Result<Int, NumError> {
    if b.is_zero() {
        return Err(NumError::DivisionByZero);
    }
    Ok(a.neg().div_floor(b)?.neg())
}
