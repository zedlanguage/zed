//! Exact modular congruence domain `x ≡ residue (mod modulus)`.
//!
//! Reuses `zed_num::arith::{gcd, crt}` with explicit structural
//! [`DomainRefusal`] on modulus bit-width overflow so meets never OOM.

use std::fmt;

use zed_num::{DEFAULT_CRT_MAX_BITS, DEFAULT_POW_MAX_BITS, Int, NumError, crt, gcd};

use crate::refusal::DomainRefusal;

/// Linear congruence `x ≡ residue (mod modulus)` with `modulus >= 0`.
///
/// - `modulus == 0` represents the singleton `{residue}`.
/// - `modulus == 1` represents all integers `ℤ` (`residue == 0`).
/// - `modulus > 1` represents `{ k * modulus + residue : k ∈ ℤ }` with
///   `0 <= residue < modulus`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Congruence {
    /// Non-negative modulus (`0` for singleton, `1` for top `ℤ`).
    pub modulus: Int,
    /// Canonical residue (`0 <= residue < modulus` when `modulus > 0`).
    pub residue: Int,
}

impl Default for Congruence {
    fn default() -> Self {
        Self::top()
    }
}

impl Congruence {
    /// Top congruence `ℤ` (`modulus = 1, residue = 0`).
    #[must_use]
    pub const fn top() -> Self {
        Self {
            modulus: Int::one(),
            residue: Int::zero(),
        }
    }

    /// Singleton congruence `{value}` (`modulus = 0, residue = value`).
    #[must_use]
    pub const fn singleton(value: Int) -> Self {
        Self {
            modulus: Int::zero(),
            residue: value,
        }
    }

    /// Constructs a canonical congruence `x ≡ residue (mod |modulus|)`.
    #[must_use]
    pub fn new(modulus: Int, residue: Int) -> Self {
        let m = modulus.abs();
        if m.is_zero() {
            Self {
                modulus: m,
                residue,
            }
        } else {
            let r = residue.rem_positive(&m).unwrap_or_else(|_| Int::zero());
            Self {
                modulus: m,
                residue: r,
            }
        }
    }

    /// Returns `true` when this congruence represents all integers `ℤ`.
    #[must_use]
    pub fn is_top(&self) -> bool {
        self.modulus == Int::one()
    }

    /// Returns `true` when this congruence represents a single integer.
    #[must_use]
    pub const fn is_singleton(&self) -> bool {
        self.modulus.is_zero()
    }

    /// Returns `true` if `value` satisfies this congruence.
    #[must_use]
    pub fn contains(&self, value: &Int) -> bool {
        if self.modulus.is_zero() {
            *value == self.residue
        } else if self.is_top() {
            true
        } else {
            value
                .rem_positive(&self.modulus)
                .is_ok_and(|r| r == self.residue)
        }
    }

    /// Returns `true` when every integer satisfying `self` also satisfies `other`.
    #[must_use]
    pub fn is_subset_of(&self, other: &Self) -> bool {
        if other.is_top() || self == other {
            return true;
        }
        if other.is_singleton() {
            return self.is_singleton() && self.residue == other.residue;
        }
        if self.is_singleton() {
            return other.contains(&self.residue);
        }
        self.modulus
            .rem_positive(&other.modulus)
            .is_ok_and(|r| r.is_zero())
            && other.contains(&self.residue)
    }

    /// Exact least upper bound (join) `self ⊔ other` in the congruence lattice.
    ///
    /// `join(a mod m1, b mod m2) = (a mod gcd(m1, m2, |a - b|))`.
    #[must_use]
    pub fn join(&self, other: &Self) -> Self {
        if self.is_top() || other.is_top() {
            return Self::top();
        }
        if self == other {
            return self.clone();
        }
        let g12 = gcd(&self.modulus, &other.modulus);
        if g12 == Int::one() {
            return Self::top();
        }
        if self.residue == other.residue {
            return Self::new(g12, self.residue.clone());
        }
        let diff = self.residue.sub(&other.residue).abs();
        let m = gcd(&g12, &diff);
        if m == Int::one() {
            return Self::top();
        }
        Self::new(m, self.residue.clone())
    }

    /// Exact greatest lower bound (meet) `self ⊓ other` using refusal-safe CRT.
    ///
    /// Returns:
    /// - `Ok(Some(c))` for the exact intersection congruence.
    /// - `Ok(None)` when the two congruences are mathematically inconsistent (empty).
    /// - `Err(DomainRefusal)` if `lcm(m1, m2)` exceeds `max_bits`.
    pub fn meet(&self, other: &Self, max_bits: u64) -> Result<Option<Self>, DomainRefusal> {
        if self.is_singleton() {
            return Ok(other.contains(&self.residue).then(|| self.clone()));
        }
        if other.is_singleton() {
            return Ok(self.contains(&other.residue).then(|| other.clone()));
        }
        if self.is_top() && max_bits >= 1 && other.modulus.bit_len() <= max_bits {
            return Ok(Some(other.clone()));
        }
        if (other.is_top() && max_bits >= 1 || self == other) && self.modulus.bit_len() <= max_bits
        {
            return Ok(Some(self.clone()));
        }
        match crt(
            &self.residue,
            &self.modulus,
            &other.residue,
            &other.modulus,
            max_bits,
        ) {
            Ok(Some((r, m))) => Ok(Some(Self {
                modulus: m,
                residue: r,
            })),
            Ok(None) => Ok(None),
            Err(NumError::ModulusOverflow { max_bits }) => {
                Err(DomainRefusal::modulus_overflow(max_bits))
            }
            Err(err) => Err(DomainRefusal::invalid_constraint(err.to_string())),
        }
    }

    /// Exact meet using [`DEFAULT_CRT_MAX_BITS`].
    pub fn meet_default(&self, other: &Self) -> Result<Option<Self>, DomainRefusal> {
        self.meet(other, DEFAULT_CRT_MAX_BITS)
    }

    /// Exact negation `-self`.
    #[must_use]
    pub fn neg(&self) -> Self {
        Self::new(self.modulus.clone(), self.residue.neg())
    }

    /// Exact forward addition `self + other`.
    #[must_use]
    pub fn add(&self, other: &Self) -> Self {
        if self.is_top() || other.is_top() {
            return Self::top();
        }
        let m = gcd(&self.modulus, &other.modulus);
        Self::new(m, self.residue.add(&other.residue))
    }

    /// Exact forward subtraction `self - other`.
    #[must_use]
    pub fn sub(&self, other: &Self) -> Self {
        self.add(&other.neg())
    }

    /// Exact scaling `k * self`.
    #[must_use]
    pub fn scale(&self, k: &Int) -> Self {
        if k.is_zero() {
            return Self::singleton(Int::zero());
        }
        Self::new(self.modulus.mul(k).abs(), self.residue.mul(k))
    }

    /// Exact forward multiplication `self * other`.
    ///
    /// Modulus is `gcd(m1 * m2, m1 * r2, m2 * r1)`.
    #[must_use]
    pub fn mul(&self, other: &Self) -> Self {
        let m1_m2 = self.modulus.mul(&other.modulus);
        let m1_r2 = self.modulus.mul(&other.residue).abs();
        let m2_r1 = other.modulus.mul(&self.residue).abs();
        let m = gcd(&gcd(&m1_m2, &m1_r2), &m2_r1);
        Self::new(m, self.residue.mul(&other.residue))
    }

    /// Sound forward integer power `self^exp` in `O(log exp)` modular steps.
    ///
    /// - `exp == 0` yields `{1}`.
    /// - Singletons compute exact `residue^exp` bounded by [`DEFAULT_POW_MAX_BITS`],
    ///   falling back soundly to `ℤ` on bit-width overflow.
    /// - Non-trivial moduli preserve `modulus` via iterative binary exponentiation
    ///   modulo `modulus` (`x ≡ r (mod m) => x^exp ≡ r^exp (mod m)`), keeping
    ///   all intermediates strictly below `modulus`.
    #[must_use]
    pub fn pow(&self, exp: u32) -> Self {
        if exp == 0 {
            return Self::singleton(Int::one());
        }
        if self.is_singleton() {
            return self
                .residue
                .pow_checked(&Int::from(u64::from(exp)), DEFAULT_POW_MAX_BITS)
                .map_or_else(|_| Self::top(), Self::singleton);
        }
        if self.is_top() {
            return Self::top();
        }
        let m = &self.modulus;
        let mut result = Int::one();
        let mut base = self.residue.clone();
        let mut remaining = exp;
        while remaining > 0 {
            if (remaining & 1) == 1 {
                result = result.mul(&base).rem_positive(m).unwrap_or_default();
            }
            remaining >>= 1;
            if remaining > 0 {
                base = base.mul(&base).rem_positive(m).unwrap_or_default();
            }
        }
        Self {
            modulus: m.clone(),
            residue: result,
        }
    }

    /// Exact forward bitwise complement `!self = -self - 1`.
    #[must_use]
    pub fn bit_not(&self) -> Self {
        Self::new(self.modulus.clone(), self.residue.neg().sub(&Int::one()))
    }

    /// Exact forward left shift `self << k = self * 2^k`.
    #[must_use]
    pub fn shl(&self, k: u16) -> Self {
        self.scale(&Int::pow2(k))
    }

    /// Sound forward arithmetic right shift `self >> k = floor(self / 2^k)`.
    ///
    /// Exact when `self` is a singleton or `2^k | modulus`
    /// (`x ≡ r (mod m) => floor(x / 2^k) ≡ floor(r / 2^k) (mod m / 2^k)`),
    /// and conservatively `ℤ` otherwise.
    #[must_use]
    pub fn shr(&self, k: u16) -> Self {
        if k == 0 {
            return self.clone();
        }
        let d = Int::pow2(k);
        let q = self.residue.div_floor(&d).unwrap_or_default();
        if self.is_singleton() {
            return Self::singleton(q);
        }
        if self.modulus.rem_positive(&d).is_ok_and(|r| r.is_zero()) {
            Self::new(self.modulus.div_floor(&d).unwrap_or_default(), q)
        } else {
            Self::top()
        }
    }

    /// Sound forward low-bit mask `self & (2^k - 1) = self rem_euclid 2^k`.
    ///
    /// Preserves `r (mod gcd(m, 2^k))` (and exact `{r mod 2^k}` for singletons
    /// or `{0}` when `k == 0`).
    #[must_use]
    pub fn bit_and_pow2_mask(&self, k: u16) -> Self {
        if k == 0 {
            return Self::singleton(Int::zero());
        }
        self.rem_positive(&Int::pow2(k))
    }

    /// Sound forward positive Euclidean remainder `self mod d` (`d > 0`).
    ///
    /// Preserves `r (mod gcd(m, d))` (and exact `{r mod d}` for singletons).
    /// Returns `ℤ` conservatively when `d <= 0`.
    #[must_use]
    pub fn rem_positive(&self, d: &Int) -> Self {
        if !d.is_positive() {
            return Self::top();
        }
        if self.is_singleton() {
            return Self::singleton(self.residue.rem_positive(d).unwrap_or_default());
        }
        Self::new(gcd(&self.modulus, d), self.residue.clone())
    }

    /// Sound forward Euclidean floor division `floor(self / d)` (`d > 0`).
    ///
    /// Exact when `self` is a singleton or `d | self.modulus`
    /// (`x ≡ r (mod q*d) => floor(x/d) ≡ floor(r/d) (mod q)`),
    /// and conservatively `ℤ` otherwise (including `d <= 0`).
    #[must_use]
    pub fn div_floor(&self, d: &Int) -> Self {
        if !d.is_positive() {
            return Self::top();
        }
        let q = self.residue.div_floor(d).unwrap_or_default();
        if self.is_singleton() {
            return Self::singleton(q);
        }
        if self.modulus.rem_positive(d).is_ok_and(|r| r.is_zero()) {
            Self::new(self.modulus.div_floor(d).unwrap_or_default(), q)
        } else {
            Self::top()
        }
    }

    /// Sound forward absolute value `|self|`.
    ///
    /// Exact for singletons; otherwise preserves `r (mod gcd(m, 2 * r))`, which
    /// keeps full precision when `r == 0` (`|k*m| ≡ 0 (mod m)`) and half-period
    /// precision when `2*r == m` (e.g. odd numbers `1 (mod 2)` stay `1 (mod 2)`).
    #[must_use]
    pub fn abs(&self) -> Self {
        if self.is_singleton() {
            return Self::singleton(self.residue.abs());
        }
        let two_r = self.residue.mul(&Int::from(2i64)).abs();
        Self::new(gcd(&self.modulus, &two_r), self.residue.clone())
    }

    /// Sound forward two's-complement bitwise AND `self & other`.
    ///
    /// Preserves singleton `{0}` annihilation, one-sided guaranteed trailing
    /// zero-bit alignment (`x ≡ 0 (mod 2^k) => (x & y) ≡ 0 (mod 2^k)`), and
    /// low-bit residue modulo `gcd(pow2_factor(m1), pow2_factor(m2))`.
    #[must_use]
    pub fn bit_and(&self, other: &Self) -> Self {
        if (self.is_singleton() && self.residue.is_zero())
            || (other.is_singleton() && other.residue.is_zero())
        {
            return Self::singleton(Int::zero());
        }
        let res = Int::from_bigint(self.residue.to_bigint() & other.residue.to_bigint());
        if self.is_singleton() && other.is_singleton() {
            return Self::singleton(res);
        }
        let p1 = pow2_factor(&self.modulus);
        let p2 = pow2_factor(&other.modulus);
        let z1 = gcd(&p1, &pow2_factor(&self.residue));
        let z2 = gcd(&p2, &pow2_factor(&other.residue));
        let best_m = gcd(&p1, &p2).max(z1).max(z2);
        Self::new(best_m, res)
    }

    /// Sound forward two's-complement bitwise OR `self | other`.
    ///
    /// Preserves singleton `{-1}` annihilation, one-sided guaranteed trailing
    /// one-bit alignment (`x ≡ 2^k - 1 (mod 2^k) => (x | y) ≡ 2^k - 1 (mod 2^k)`),
    /// and low-bit residue modulo `gcd(pow2_factor(m1), pow2_factor(m2))`.
    #[must_use]
    pub fn bit_or(&self, other: &Self) -> Self {
        let neg_one = Int::from(-1i64);
        if (self.is_singleton() && self.residue == neg_one)
            || (other.is_singleton() && other.residue == neg_one)
        {
            return Self::singleton(neg_one);
        }
        let res = Int::from_bigint(self.residue.to_bigint() | other.residue.to_bigint());
        if self.is_singleton() && other.is_singleton() {
            return Self::singleton(res);
        }
        let p1 = pow2_factor(&self.modulus);
        let p2 = pow2_factor(&other.modulus);
        let o1 = gcd(&p1, &pow2_factor(&self.residue.add(&Int::one())));
        let o2 = gcd(&p2, &pow2_factor(&other.residue.add(&Int::one())));
        let best_m = gcd(&p1, &p2).max(o1).max(o2);
        Self::new(best_m, res)
    }

    /// Sound forward integer minimum `min(self, other)`.
    ///
    /// Exact for singletons; otherwise returns the exact lattice join
    /// `self ⊔ other` since `min(x, y) ∈ {x, y}`.
    #[must_use]
    pub fn min(&self, other: &Self) -> Self {
        if self.is_singleton() && other.is_singleton() {
            return Self::singleton(if self.residue <= other.residue {
                self.residue.clone()
            } else {
                other.residue.clone()
            });
        }
        self.join(other)
    }

    /// Sound forward integer maximum `max(self, other)`.
    ///
    /// Exact for singletons; otherwise returns the exact lattice join
    /// `self ⊔ other` since `max(x, y) ∈ {x, y}`.
    #[must_use]
    pub fn max(&self, other: &Self) -> Self {
        if self.is_singleton() && other.is_singleton() {
            return Self::singleton(if self.residue >= other.residue {
                self.residue.clone()
            } else {
                other.residue.clone()
            });
        }
        self.join(other)
    }

    /// Sound forward two's-complement bitwise XOR `self ^ other`.
    ///
    /// Preserves the low-bit residue modulo `gcd(pow2_factor(m1), pow2_factor(m2))`
    /// (and exact singleton result when both operands are singletons).
    #[must_use]
    pub fn bit_xor(&self, other: &Self) -> Self {
        self.bit_binop(other, |a, b| {
            Int::from_bigint(a.to_bigint() ^ b.to_bigint())
        })
    }

    fn bit_binop(&self, other: &Self, op: impl FnOnce(&Int, &Int) -> Int) -> Self {
        let res = op(&self.residue, &other.residue);
        if self.is_singleton() && other.is_singleton() {
            return Self::singleton(res);
        }
        let g = gcd(&pow2_factor(&self.modulus), &pow2_factor(&other.modulus));
        Self::new(g, res)
    }
}

/// Largest power-of-two factor dividing `m` (`0` for singleton modulus `0`,
/// `2^{v_2(|m|)}` for `m != 0`, saturated to `1` if `v_2 > u16::MAX`).
fn pow2_factor(m: &Int) -> Int {
    if m.is_zero() {
        return Int::zero();
    }
    m.to_bigint()
        .trailing_zeros()
        .and_then(|tz| u16::try_from(tz).ok())
        .map_or_else(Int::one, Int::pow2)
}

impl fmt::Display for Congruence {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.is_singleton() {
            write!(f, "{{{}}}", self.residue)
        } else if self.is_top() {
            write!(f, "Z")
        } else {
            write!(f, "{} (mod {})", self.residue, self.modulus)
        }
    }
}
