//! Exact arbitrary-precision (`Int`) Cayley–Dickson division-algebra reference
//! evaluator and exact flooring integer roots/logarithms (`design/04-05 §8.1`).

#![forbid(unsafe_code)]

use zed_num::Int;

use super::model::DivisionAlgebraKind;

/// Exact flooring integer square root (`r^2 <= n < (r + 1)^2`) for `n >= 0`.
#[must_use]
pub fn exact_isqrt(n: &Int) -> Int {
    if !n.is_positive() {
        return Int::zero();
    }
    let one = Int::one();
    if *n == one {
        return one;
    }
    let bits = exact_ilog2(n);
    let mut x = Int::one();
    let shift = (bits / 2) + 1;
    let two = Int::from(2);
    for _ in 0..shift {
        x = x.mul(&two);
    }
    loop {
        let q = n.div_euclid(&x).unwrap_or_default();
        let next = x.add(&q).div_euclid(&two).unwrap_or_default();
        if next >= x {
            return x;
        }
        x = next;
    }
}

/// Exact flooring `k`-th integer root (`r^k <= n < (r + 1)^k`) for `k >= 1`, `n >= 0`.
#[must_use]
pub fn exact_iroot(k: u32, n: &Int) -> Int {
    if !n.is_positive() {
        return Int::zero();
    }
    if k <= 1 || *n == Int::one() {
        return n.clone();
    }
    let two = Int::from(2);
    let mut hi = two.clone();
    while !int_pow_gt(&hi, k, n) {
        hi = hi.mul(&two);
    }
    let mut lo = Int::one();
    let one = Int::one();
    while lo.add(&one) < hi {
        let mid = lo.add(&hi).div_euclid(&two).unwrap_or_default();
        if int_pow_gt(&mid, k, n) {
            hi = mid;
        } else {
            lo = mid;
        }
    }
    lo
}

fn int_pow_gt(base: &Int, mut exp: u32, limit: &Int) -> bool {
    let mut acc = Int::one();
    let mut b = base.clone();
    while exp > 0 {
        if exp % 2 == 1 {
            acc = acc.mul(&b);
            if acc > *limit {
                return true;
            }
            if exp == 1 {
                return false;
            }
        }
        b = b.mul(&b);
        if b > *limit {
            return true;
        }
        exp /= 2;
    }
    acc > *limit
}

/// Exact flooring base-2 integer logarithm (`2^r <= n < 2^(r + 1)`) for `n >= 1`.
#[must_use]
pub fn exact_ilog2(n: &Int) -> u64 {
    let two = Int::from(2);
    let mut cur = n.clone();
    let mut acc = 0u64;
    while cur >= two {
        cur = cur.div_euclid(&two).unwrap_or_default();
        acc += 1;
    }
    acc
}

/// Exact flooring base-`b` integer logarithm (`b^r <= n < b^(r + 1)`) for `b >= 2`, `n >= 1`.
#[must_use]
pub fn exact_ilog(base: &Int, n: &Int) -> u64 {
    let two = Int::from(2);
    if *base < two {
        return 0;
    }
    let mut cur = n.clone();
    let mut acc = 0u64;
    while cur >= *base {
        cur = cur.div_euclid(base).unwrap_or_default();
        acc += 1;
    }
    acc
}

/// Exact arbitrary-precision integer Cayley–Dickson division-algebra value (`Int`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CdInt {
    /// Dimension 1 (`int`).
    Real(Int),
    /// Dimension 2 (`complex(int)`).
    Complex([Int; 2]),
    /// Dimension 4 (`quat(int)`).
    Quat([Int; 4]),
    /// Dimension 8 (`oct(int)`).
    Oct([Int; 8]),
}

impl CdInt {
    /// Returns this value's [`DivisionAlgebraKind`].
    #[must_use]
    pub const fn kind(&self) -> DivisionAlgebraKind {
        match self {
            Self::Real(_) => DivisionAlgebraKind::Real,
            Self::Complex(_) => DivisionAlgebraKind::Complex,
            Self::Quat(_) => DivisionAlgebraKind::Quat,
            Self::Oct(_) => DivisionAlgebraKind::Oct,
        }
    }

    /// Constructs the multiplicative identity `1` in `kind`.
    #[must_use]
    pub fn one(kind: DivisionAlgebraKind) -> Self {
        let z = Int::zero();
        let o = Int::one();
        match kind {
            DivisionAlgebraKind::Real => Self::Real(o),
            DivisionAlgebraKind::Complex => Self::Complex([o, z]),
            DivisionAlgebraKind::Quat => Self::Quat([o, z.clone(), z.clone(), z]),
            DivisionAlgebraKind::Oct => Self::Oct([
                o,
                z.clone(),
                z.clone(),
                z.clone(),
                z.clone(),
                z.clone(),
                z.clone(),
                z,
            ]),
        }
    }

    /// Embeds `self` upward into `target` (`target >= self.kind()`).
    #[must_use]
    pub fn embed_to(&self, target: DivisionAlgebraKind) -> Self {
        let c = self.components();
        let mut out = vec![Int::zero(); usize::from(target.dimension())];
        for (dst, src) in out.iter_mut().zip(c.iter()) {
            *dst = src.clone();
        }
        Self::from_components(target, out)
    }

    /// Returns the flat component slice (`len` in `{1, 2, 4, 8}`).
    #[must_use]
    pub fn components(&self) -> &[Int] {
        match self {
            Self::Real(a) => std::slice::from_ref(a),
            Self::Complex(v) => v,
            Self::Quat(v) => v,
            Self::Oct(v) => v,
        }
    }

    fn from_components(kind: DivisionAlgebraKind, v: Vec<Int>) -> Self {
        let mut it = v.into_iter();
        let mut next = || it.next().unwrap_or_else(Int::zero);
        match kind {
            DivisionAlgebraKind::Real => Self::Real(next()),
            DivisionAlgebraKind::Complex => Self::Complex([next(), next()]),
            DivisionAlgebraKind::Quat => Self::Quat([next(), next(), next(), next()]),
            DivisionAlgebraKind::Oct => Self::Oct([
                next(),
                next(),
                next(),
                next(),
                next(),
                next(),
                next(),
                next(),
            ]),
        }
    }

    /// Cayley–Dickson conjugate: `conj((a, b)) = (conj(a), -b)`.
    #[must_use]
    pub fn conj(&self) -> Self {
        let k = self.kind();
        let mut v = self.components().to_vec();
        for x in v.iter_mut().skip(1) {
            *x = x.neg();
        }
        Self::from_components(k, v)
    }

    /// Exact squared norm `sum(c_i^2)`.
    #[must_use]
    pub fn norm_sq(&self) -> Int {
        let mut acc = Int::zero();
        for x in self.components() {
            acc = acc.add(&x.mul(x));
        }
        acc
    }

    /// Componentwise addition after upward embedding.
    #[must_use]
    pub fn add(&self, rhs: &Self) -> Self {
        let k = self.kind().max(rhs.kind());
        let a = self.embed_to(k);
        let b = rhs.embed_to(k);
        let v = a
            .components()
            .iter()
            .zip(b.components())
            .map(|(x, y)| x.add(y))
            .collect();
        Self::from_components(k, v)
    }

    /// Componentwise subtraction after upward embedding.
    #[must_use]
    pub fn sub(&self, rhs: &Self) -> Self {
        let k = self.kind().max(rhs.kind());
        let a = self.embed_to(k);
        let b = rhs.embed_to(k);
        let v = a
            .components()
            .iter()
            .zip(b.components())
            .map(|(x, y)| x.sub(y))
            .collect();
        Self::from_components(k, v)
    }

    /// Exact Cayley–Dickson product `(a, b) * (c, d) = (a*c - conj(d)*b, d*a + b*conj(c))`.
    #[must_use]
    pub fn mul(&self, rhs: &Self) -> Self {
        let k = self.kind().max(rhs.kind());
        match (self.embed_to(k), rhs.embed_to(k)) {
            (Self::Real(a), Self::Real(b)) => Self::Real(a.mul(&b)),
            (Self::Complex(a), Self::Complex(b)) => Self::Complex(cd_mul2_int(&a, &b)),
            (Self::Quat(a), Self::Quat(b)) => Self::Quat(cd_mul4_int(&a, &b)),
            (Self::Oct(a), Self::Oct(b)) => Self::Oct(cd_mul8_int(&a, &b)),
            _ => Self::one(k),
        }
    }

    /// Power-associative non-negative integer exponentiation (`x^n`).
    #[must_use]
    pub fn pow_u32(&self, mut exp: u32) -> Self {
        let mut acc = Self::one(self.kind());
        let mut base = self.clone();
        while exp > 0 {
            if exp % 2 == 1 {
                acc = acc.mul(&base);
            }
            exp /= 2;
            if exp > 0 {
                base = base.mul(&base);
            }
        }
        acc
    }
}

fn cd_conj2_int(x: &[Int; 2]) -> [Int; 2] {
    [x[0].clone(), x[1].neg()]
}

fn cd_conj4_int(x: &[Int; 4]) -> [Int; 4] {
    [x[0].clone(), x[1].neg(), x[2].neg(), x[3].neg()]
}

fn cd_mul2_int(x: &[Int; 2], y: &[Int; 2]) -> [Int; 2] {
    [
        x[0].mul(&y[0]).sub(&x[1].mul(&y[1])),
        x[0].mul(&y[1]).add(&x[1].mul(&y[0])),
    ]
}

fn cd_mul4_int(x: &[Int; 4], y: &[Int; 4]) -> [Int; 4] {
    let a = [x[0].clone(), x[1].clone()];
    let b = [x[2].clone(), x[3].clone()];
    let c = [y[0].clone(), y[1].clone()];
    let d = [y[2].clone(), y[3].clone()];
    let ac = cd_mul2_int(&a, &c);
    let cd_b = cd_mul2_int(&cd_conj2_int(&d), &b);
    let da = cd_mul2_int(&d, &a);
    let b_cc = cd_mul2_int(&b, &cd_conj2_int(&c));
    [
        ac[0].sub(&cd_b[0]),
        ac[1].sub(&cd_b[1]),
        da[0].add(&b_cc[0]),
        da[1].add(&b_cc[1]),
    ]
}

fn cd_mul8_int(x: &[Int; 8], y: &[Int; 8]) -> [Int; 8] {
    let a = [x[0].clone(), x[1].clone(), x[2].clone(), x[3].clone()];
    let b = [x[4].clone(), x[5].clone(), x[6].clone(), x[7].clone()];
    let c = [y[0].clone(), y[1].clone(), y[2].clone(), y[3].clone()];
    let d = [y[4].clone(), y[5].clone(), y[6].clone(), y[7].clone()];
    let ac = cd_mul4_int(&a, &c);
    let cd_b = cd_mul4_int(&cd_conj4_int(&d), &b);
    let da = cd_mul4_int(&d, &a);
    let b_cc = cd_mul4_int(&b, &cd_conj4_int(&c));
    [
        ac[0].sub(&cd_b[0]),
        ac[1].sub(&cd_b[1]),
        ac[2].sub(&cd_b[2]),
        ac[3].sub(&cd_b[3]),
        da[0].add(&b_cc[0]),
        da[1].add(&b_cc[1]),
        da[2].add(&b_cc[2]),
        da[3].add(&b_cc[3]),
    ]
}
