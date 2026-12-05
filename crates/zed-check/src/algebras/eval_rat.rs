//! Exact arbitrary-precision (`Rat`) Cayley–Dickson division-algebra evaluator
//! and Hurwitz / associativity / commutativity / alternativity / power-associativity
//! law verifiers (`design/04-05 §8.1`).

#![forbid(unsafe_code)]

use zed_num::Rat;

use super::eval::CdInt;
use super::model::DivisionAlgebraKind;

/// Exact arbitrary-precision rational Cayley–Dickson division-algebra value (`Rat`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CdRat {
    /// Dimension 1 (`rat`).
    Real(Rat),
    /// Dimension 2 (`complex(rat)`).
    Complex([Rat; 2]),
    /// Dimension 4 (`quat(rat)`).
    Quat([Rat; 4]),
    /// Dimension 8 (`oct(rat)`).
    Oct([Rat; 8]),
}

impl CdRat {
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
        let z = Rat::zero();
        let o = Rat::one();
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

    /// Embeds `self` upward into `target`.
    #[must_use]
    pub fn embed_to(&self, target: DivisionAlgebraKind) -> Self {
        let c = self.components();
        let mut out = vec![Rat::zero(); usize::from(target.dimension())];
        for (dst, src) in out.iter_mut().zip(c.iter()) {
            *dst = src.clone();
        }
        Self::from_components(target, out)
    }

    /// Flat component slice (`len` in `{1, 2, 4, 8}`).
    #[must_use]
    pub fn components(&self) -> &[Rat] {
        match self {
            Self::Real(a) => std::slice::from_ref(a),
            Self::Complex(v) => v,
            Self::Quat(v) => v,
            Self::Oct(v) => v,
        }
    }

    fn from_components(kind: DivisionAlgebraKind, v: Vec<Rat>) -> Self {
        let mut it = v.into_iter();
        let mut next = || it.next().unwrap_or_else(Rat::zero);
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

    /// Cayley–Dickson conjugate `conj((a, b)) = (conj(a), -b)`.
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
    pub fn norm_sq(&self) -> Rat {
        let mut acc = Rat::zero();
        for x in self.components() {
            acc = acc.add(&x.mul(x));
        }
        acc
    }

    /// Exact multiplicative inverse `conj(x) / normSq(x)` (`None` iff `x == 0`).
    #[must_use]
    pub fn inv(&self) -> Option<Self> {
        let n = self.norm_sq();
        if n.is_zero() {
            return None;
        }
        let c = self.conj();
        let v = c
            .components()
            .iter()
            .map(|x| x.div(&n).unwrap_or_default())
            .collect();
        Some(Self::from_components(self.kind(), v))
    }

    /// Exact Cayley–Dickson product `(a, b) * (c, d) = (a*c - conj(d)*b, d*a + b*conj(c))`.
    #[must_use]
    pub fn mul(&self, rhs: &Self) -> Self {
        let k = self.kind().max(rhs.kind());
        match (self.embed_to(k), rhs.embed_to(k)) {
            (Self::Real(a), Self::Real(b)) => Self::Real(a.mul(&b)),
            (Self::Complex(a), Self::Complex(b)) => Self::Complex(cd_mul2_rat(&a, &b)),
            (Self::Quat(a), Self::Quat(b)) => Self::Quat(cd_mul4_rat(&a, &b)),
            (Self::Oct(a), Self::Oct(b)) => Self::Oct(cd_mul8_rat(&a, &b)),
            _ => Self::one(k),
        }
    }

    /// Exact commutative division (`Real` / `Complex` only; returns `None` on `Quat`/`Oct` or zero divisor).
    #[must_use]
    pub fn div(&self, rhs: &Self) -> Option<Self> {
        let k = self.kind().max(rhs.kind());
        if matches!(k, DivisionAlgebraKind::Quat | DivisionAlgebraKind::Oct) {
            return None;
        }
        let inv_rhs = rhs.inv()?;
        Some(self.mul(&inv_rhs))
    }

    /// Power-associative integer exponentiation (`x^exp`, supporting negative exponents for nonzero `x`).
    #[must_use]
    pub fn pow_i32(&self, exp: i32) -> Option<Self> {
        let (base, mut n) = if exp < 0 {
            (self.inv()?, exp.unsigned_abs())
        } else {
            (self.clone(), exp.unsigned_abs())
        };
        let mut acc = Self::one(self.kind());
        let mut cur = base;
        while n > 0 {
            if n % 2 == 1 {
                acc = acc.mul(&cur);
            }
            n /= 2;
            if n > 0 {
                cur = cur.mul(&cur);
            }
        }
        Some(acc)
    }
}

fn cd_conj2_rat(x: &[Rat; 2]) -> [Rat; 2] {
    [x[0].clone(), x[1].neg()]
}

fn cd_conj4_rat(x: &[Rat; 4]) -> [Rat; 4] {
    [x[0].clone(), x[1].neg(), x[2].neg(), x[3].neg()]
}

fn cd_mul2_rat(x: &[Rat; 2], y: &[Rat; 2]) -> [Rat; 2] {
    [
        x[0].mul(&y[0]).sub(&x[1].mul(&y[1])),
        x[0].mul(&y[1]).add(&x[1].mul(&y[0])),
    ]
}

fn cd_mul4_rat(x: &[Rat; 4], y: &[Rat; 4]) -> [Rat; 4] {
    let a = [x[0].clone(), x[1].clone()];
    let b = [x[2].clone(), x[3].clone()];
    let c = [y[0].clone(), y[1].clone()];
    let d = [y[2].clone(), y[3].clone()];
    let ac = cd_mul2_rat(&a, &c);
    let cd_b = cd_mul2_rat(&cd_conj2_rat(&d), &b);
    let da = cd_mul2_rat(&d, &a);
    let b_cc = cd_mul2_rat(&b, &cd_conj2_rat(&c));
    [
        ac[0].sub(&cd_b[0]),
        ac[1].sub(&cd_b[1]),
        da[0].add(&b_cc[0]),
        da[1].add(&b_cc[1]),
    ]
}

fn cd_mul8_rat(x: &[Rat; 8], y: &[Rat; 8]) -> [Rat; 8] {
    let a = [x[0].clone(), x[1].clone(), x[2].clone(), x[3].clone()];
    let b = [x[4].clone(), x[5].clone(), x[6].clone(), x[7].clone()];
    let c = [y[0].clone(), y[1].clone(), y[2].clone(), y[3].clone()];
    let d = [y[4].clone(), y[5].clone(), y[6].clone(), y[7].clone()];
    let ac = cd_mul4_rat(&a, &c);
    let cd_b = cd_mul4_rat(&cd_conj4_rat(&d), &b);
    let da = cd_mul4_rat(&d, &a);
    let b_cc = cd_mul4_rat(&b, &cd_conj4_rat(&c));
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

/// Result of checking the two Hurwitz normed division algebra identities on `(x, y)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HurwitzCheck {
    /// `conj(x * y) == conj(y) * conj(x)`.
    pub conj_anti_homomorphism: bool,
    /// `normSq(x * y) == normSq(x) * normSq(y)`.
    pub norm_multiplicative: bool,
}

/// Verifies both Hurwitz identities exactly over `Int`.
#[must_use]
pub fn verify_hurwitz_int(x: &CdInt, y: &CdInt) -> HurwitzCheck {
    let xy = x.mul(y);
    HurwitzCheck {
        conj_anti_homomorphism: xy.conj() == y.conj().mul(&x.conj()),
        norm_multiplicative: xy.norm_sq() == x.norm_sq().mul(&y.norm_sq()),
    }
}

/// Verifies both Hurwitz identities exactly over `Rat`.
#[must_use]
pub fn verify_hurwitz_rat(x: &CdRat, y: &CdRat) -> HurwitzCheck {
    let xy = x.mul(y);
    HurwitzCheck {
        conj_anti_homomorphism: xy.conj() == y.conj().mul(&x.conj()),
        norm_multiplicative: xy.norm_sq() == x.norm_sq().mul(&y.norm_sq()),
    }
}

/// Checks exact associativity `(a * b) * c == a * (b * c)` over `Int`.
#[must_use]
pub fn is_associative_triple_int(a: &CdInt, b: &CdInt, c: &CdInt) -> bool {
    a.mul(b).mul(c) == a.mul(&b.mul(c))
}

/// Checks exact associativity `(a * b) * c == a * (b * c)` over `Rat`.
#[must_use]
pub fn is_associative_triple_rat(a: &CdRat, b: &CdRat, c: &CdRat) -> bool {
    a.mul(b).mul(c) == a.mul(&b.mul(c))
}

/// Checks exact commutativity `a * b == b * a` over `Int`.
#[must_use]
pub fn is_commutative_pair_int(a: &CdInt, b: &CdInt) -> bool {
    a.mul(b) == b.mul(a)
}

/// Checks exact commutativity `a * b == b * a` over `Rat`.
#[must_use]
pub fn is_commutative_pair_rat(a: &CdRat, b: &CdRat) -> bool {
    a.mul(b) == b.mul(a)
}

/// Checks left & right alternativity `(a*a)*b == a*(a*b)` and `(b*a)*a == b*(a*a)` over `Int`.
#[must_use]
pub fn is_alternative_pair_int(a: &CdInt, b: &CdInt) -> bool {
    let aa = a.mul(a);
    aa.mul(b) == a.mul(&a.mul(b)) && b.mul(a).mul(a) == b.mul(&aa)
}

/// Checks left & right alternativity `(a*a)*b == a*(a*b)` and `(b*a)*a == b*(a*a)` over `Rat`.
#[must_use]
pub fn is_alternative_pair_rat(a: &CdRat, b: &CdRat) -> bool {
    let aa = a.mul(a);
    aa.mul(b) == a.mul(&a.mul(b)) && b.mul(a).mul(a) == b.mul(&aa)
}

/// Checks power-associativity `(a * a) * a == a * (a * a)` over `Int`.
#[must_use]
pub fn is_power_associative_int(a: &CdInt) -> bool {
    let aa = a.mul(a);
    aa.mul(a) == a.mul(&aa)
}

/// Checks power-associativity `(a * a) * a == a * (a * a)` over `Rat`.
#[must_use]
pub fn is_power_associative_rat(a: &CdRat) -> bool {
    let aa = a.mul(a);
    aa.mul(a) == a.mul(&aa)
}
