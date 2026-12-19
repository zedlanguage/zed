//! Double-double (`~106`-bit) arithmetic and high-precision transcendental
//! evaluators (`sin`, `cos`, `exp`, `ln`) for Ziv two-path correctly-rounded
//! (`<= 0.5 ULP`) elementary functions with zero heap allocation (`0 B`).

#![forbid(unsafe_code)]

/// Double-double floating-point number representing `hi + lo` with
/// `|lo| <= 0.5 * ulp(hi)`.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Dd {
    /// Leading 53-bit component.
    pub(crate) hi: f64,
    /// Trailing 53-bit rounding residual.
    pub(crate) lo: f64,
}

pub(crate) const LN2_HI: f64 = f64::from_bits(0x3fe6_2e42_fefa_39ef);
pub(crate) const LN2_LO: f64 = f64::from_bits(0x3c7a_bc9e_3b39_803f);
const LN2_TINY: f64 = f64::from_bits(0x3907_b57a_079a_1934);
const INV_LN2: f64 = core::f64::consts::LOG2_E;

/// Exact Knuth TwoSum: `a + b == s + e`.
#[inline]
pub(crate) fn two_sum(a: f64, b: f64) -> Dd {
    let s = a + b;
    let v = s - a;
    let e = (a - (s - v)) + (b - v);
    Dd { hi: s, lo: e }
}

/// Exact FastTwoSum requiring `|a| >= |b|`: `a + b == s + e`.
#[inline]
pub(crate) fn quick_two_sum(a: f64, b: f64) -> Dd {
    let s = a + b;
    let e = b - (s - a);
    Dd { hi: s, lo: e }
}

/// Exact TwoProd via IEEE-754 fused multiply-add: `a * b == p + e`.
#[inline]
pub(crate) fn two_prod(a: f64, b: f64) -> Dd {
    let p = a * b;
    let e = a.mul_add(b, -p);
    Dd { hi: p, lo: e }
}

impl Dd {
    /// Constructs a double-double from a single `f64`.
    #[inline]
    pub(crate) const fn from_f64(hi: f64) -> Self {
        Self { hi, lo: 0.0 }
    }

    /// Constructs a double-double from `(hi, lo)` components.
    #[inline]
    pub(crate) const fn new(hi: f64, lo: f64) -> Self {
        Self { hi, lo }
    }

    /// Negates `self`.
    #[inline]
    pub(crate) const fn neg(self) -> Self {
        Self {
            hi: -self.hi,
            lo: -self.lo,
        }
    }

    /// Adds two double-doubles to `~106`-bit precision.
    #[inline]
    pub(crate) fn add(self, rhs: Self) -> Self {
        let s = two_sum(self.hi, rhs.hi);
        let t = two_sum(self.lo, rhs.lo);
        let c = s.lo + t.hi;
        let v = quick_two_sum(s.hi, c);
        quick_two_sum(v.hi, t.lo + v.lo)
    }

    /// Adds a scalar `f64` to a double-double.
    #[inline]
    pub(crate) fn add_f64(self, rhs: f64) -> Self {
        let s = two_sum(self.hi, rhs);
        quick_two_sum(s.hi, s.lo + self.lo)
    }

    /// Multiplies two double-doubles to `~106`-bit precision.
    #[inline]
    pub(crate) fn mul(self, rhs: Self) -> Self {
        let p = two_prod(self.hi, rhs.hi);
        let c = self.hi.mul_add(rhs.lo, self.lo * rhs.hi);
        quick_two_sum(p.hi, p.lo + c)
    }

    /// Multiplies a double-double by a scalar `f64`.
    #[inline]
    pub(crate) fn mul_f64(self, rhs: f64) -> Self {
        let p = two_prod(self.hi, rhs);
        quick_two_sum(p.hi, p.lo + self.lo * rhs)
    }

    /// Squares a double-double to `~106`-bit precision.
    #[inline]
    pub(crate) fn sqr(self) -> Self {
        let p = two_prod(self.hi, self.hi);
        let c = (2.0 * self.hi) * self.lo;
        quick_two_sum(p.hi, p.lo + c)
    }

    /// Divides `self` by `rhs` to `~106`-bit precision.
    #[inline]
    pub(crate) fn div(self, rhs: Self) -> Self {
        let q1 = self.hi / rhs.hi;
        let r = self.add(rhs.mul_f64(-q1));
        let q2 = r.hi / rhs.hi;
        let r2 = r.add(rhs.mul_f64(-q2));
        let q3 = r2.hi / rhs.hi;
        let s = quick_two_sum(q1, q2);
        s.add_f64(q3)
    }

    /// Rounds `self` to nearest-even `f64`.
    #[inline]
    pub(crate) fn to_f64(self) -> f64 {
        self.hi + self.lo
    }
}

/// Exact `(-1)^k / (2k+1)!` for `k = 1..=13` (`r^3 .. r^27`), truncation `< 2^-112`.
const SIN_DD: [(f64, f64); 13] = [
    (-0.16666666666666666, -9.25185853854297e-18),
    (0.008333333333333333, 1.1564823173178714e-19),
    (-0.0001984126984126984, -1.7209558293420705e-22),
    (2.755_731_922_398_589_3e-6, -1.858393274046472e-22),
    (-2.505210838544172e-08, 1.448814070935912e-24),
    (1.6059043836821613e-10, 1.2585294588752098e-26),
    (-7.647163731819816e-13, -7.03872877733453e-30),
    (2.8114572543455206e-15, 1.6508842730861433e-31),
    (-8.22063524662433e-18, -2.2141894119604265e-34),
    (1.9572941063391263e-20, -1.3643503830087908e-36),
    (-3.868170170630684e-23, 8.843177655482344e-40),
    (6.446950284384474e-26, -1.9330404233703465e-42),
    (-9.183689863795546e-29, -1.4303150396787322e-45),
];

/// Exact `(-1)^k / (2k)!` for `k = 2..=14` (`r^4 .. r^28`), truncation `< 2^-116`.
const COS_DD: [(f64, f64); 13] = [
    (0.041666666666666664, 2.3129646346357427e-18),
    (-0.001388888888888889, 5.300543954373577e-20),
    (2.48015873015873e-05, 2.1511947866775882e-23),
    (-2.755731922398589e-07, -2.3767714622250297e-23),
    (2.08767569878681e-09, -1.20734505911326e-25),
    (-1.1470745597729725e-11, -2.0655512752830745e-28),
    (4.779477332387385e-14, 4.399205485834081e-31),
    (-1.5619206968586225e-16, -1.1910679660273754e-32),
    (4.110317623312165e-19, 1.4412973378659527e-36),
    (-8.896791392450574e-22, 7.911402614872376e-38),
    (1.6117375710961184e-24, -3.6846573564509766e-41),
    (-2.4795962632247976e-27, 1.2953730964765229e-43),
    (3.279889237069838e-30, 1.5117542744029879e-46),
];

/// Exact `1 / k!` for `k = 2..=25`, truncation `< 2^-126` on `|r| <= ln(2)/2`.
const EXP_DD: [(f64, f64); 24] = [
    (0.5, 0.0),
    (0.16666666666666666, 9.25185853854297e-18),
    (0.041666666666666664, 2.3129646346357427e-18),
    (0.008333333333333333, 1.1564823173178714e-19),
    (0.001388888888888889, -5.300543954373577e-20),
    (0.0001984126984126984, 1.7209558293420705e-22),
    (2.48015873015873e-05, 2.1511947866775882e-23),
    (2.755_731_922_398_589_3e-6, -1.858393274046472e-22),
    (2.755731922398589e-07, 2.3767714622250297e-23),
    (2.505210838544172e-08, -1.448814070935912e-24),
    (2.08767569878681e-09, -1.20734505911326e-25),
    (1.6059043836821613e-10, 1.2585294588752098e-26),
    (1.1470745597729725e-11, 2.0655512752830745e-28),
    (7.647163731819816e-13, 7.03872877733453e-30),
    (4.779477332387385e-14, 4.399205485834081e-31),
    (2.8114572543455206e-15, 1.6508842730861433e-31),
    (1.5619206968586225e-16, 1.1910679660273754e-32),
    (8.22063524662433e-18, 2.2141894119604265e-34),
    (4.110317623312165e-19, 1.4412973378659527e-36),
    (1.9572941063391263e-20, -1.3643503830087908e-36),
    (8.896791392450574e-22, -7.911402614872376e-38),
    (3.868170170630684e-23, -8.843177655482344e-40),
    (1.6117375710961184e-24, -3.6846573564509766e-41),
    (6.446950284384474e-26, -1.9330404233703465e-42),
];

/// Exact `1 / (2k + 1)` for `k = 1..=22` (`1/3 .. 1/45`), truncation `< 2^-117`.
const LN_DD: [(f64, f64); 22] = [
    (0.3333333333333333, 1.850371707708594e-17),
    (0.2, -1.1102230246251566e-17),
    (0.14285714285714285, 7.93016446160826e-18),
    (0.1111111111111111, 6.1679056923619804e-18),
    (0.09090909090909091, -2.523234146875356e-18),
    (0.07692307692307693, -4.270088556250602e-18),
    (0.06666666666666667, 9.251858538542971e-19),
    (0.058823529411764705, 8.163404592832033e-19),
    (0.05263157894736842, 2.921639538487254e-18),
    (0.047619047619047616, 2.64338815386942e-18),
    (0.043478260869565216, 1.206764157201257e-18),
    (0.04, -8.326672684688674e-19),
    (0.037037037037037035, 2.05596856412066e-18),
    (0.034482758620689655, 4.785444071660157e-19),
    (0.03225806451612903, 8.953411488912552e-19),
    (0.030303030303030304, -8.410780489584519e-19),
    (0.02857142857142857, 8.921435019309293e-19),
    (0.02702702702702703, -1.50030138462859e-18),
    (0.02564102564102564, 8.896017825522087e-19),
    (0.024390243902439025, -8.46206573647223e-19),
    (0.023255813953488372, 3.2273925134452225e-19),
    (0.022222222222222223, -8.480870326997723e-19),
];

/// Evaluates `sin(r)` on `|r| <= pi/4` in `~106`-bit double-double precision.
pub(crate) fn sin_dd(r: Dd) -> Dd {
    let q = r.sqr();
    let mut acc = Dd::new(SIN_DD[12].0, SIN_DD[12].1);
    let mut i = 12usize;
    while i > 0 {
        i -= 1;
        acc = acc.mul(q).add(Dd::new(SIN_DD[i].0, SIN_DD[i].1));
    }
    r.add(r.mul(q).mul(acc))
}

/// Evaluates `cos(r)` on `|r| <= pi/4` in `~106`-bit double-double precision.
pub(crate) fn cos_dd(r: Dd) -> Dd {
    let q = r.sqr();
    let mut acc = Dd::new(COS_DD[12].0, COS_DD[12].1);
    let mut i = 12usize;
    while i > 0 {
        i -= 1;
        acc = acc.mul(q).add(Dd::new(COS_DD[i].0, COS_DD[i].1));
    }
    let half_q = q.mul_f64(-0.5);
    let lead = Dd::from_f64(1.0).add(half_q);
    lead.add(q.sqr().mul(acc))
}

/// Evaluates `exp(x)` in `~106`-bit double-double precision with exact
/// single-rounding into IEEE-754 normals and subnormals.
pub(crate) fn exp_dd(x: f64) -> f64 {
    let kf = (x * INV_LN2).round_ties_even();
    let k = kf as i32;
    let p_hi = two_prod(kf, LN2_HI);
    let p_lo = two_prod(kf, LN2_LO);
    let k_ln2 = p_hi.add(p_lo).add_f64(kf * LN2_TINY);
    let r = Dd::from_f64(x).add(k_ln2.neg());

    let mut acc = Dd::new(EXP_DD[23].0, EXP_DD[23].1);
    let mut i = 23usize;
    while i > 0 {
        i -= 1;
        acc = acc.mul(r).add(Dd::new(EXP_DD[i].0, EXP_DD[i].1));
    }
    let res = Dd::from_f64(1.0).add(r).add(r.sqr().mul(acc));
    round_dd_scale2(res, k)
}

/// Rounds positive `v * 2^k` (`0.5 <= v.hi < 2.0`) to nearest-even `f64`
/// with exact single-rounding for subnormals (`k < -1022`).
fn round_dd_scale2(v: Dd, mut k: i32) -> f64 {
    let mut norm = quick_two_sum(v.hi, v.lo);
    let bits = norm.hi.to_bits();
    let exp_unbiased = ((bits >> 52) & 0x7ff) as i32 - 1023;
    k += exp_unbiased;
    if exp_unbiased != 0 {
        let scale = f64::from_bits(((1023 - exp_unbiased) as u64) << 52);
        norm = Dd::new(norm.hi * scale, norm.lo * scale);
    }
    if k > 1023 {
        return f64::INFINITY;
    }
    if k >= -1022 {
        let rounded = norm.hi + norm.lo;
        let rbits = rounded.to_bits();
        let rexp = ((rbits >> 52) & 0x7ff) as i32 - 1023;
        let total = k + rexp;
        if total > 1023 {
            return f64::INFINITY;
        }
        return f64::from_bits((rbits & 0x000f_ffff_ffff_ffff) | (((total + 1023) as u64) << 52));
    }
    let shift = (-1022 - k) as u32;
    if shift > 53 {
        return 0.0;
    }
    let sig = (1u64 << 52) | (norm.hi.to_bits() & 0x000f_ffff_ffff_ffff);
    let mut q = sig >> shift;
    let rem = sig & ((1u64 << shift) - 1);
    let half = 1u64 << (shift - 1);
    if rem > half || (rem == half && (norm.lo > 0.0 || (norm.lo == 0.0 && (q & 1) == 1))) {
        q += 1;
    }
    f64::from_bits(q)
}

/// Evaluates `ln(x)` for finite `x > 0` in `~106`-bit double-double precision.
pub(crate) fn ln_dd(x: f64) -> f64 {
    let (mut m, mut k) = decompose_pos_f64(x);
    if m >= core::f64::consts::SQRT_2 {
        m *= 0.5;
        k += 1;
    }
    let num = two_sum(m, -1.0);
    let den = two_sum(m, 1.0);
    let u = num.div(den);
    let q = u.sqr();
    let mut acc = Dd::new(LN_DD[21].0, LN_DD[21].1);
    let mut i = 21usize;
    while i > 0 {
        i -= 1;
        acc = acc.mul(q).add(Dd::new(LN_DD[i].0, LN_DD[i].1));
    }
    let poly = u.mul_f64(2.0).mul(Dd::from_f64(1.0).add(q.mul(acc)));
    if k == 0 {
        return poly.to_f64();
    }
    let kf = f64::from(k);
    let k_ln2 = two_prod(kf, LN2_HI)
        .add(two_prod(kf, LN2_LO))
        .add_f64(kf * LN2_TINY);
    k_ln2.add(poly).to_f64()
}

/// Decomposes finite positive `x` into `(m, k)` with `1.0 <= m < 2.0` and
/// `x == m * 2^k` (exact for normals and subnormals).
#[inline]
pub(crate) fn decompose_pos_f64(x: f64) -> (f64, i32) {
    let mut bits = x.to_bits();
    let mut exp_bias = ((bits >> 52) & 0x7ff) as i32;
    let mut k = 0i32;
    if exp_bias == 0 {
        let scaled = x * f64::from_bits((1023 + 54) << 52);
        bits = scaled.to_bits();
        exp_bias = ((bits >> 52) & 0x7ff) as i32;
        k = -54;
    }
    k += exp_bias - 1023;
    let m = f64::from_bits((bits & 0x000f_ffff_ffff_ffff) | (1023u64 << 52));
    (m, k)
}
