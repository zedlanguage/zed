//! Outward-rounded rational elementary interval enclosures (`sqrt`, `exp`, `log`,
//! `sin`, `cos`) for frontend `@approx` checking (`zed-check::error_bounds`).

#![forbid(unsafe_code)]

use zed_num::{Int, Rat};
use zed_span::Span;

use super::interval::{iv_add, iv_inflate, iv_mul, iv_neg, iv_pt, round_down, round_up};
use super::{BoundInterval, ErrorBoundRefusal, rat_inv_pow2, rat_pow2};

const MAX_SHIFT: u16 = 256;

pub(super) fn iv_sqrt(a: &BoundInterval, span: Span) -> Result<BoundInterval, ErrorBoundRefusal> {
    if a.lo.is_negative() {
        return Err(ErrorBoundRefusal::Singularity {
            span,
            op: "sqrt",
            interval: a.clone(),
        });
    }
    let lo = sqrt_bound(&a.lo, false, span, a)?;
    let hi = sqrt_bound(&a.hi, true, span, a)?;
    Ok(BoundInterval { lo, hi })
}

fn sqrt_bound(
    r: &Rat,
    round_up_hi: bool,
    span: Span,
    iv: &BoundInterval,
) -> Result<Rat, ErrorBoundRefusal> {
    if !r.is_positive() {
        return Ok(Rat::zero());
    }
    let mag = (r.num_ref().bit_len() as i64) - (r.den_ref().bit_len() as i64);
    let q = mag.div_euclid(2);
    if q.unsigned_abs() > 1024 {
        return Err(ErrorBoundRefusal::Singularity {
            span,
            op: "sqrt",
            interval: iv.clone(),
        });
    }
    let sh2 = (q.unsigned_abs() * 2) as u16;
    let rn = if q >= 0 {
        r.mul(&rat_inv_pow2(sh2))
    } else {
        r.mul(&rat_pow2(sh2))
    };
    let k: u16 = 40;
    let s2 = rat_pow2(k * 2);
    let s = if round_up_hi {
        let u = rn.mul(&s2).ceil();
        let mut t = int_isqrt(&u);
        if t.mul(&t) < u {
            t = t.add(&Int::one());
        }
        t
    } else {
        int_isqrt(&rn.mul(&s2).floor())
    };
    let base = Rat::new(s, Int::pow2(k)).unwrap_or_default();
    let sh = q.unsigned_abs() as u16;
    Ok(if q >= 0 {
        base.mul(&rat_pow2(sh))
    } else {
        base.mul(&rat_inv_pow2(sh))
    })
}

fn int_isqrt(n: &Int) -> Int {
    if !n.is_positive() {
        return Int::zero();
    }
    let mut x = Int::pow2(u16::try_from(n.bit_len().div_ceil(2)).unwrap_or(MAX_SHIFT));
    let two = Int::from(2);
    loop {
        let q = n.div_floor(&x).unwrap_or_default();
        let next = x.add(&q).div_floor(&two).unwrap_or_default();
        if next >= x {
            return x;
        }
        x = next;
    }
}

pub(super) fn iv_exp(a: &BoundInterval, span: Span) -> Result<BoundInterval, ErrorBoundRefusal> {
    let cap = Rat::from_int(Int::from(200));
    if a.hi > cap || a.lo < cap.neg() {
        return Err(ErrorBoundRefusal::Singularity {
            span,
            op: "exp",
            interval: a.clone(),
        });
    }
    Ok(BoundInterval {
        lo: exp_pt(&a.lo).lo,
        hi: exp_pt(&a.hi).hi,
    })
}

fn exp_pt(r: &Rat) -> BoundInterval {
    let mut t = r.clone();
    let mut h = 0u32;
    let half = rat_inv_pow2(1);
    while t.abs() > half {
        t = t.mul(&half);
        h += 1;
    }
    let mut sum = Rat::one();
    let mut term = Rat::one();
    for k in 1u64..=10 {
        term = term
            .mul(&t)
            .div(&Rat::from_int(Int::from(k)))
            .unwrap_or_default();
        sum = sum.add(&term);
    }
    let rem = term
        .abs()
        .mul(&t.abs())
        .mul(&Rat::from_int(Int::from(2)))
        .div(&Rat::from_int(Int::from(11)))
        .unwrap_or_default();
    let mut iv = BoundInterval {
        lo: round_down(&sum.sub(&rem)),
        hi: round_up(&sum.add(&rem)),
    };
    if iv.lo.is_negative() {
        iv.lo = Rat::zero();
    }
    for _ in 0..h {
        iv = iv_mul(&iv, &iv);
    }
    iv
}

pub(super) fn iv_log(a: &BoundInterval, span: Span) -> Result<BoundInterval, ErrorBoundRefusal> {
    if !a.lo.is_positive() {
        return Err(ErrorBoundRefusal::Singularity {
            span,
            op: "log",
            interval: a.clone(),
        });
    }
    let lo = log_point(&a.lo, span, a)?.lo;
    let hi = log_point(&a.hi, span, a)?.hi;
    Ok(BoundInterval { lo, hi })
}

fn log_near_one(u: &Rat) -> BoundInterval {
    let z = u
        .sub(&Rat::one())
        .div(&u.add(&Rat::one()))
        .unwrap_or_default();
    let z2 = z.mul(&z);
    let mut sum = Rat::zero();
    let mut pow = z;
    for j in 0u64..12 {
        sum = sum.add(
            &pow.div(&Rat::from_int(Int::from(2 * j + 1)))
                .unwrap_or_default(),
        );
        pow = pow.mul(&z2);
    }
    let two = Rat::from_int(Int::from(2));
    let rem = two
        .mul(&pow.abs())
        .div(&Rat::from_int(Int::from(25)).mul(&Rat::one().sub(&z2)))
        .unwrap_or_default();
    let c = two.mul(&sum);
    BoundInterval {
        lo: round_down(&c.sub(&rem)),
        hi: round_up(&c.add(&rem)),
    }
}

fn log_point(r: &Rat, span: Span, iv: &BoundInterval) -> Result<BoundInterval, ErrorBoundRefusal> {
    let raw_k = (r.num_ref().bit_len() as i64) - (r.den_ref().bit_len() as i64);
    if raw_k.unsigned_abs() > 16_384 {
        return Err(ErrorBoundRefusal::Singularity {
            span,
            op: "log",
            interval: iv.clone(),
        });
    }
    let s = raw_k.unsigned_abs() as u16;
    let mut k = if raw_k >= 0 {
        i64::from(s)
    } else {
        -i64::from(s)
    };
    let mut m = if raw_k >= 0 {
        r.mul(&rat_inv_pow2(s))
    } else {
        r.mul(&rat_pow2(s))
    };
    let q34 = Rat::new(Int::from(3), Int::from(4)).unwrap_or_default();
    let q32 = Rat::new(Int::from(3), Int::from(2)).unwrap_or_default();
    let two = Rat::from_int(Int::from(2));
    let half = rat_inv_pow2(1);
    while m > q32 {
        m = m.mul(&half);
        k += 1;
    }
    while m < q34 {
        m = m.mul(&two);
        k -= 1;
    }
    let lm = log_near_one(&m);
    Ok(if k == 0 {
        lm
    } else {
        iv_add(
            &lm,
            &iv_mul(&iv_pt(Rat::from_int(Int::from(k))), &log_near_one(&two)),
        )
    })
}

pub(super) fn iv_trig(a: &BoundInterval, is_sin: bool) -> BoundInterval {
    let neg_one = Rat::from_int(Int::from(-1));
    let half = rat_inv_pow2(1);
    let hw = a.hi.sub(&a.lo).mul(&half);
    let mid = a.lo.add(&a.hi).mul(&half);
    if hw >= Rat::from_int(Int::from(2)) || mid.abs() > Rat::from_int(Int::from(4)) {
        return BoundInterval {
            lo: neg_one,
            hi: Rat::one(),
        };
    }
    let (sm, cm) = sin_cos_small(&mid);
    let (vm, dm) = if is_sin { (sm, cm) } else { (cm, iv_neg(&sm)) };
    let delta = BoundInterval {
        lo: hw.neg(),
        hi: hw.clone(),
    };
    let quad = hw.mul(&hw).mul(&half);
    let raw = iv_inflate(&iv_add(&vm, &iv_mul(&dm, &delta)), &quad);
    BoundInterval {
        lo: if raw.lo < neg_one { neg_one } else { raw.lo },
        hi: if raw.hi > Rat::one() {
            Rat::one()
        } else {
            raw.hi
        },
    }
}

fn sin_cos_small(t: &Rat) -> (BoundInterval, BoundInterval) {
    let t2 = t.mul(t);
    let (mut ss, mut cs) = (Rat::zero(), Rat::zero());
    let (mut st, mut ct) = (t.clone(), Rat::one());
    for k in 0u64..10 {
        if k % 2 == 0 {
            ss = ss.add(&st);
            cs = cs.add(&ct);
        } else {
            ss = ss.sub(&st);
            cs = cs.sub(&ct);
        }
        let sd = Rat::from_int(Int::from((2 * k + 2) * (2 * k + 3)));
        let cd = Rat::from_int(Int::from((2 * k + 1) * (2 * k + 2)));
        st = st.mul(&t2).div(&sd).unwrap_or_default();
        ct = ct.mul(&t2).div(&cd).unwrap_or_default();
    }
    let (sr, cr) = (st.abs(), ct.abs());
    (
        BoundInterval {
            lo: round_down(&ss.sub(&sr)),
            hi: round_up(&ss.add(&sr)),
        },
        BoundInterval {
            lo: round_down(&cs.sub(&cr)),
            hi: round_up(&cs.add(&cr)),
        },
    )
}
