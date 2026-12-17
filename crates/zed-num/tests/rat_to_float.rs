//! Exact single-rounding `Rat -> {f64, f32, CanonF16, CanonBf16}` tests.

#![forbid(unsafe_code)]

use zed_num::{CanonBf16, CanonF16, Int, NumError, Rat};

fn pow2_rat(exp: i32) -> Result<Rat, NumError> {
    if exp >= 0 {
        let p = Int::from(2).pow_checked(&Int::from(exp), 1 << 20)?;
        Ok(Rat::from_int(p))
    } else {
        let p = Int::from(2).pow_checked(&Int::from(-exp), 1 << 20)?;
        Rat::new(Int::one(), p)
    }
}

#[test]
fn f16_and_bf16_from_rat_round_once_not_via_f64() -> Result<(), NumError> {
    // `1 + 2^-11 + 2^-60`: via f64 drops `2^-60`, leaving a tie -> `0x3C00`;
    // true single rounding rounds up to `0x3C01`.
    let r16 = Rat::one().add(&pow2_rat(-11)?).add(&pow2_rat(-60)?);
    assert_eq!(CanonF16::from_rat(&r16), CanonF16::from_bits(0x3C01));

    // `1 + 2^-8 + 2^-60`: single rounding to bf16 rounds up to `0x3F81`.
    let rbf = Rat::one().add(&pow2_rat(-8)?).add(&pow2_rat(-60)?);
    assert_eq!(CanonBf16::from_rat(&rbf), CanonBf16::from_bits(0x3F81));
    assert_eq!(CanonF16::from_rat(&Rat::zero()), CanonF16::from_bits(0));
    assert_eq!(CanonBf16::from_rat(&Rat::zero()), CanonBf16::from_bits(0));
    Ok(())
}

#[test]
fn f16_bf16_exhaustive_roundtrip_and_midpoints() -> Result<(), NumError> {
    let eps = pow2_rat(-2000)?;
    for bits in 0u16..=u16::MAX {
        let x16 = CanonF16::from_bits(bits);
        if x16.to_f32().is_finite() {
            let r = Rat::from_f32(x16.to_f32())?;
            let want = if bits == 0x8000 { 0x0000 } else { bits };
            assert_eq!(CanonF16::from_rat(&r).to_bits(), want);
        }
        let xbf = CanonBf16::from_bits(bits);
        if xbf.to_f32().is_finite() {
            let r = Rat::from_f32(xbf.to_f32())?;
            let want = if bits == 0x8000 { 0x0000 } else { bits };
            assert_eq!(CanonBf16::from_rat(&r).to_bits(), want);
        }
    }
    // Check adjacent positive finite f16 midpoints & perturbed midpoints
    // (strided across the full exponent/subnormal range).
    let half = Rat::new(Int::one(), Int::from(2))?;
    for a_bits in (0u16..0x7BFF).step_by(31) {
        let b_bits = a_bits + 1;
        let ra = Rat::from_f32(CanonF16::from_bits(a_bits).to_f32())?;
        let rb = Rat::from_f32(CanonF16::from_bits(b_bits).to_f32())?;
        let mid = ra.add(&rb).mul(&half);
        let tie_want = if (a_bits & 1) == 0 { a_bits } else { b_bits };
        assert_eq!(CanonF16::from_rat(&mid).to_bits(), tie_want);
        assert_eq!(CanonF16::from_rat(&mid.add(&eps)).to_bits(), b_bits);
        assert_eq!(CanonF16::from_rat(&mid.sub(&eps)).to_bits(), a_bits);
    }
    Ok(())
}

#[test]
fn to_f64_and_f32_rne_ties_overflow_and_subnormals() -> Result<(), NumError> {
    let p53 = pow2_rat(53)?;
    assert_eq!(p53.add(&Rat::one()).to_f64_rne(), (1u64 << 53) as f64);
    assert_eq!(
        p53.add(&Rat::one()).add(&pow2_rat(-100)?).to_f64_rne(),
        ((1u64 << 53) + 2) as f64
    );
    let half_ovf = pow2_rat(1024)?.sub(&pow2_rat(970)?);
    assert_eq!(half_ovf.to_f64_rne(), f64::INFINITY);
    assert_eq!(half_ovf.neg().to_f64_rne(), f64::NEG_INFINITY);
    assert_eq!(half_ovf.sub(&Rat::one()).to_f64_rne(), f64::MAX);
    assert_eq!(pow2_rat(2000)?.to_f64_rne(), f64::INFINITY);
    assert_eq!(pow2_rat(-2000)?.to_f64_rne(), 0.0);
    assert_eq!(pow2_rat(-1075)?.to_f64_rne(), 0.0);
    assert_eq!(
        pow2_rat(-1075)?
            .add(&pow2_rat(-2000)?)
            .to_f64_rne()
            .to_bits(),
        1u64
    );
    assert_eq!(Rat::zero().to_f64_rne(), 0.0);
    assert_eq!(Rat::zero().to_f32_rne(), 0.0);
    assert_eq!(
        pow2_rat(24)?.add(&Rat::one()).to_f32_rne(),
        (1u32 << 24) as f32
    );
    assert_eq!(
        pow2_rat(24)?
            .add(&Rat::one())
            .add(&pow2_rat(-100)?)
            .to_f32_rne(),
        ((1u32 << 24) + 2) as f32
    );
    // Exercise the 1-step `prod > n` quotient correction path for >63-bit denominators.
    let p64 = Int::pow2(64);
    let d_big = Int::pow2(62).mul(&p64).add(&p64.sub(&Int::one()));
    let n_big = d_big.mul(&Int::from((1u64 << 52) + 3)).sub(&Int::from(2));
    assert_eq!(
        Rat::new(n_big, d_big)?.to_f64_rne(),
        ((1u64 << 52) + 3) as f64
    );
    Ok(())
}
