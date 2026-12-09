#![forbid(unsafe_code)]
//! Non-vacuous `#1077` regression tests for `PB21 / P0-3`:
//! FPTaylor verifier must reject floating-point overflow to `±∞` across all
//! IEEE-754 / bfloat16 formats (`F16`, `Bf16`, `F32`, `F64`) while still
//! certifying finite controls at `Grade::Proved`.

use std::error::Error;

use zed_num::{Int, Rat};
use zed_verify::{
    ErrorBudget, FpFormat, FpNode, FpOp, FpTaylorDag, FpTaylorError, RatInterval, rat_inv_pow2,
    rat_pow2, verify_fptaylor_dag,
};

type TestRes = Result<(), Box<dyn Error>>;

fn iv_int(lo: i64, hi: i64) -> Result<RatInterval, Box<dyn Error>> {
    RatInterval::new(Rat::from_int(Int::from(lo)), Rat::from_int(Int::from(hi)))
        .ok_or_else(|| "invalid int interval".into())
}

fn iv_pow2(lo_exp: u16, hi_exp: u16) -> Result<RatInterval, Box<dyn Error>> {
    RatInterval::new(rat_pow2(lo_exp), rat_pow2(hi_exp))
        .ok_or_else(|| "invalid pow2 interval".into())
}

#[test]
fn fptaylor_rejects_float_overflow_for_f32_f16_bf16_and_f64() -> TestRes {
    let budget = ErrorBudget::Rel(rat_inv_pow2(4));

    // 1. F32: Exp([88, 100]) overflows F32 max (~3.4e38).
    let mut d_f32 = FpTaylorDag::new();
    let x32 = d_f32.push(FpNode::new(
        FpOp::Input {
            index: 0,
            domain: iv_int(88, 100)?,
        },
        FpFormat::F32,
    ));
    let _ = d_f32.push(FpNode::new(FpOp::Exp(x32), FpFormat::F32));
    assert!(matches!(
        verify_fptaylor_dag(&d_f32, &ErrorBudget::Rel(rat_inv_pow2(20))),
        Err(FpTaylorError::DomainViolation {
            op: "float_overflow",
            node: 1,
            ..
        })
    ));

    // 2. F16: Mul([256, 512], [256, 512]) reaches 262144 > 65504.
    let mut d_f16 = FpTaylorDag::new();
    let x16 = d_f16.push(FpNode::new(
        FpOp::Input {
            index: 0,
            domain: iv_int(256, 512)?,
        },
        FpFormat::F16,
    ));
    let _ = d_f16.push(FpNode::new(FpOp::Mul(x16, x16), FpFormat::F16));
    assert!(matches!(
        verify_fptaylor_dag(&d_f16, &budget),
        Err(FpTaylorError::DomainViolation {
            op: "float_overflow",
            node: 1,
            ..
        })
    ));

    // 3. Bf16: Mul([2^65, 2^66], [2^65, 2^66]) reaches 2^132 > Bf16 max (~3.39e38).
    let mut d_bf16 = FpTaylorDag::new();
    let xbf = d_bf16.push(FpNode::new(
        FpOp::Input {
            index: 0,
            domain: iv_pow2(65, 66)?,
        },
        FpFormat::Bf16,
    ));
    let _ = d_bf16.push(FpNode::new(FpOp::Mul(xbf, xbf), FpFormat::Bf16));
    assert!(matches!(
        verify_fptaylor_dag(&d_bf16, &budget),
        Err(FpTaylorError::DomainViolation {
            op: "float_overflow",
            node: 1,
            ..
        })
    ));

    // 4. F64: Mul([2^512, 2^513], [2^512, 2^513]) reaches 2^1026 > F64 max (~1.8e308).
    let mut d_f64 = FpTaylorDag::new();
    let x64 = d_f64.push(FpNode::new(
        FpOp::Input {
            index: 0,
            domain: iv_pow2(512, 513)?,
        },
        FpFormat::F64,
    ));
    let _ = d_f64.push(FpNode::new(FpOp::Mul(x64, x64), FpFormat::F64));
    assert!(matches!(
        verify_fptaylor_dag(&d_f64, &budget),
        Err(FpTaylorError::DomainViolation {
            op: "float_overflow",
            node: 1,
            ..
        })
    ));
    Ok(())
}

#[test]
fn fptaylor_accepts_finite_float_controls_across_all_formats() -> TestRes {
    let mut ok_f32 = FpTaylorDag::new();
    let ox32 = ok_f32.push(FpNode::new(
        FpOp::Input {
            index: 0,
            domain: iv_int(0, 1)?,
        },
        FpFormat::F32,
    ));
    let _ = ok_f32.push(FpNode::new(FpOp::Exp(ox32), FpFormat::F32));
    assert_eq!(
        verify_fptaylor_dag(&ok_f32, &ErrorBudget::Abs(Rat::one()))?.node_count,
        2
    );

    for fmt in [FpFormat::F16, FpFormat::Bf16, FpFormat::F64] {
        let mut d_ok = FpTaylorDag::new();
        let x = d_ok.push(FpNode::new(
            FpOp::Input {
                index: 0,
                domain: iv_int(1, 2)?,
            },
            fmt,
        ));
        let _ = d_ok.push(FpNode::new(FpOp::Mul(x, x), fmt));
        assert_eq!(
            verify_fptaylor_dag(&d_ok, &ErrorBudget::Abs(Rat::one()))?.node_count,
            2
        );
    }
    Ok(())
}

#[test]
fn fptaylor_fma_fixed_accumulator_tracks_wide_addend_and_overflow_fails_closed() -> TestRes {
    use zed_verify::fptaylor::{FixedFormat, verify_fixed_dag};

    let mut dag = FpTaylorDag::new();
    let a = dag.push(FpNode::new(
        FpOp::Input {
            index: 0,
            domain: iv_int(0, 1)?,
        },
        FpFormat::Exact,
    ));
    let b = dag.push(FpNode::new(
        FpOp::Input {
            index: 1,
            domain: iv_int(0, 1)?,
        },
        FpFormat::Exact,
    ));
    let c = dag.push(FpNode::new(
        FpOp::Input {
            index: 2,
            domain: iv_int(-1000, 1000)?,
        },
        FpFormat::Exact,
    ));
    let _ = dag.push(FpNode::new(FpOp::Fma(a, b, c), FpFormat::Exact));
    let fmt = FixedFormat {
        int_bits: 12,
        frac_bits: 8,
        signed: true,
    };
    let rep = verify_fixed_dag(&dag, fmt, &Rat::one())?;
    let fma_spec = &rep.node_specs[3];
    let prod = fma_spec
        .widened_product_fmt
        .ok_or("expected widened FMA format")?;
    assert!(
        prod.int_bits >= rep.node_specs[2].required_int_bits,
        "FMA accumulator int_bits {} must cover addend int_bits {}",
        prod.int_bits,
        rep.node_specs[2].required_int_bits
    );

    // Float overflow exceeding Dyadic::MAX_SAFE_EXP must report `overflow`, not `[0, 0]`.
    let mut ov = FpTaylorDag::new();
    let x = ov.push(FpNode::new(
        FpOp::Input {
            index: 0,
            domain: iv_pow2(16_383, 16_383)?,
        },
        FpFormat::F64,
    ));
    let _ = ov.push(FpNode::new(FpOp::Add(x, x), FpFormat::F64));
    assert!(matches!(
        verify_fptaylor_dag(&ov, &ErrorBudget::Abs(Rat::one())),
        Err(FpTaylorError::DomainViolation { op: "overflow", .. })
    ));
    Ok(())
}
