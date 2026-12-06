//! Integration and adversarial tests for the tiny-TCB symbolic Taylor
//! roundoff and fixed-point quantization verifier (`zed-verify::fptaylor`,
//! `R6-03/fptaylor-bounds`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_num::{Int, Rat};
use zed_verify::{
    CertError, ErrorBudget, FPTAYLOR_CERT_HASH_TAG, FixedFormat, FpFormat, FpNode, FpOp,
    FpTaylorCert, FpTaylorDag, FpTaylorError, Grade, IntContainer, KIND_FPTAYLOR_CERT, RatInterval,
    certify_fptaylor, dag_digest, decode_fptaylor_cert, encode_fptaylor_cert, fixed_container_bits,
    fixed_range, fptaylor_cert_digest, rat_inv_pow2, rat_pow2, required_int_bits,
    synthesize_fixed_plan, verify_fixed_dag, verify_fptaylor_cert, verify_fptaylor_dag,
};

type TestRes = Result<(), Box<dyn Error>>;

fn rat(num: i64, den: i64) -> Result<Rat, Box<dyn Error>> {
    Ok(Rat::new(Int::from(num), Int::from(den))?)
}

fn iv(lo_n: i64, lo_d: i64, hi_n: i64, hi_d: i64) -> Result<RatInterval, Box<dyn Error>> {
    let lo = rat(lo_n, lo_d)?;
    let hi = rat(hi_n, hi_d)?;
    RatInterval::new(lo, hi).ok_or_else(|| "invalid test interval".into())
}

fn inp(dag: &mut FpTaylorDag, index: u32, domain: RatInterval, fmt: FpFormat) -> u32 {
    dag.push(FpNode::new(FpOp::Input { index, domain }, fmt))
}

fn cnst(dag: &mut FpTaylorDag, r: Rat, fmt: FpFormat) -> u32 {
    dag.push(FpNode::new(FpOp::Const(r), fmt))
}

fn push(dag: &mut FpTaylorDag, op: FpOp, fmt: FpFormat) -> u32 {
    dag.push(FpNode::new(op, fmt))
}

fn check_one(dag: &FpTaylorDag) -> Result<zed_verify::FpTaylorReport, FpTaylorError> {
    verify_fptaylor_dag(dag, &ErrorBudget::Abs(Rat::one()))
}

/// Classic Horner polynomial `p(x) = ((x + 1/2) * x - 1/3) * x + 1`.
fn build_horner_dag(fmt: FpFormat, domain: RatInterval) -> Result<FpTaylorDag, Box<dyn Error>> {
    let mut dag = FpTaylorDag::new();
    let x = dag.push(FpNode::new(FpOp::Input { index: 0, domain }, fmt));
    let c0 = dag.push(FpNode::new(FpOp::Const(rat(1, 2)?), fmt));
    let c1 = dag.push(FpNode::new(FpOp::Const(rat(1, 3)?), fmt));
    let c2 = dag.push(FpNode::new(FpOp::Const(Rat::one()), fmt));
    let s1 = dag.push(FpNode::new(FpOp::Add(x, c0), fmt));
    let m1 = dag.push(FpNode::new(FpOp::Mul(s1, x), fmt));
    let s2 = dag.push(FpNode::new(FpOp::Sub(m1, c1), fmt));
    let m2 = dag.push(FpNode::new(FpOp::Mul(s2, x), fmt));
    let _out = dag.push(FpNode::new(FpOp::Add(m2, c2), fmt));
    Ok(dag)
}

/// Quadratic discriminant `b*b - 4*a*c`.
fn build_discriminant_dag(fmt: FpFormat) -> Result<FpTaylorDag, Box<dyn Error>> {
    let mut dag = FpTaylorDag::new();
    let a = inp(&mut dag, 0, iv(1, 1, 2, 1)?, fmt);
    let b = inp(&mut dag, 1, iv(5, 1, 6, 1)?, fmt);
    let c = inp(&mut dag, 2, iv(1, 2, 1, 1)?, fmt);
    let four = dag.push(FpNode::new(FpOp::Const(rat(4, 1)?), fmt));
    let b2 = dag.push(FpNode::new(FpOp::Mul(b, b), fmt));
    let fa = dag.push(FpNode::new(FpOp::Mul(four, a), fmt));
    let fac = dag.push(FpNode::new(FpOp::Mul(fa, c), fmt));
    let _out = dag.push(FpNode::new(FpOp::Sub(b2, fac), fmt));
    Ok(dag)
}

#[test]
fn formats_unit_roundoffs_and_interval_primitives() -> TestRes {
    assert_eq!(FpFormat::Exact.unit_roundoff_neg_exp2(), None);
    assert_eq!(FpFormat::Exact.abs_error_neg_exp2(), None);
    assert_eq!(FpFormat::Exact.unit_roundoff(), Rat::zero());
    assert_eq!(FpFormat::Exact.abs_floor(), Rat::zero());
    assert_eq!(FpFormat::F16.unit_roundoff(), rat_inv_pow2(11));
    assert_eq!(FpFormat::F16.abs_floor(), rat_inv_pow2(25));
    assert_eq!(FpFormat::Bf16.unit_roundoff(), rat_inv_pow2(8));
    assert_eq!(FpFormat::Bf16.abs_floor(), rat_inv_pow2(134));
    assert_eq!(FpFormat::F32.unit_roundoff(), rat_inv_pow2(24));
    assert_eq!(FpFormat::F32.abs_floor(), rat_inv_pow2(150));
    assert_eq!(FpFormat::F64.unit_roundoff(), rat_inv_pow2(53));
    assert_eq!(FpFormat::F64.abs_floor(), rat_inv_pow2(1075));

    let q115 = FixedFormat::signed(1, 15);
    let u88 = FixedFormat::unsigned(8, 8);
    assert!(q115.is_valid());
    assert!(u88.is_valid());
    assert_eq!(q115.total_bits(), 16);
    assert!(!FixedFormat::signed(0, 8).is_valid());
    assert!(!FixedFormat::unsigned(0, 0).is_valid());
    assert!(!FixedFormat::signed(100, 40).is_valid());
    assert_eq!(FpFormat::Fixed(q115).unit_roundoff(), Rat::zero());
    assert_eq!(FpFormat::Fixed(q115).abs_floor(), rat_inv_pow2(16));

    assert_eq!(fixed_container_bits(q115), Some(IntContainer::I16));
    assert_eq!(
        fixed_container_bits(FixedFormat::signed(9, 23)),
        Some(IntContainer::I32)
    );
    assert_eq!(
        fixed_container_bits(FixedFormat::signed(16, 32)),
        Some(IntContainer::I64)
    );
    assert_eq!(
        fixed_container_bits(FixedFormat::signed(32, 64)),
        Some(IntContainer::I128)
    );
    assert_eq!(fixed_container_bits(FixedFormat::signed(0, 16)), None);
    assert_eq!(
        [
            IntContainer::I16.bits(),
            IntContainer::I32.bits(),
            IntContainer::I64.bits(),
            IntContainer::I128.bits()
        ],
        [16, 32, 64, 128]
    );

    // Interval methods: invalid range, abs cases, min_abs cases, midpoint, trig wide, sqrt(0).
    assert!(RatInterval::new(Rat::one(), Rat::zero()).is_none());
    assert!(RatInterval::from_i64_range(2, 1).is_none());
    let neg_iv = iv(-3, 1, -1, 1)?;
    assert_eq!(neg_iv.min_abs(), Rat::one());
    assert_eq!(neg_iv.abs(), iv(1, 1, 3, 1)?);
    let cross_iv = iv(-2, 1, 3, 1)?;
    assert!(cross_iv.contains_zero());
    assert_eq!(cross_iv.min_abs(), Rat::zero());
    assert_eq!(cross_iv.abs(), iv(0, 1, 3, 1)?);
    let pos_iv = iv(1, 1, 4, 1)?;
    assert_eq!(pos_iv.abs(), pos_iv);
    assert_eq!(pos_iv.min_abs(), Rat::one());
    assert_eq!(pos_iv.midpoint(), rat(5, 2)?);
    assert_eq!(pos_iv.max_abs(), rat(4, 1)?);
    assert_eq!(pos_iv.sub(&neg_iv), iv(2, 1, 7, 1)?);
    assert_eq!(
        pos_iv.fma(&iv(2, 1, 2, 1)?, &RatInterval::from_i64(1)),
        iv(3, 1, 9, 1)?
    );
    assert_eq!(pos_iv.div(&iv(2, 1, 4, 1)?, 0)?, iv(1, 4, 2, 1)?);
    assert!(pos_iv.div(&cross_iv, 0).is_err());
    assert_eq!(pos_iv.inflate(&Rat::one()), iv(0, 1, 5, 1)?);

    let zero_sqrt = RatInterval::from_i64(0).sqrt(0)?;
    assert_eq!(zero_sqrt, RatInterval::from_i64(0));
    let sq4 = RatInterval::from_i64(4).sqrt(0)?;
    assert!(sq4.lo <= rat(2, 1)? && sq4.hi >= rat(2, 1)?);

    // Wide trig falls back cleanly to [-1, 1].
    let wide = iv(-10, 1, 10, 1)?;
    assert_eq!(wide.sin(), iv(-1, 1, 1, 1)?);
    assert_eq!(wide.cos(), iv(-1, 1, 1, 1)?);

    // Large negative and large positive rational outward dyadic tightening.
    let huge = Rat::new(Int::pow2(240).add(&Int::one()), Int::from(3))?;
    let huge_iv = RatInterval::point(huge.clone());
    let doubled = huge_iv.add(&huge_iv);
    assert!(doubled.lo <= huge.add(&huge) && doubled.hi >= huge.add(&huge));
    let tiny_w = Rat::new(Int::pow2(170).add(&Int::one()), Int::pow2(2400))?;
    let tiny_iv = RatInterval::point(tiny_w.neg()).add(&RatInterval::point(tiny_w.neg()));
    assert!(tiny_iv.lo <= tiny_w.neg().add(&tiny_w.neg()));
    let tiny_pos = RatInterval::point(tiny_w.clone()).add(&RatInterval::point(tiny_w.clone()));
    assert!(tiny_pos.lo >= Rat::zero() && tiny_pos.hi >= tiny_w.add(&tiny_w));
    // Transition-band soundness: negative wide rational in (-2^-200, -2^-256) must round outward!
    let band_r = Rat::new(Int::pow2(70).add(&Int::one()), Int::pow2(280))?.neg();
    let band_iv = RatInterval::point(band_r.clone()).add(&RatInterval::point(band_r.clone()));
    let band_exact = band_r.add(&band_r);
    assert!(band_iv.lo <= band_exact && band_iv.hi >= band_exact);
    // Dyadic deep-underflow & huge-exponent outward enclosure round-trips through verify_fptaylor_dag.
    let mut extreme = FpTaylorDag::new();
    let h_big = extreme.push(FpNode::new(FpOp::Const(rat_pow2(2200)), FpFormat::Exact));
    let h_tiny = extreme.push(FpNode::new(FpOp::Const(tiny_w.neg()), FpFormat::Exact));
    let h_mul = extreme.push(FpNode::new(FpOp::Mul(h_tiny, h_tiny), FpFormat::Exact));
    let h_band = extreme.push(FpNode::new(
        FpOp::Const(Rat::new(Int::pow2(30).add(&Int::one()), Int::pow2(2060))?.neg()),
        FpFormat::Exact,
    ));
    let _h_sum = extreme.push(FpNode::new(FpOp::Add(h_mul, h_band), FpFormat::Exact));
    let ex_rep = verify_fptaylor_dag(&extreme, &ErrorBudget::Abs(Rat::one()))?;
    assert!(ex_rep.value_interval.lo <= ex_rep.value_interval.hi);
    let mut big_d = FpTaylorDag::new();
    big_d.push(FpNode::new(FpOp::Const(rat_pow2(2200)), FpFormat::Exact));
    let big_rep = verify_fptaylor_dag(&big_d, &ErrorBudget::Abs(Rat::one()))?;
    assert!(
        big_rep.value_interval.lo <= rat_pow2(2200) && big_rep.value_interval.hi >= rat_pow2(2200)
    );
    let _ = h_big;
    // Clamp trig bounds below -1 and above +1, plus dynamic sqrt of 2^-200 (> 0), log(1), log(1.8), exp(-10).
    assert!(iv(1, 2, 2, 1)?.sin().hi == Rat::one());
    assert!(iv(-2, 1, -1, 2)?.sin().lo == rat(-1, 1)?);
    assert_eq!(
        RatInterval::point(rat_inv_pow2(200)).sqrt(0)?.lo,
        rat_inv_pow2(100)
    );
    assert!(RatInterval::from_i64(1).log(0)?.contains_zero());
    assert!(iv(9, 5, 19, 10)?.log(0)?.lo.is_positive());
    assert!(iv(-20, 1, -10, 1)?.exp(0)?.lo >= Rat::zero());
    assert_eq!(rat_pow2(3), rat(8, 1)?);
    Ok(())
}

#[test]
fn horner_discriminant_doppler_and_fma_vs_mul_add() -> TestRes {
    // 1. Horner polynomial in f64 and f32 with Both(abs, rel) budget.
    let horner_f64 = build_horner_dag(FpFormat::F64, iv(-1, 2, 1, 2)?)?;
    let rep64 = verify_fptaylor_dag(
        &horner_f64,
        &ErrorBudget::Both {
            abs: rat(1, 1_000_000_000_000)?,
            rel: rat(1, 1_000_000_000_000)?,
        },
    )?;
    assert!(rep64.first_order_error.is_positive());
    assert!(rep64.remainder_error.is_positive());
    assert!(rep64.total_abs_error >= rep64.first_order_error.add(&rep64.remainder_error));
    assert!(rep64.total_rel_error.is_some());

    let horner_f32 = build_horner_dag(FpFormat::F32, iv(-1, 2, 1, 2)?)?;
    let rep32 = verify_fptaylor_dag(&horner_f32, &ErrorBudget::Abs(rat(1, 100_000)?))?;
    assert!(rep32.total_abs_error > rep64.total_abs_error);

    // 2. Quadratic discriminant b*b - 4*a*c.
    let disc = build_discriminant_dag(FpFormat::F64)?;
    let disc_rep = verify_fptaylor_dag(&disc, &ErrorBudget::Rel(rat(1, 1_000_000_000_000)?))?;
    assert!(disc_rep.value_interval.lo >= rat(17, 1)?);
    assert!(disc_rep.value_interval.hi <= rat(34, 1)?);

    // 3. FMA proves strictly smaller error bound than separate Mul + Add.
    let (mut dag_sep, mut dag_fma, u12) = (FpTaylorDag::new(), FpTaylorDag::new(), iv(1, 1, 2, 1)?);
    let (x0, y0, z0) = (
        inp(&mut dag_sep, 0, u12.clone(), FpFormat::F32),
        inp(&mut dag_sep, 1, u12.clone(), FpFormat::F32),
        inp(&mut dag_sep, 2, u12.clone(), FpFormat::F32),
    );
    let prod = push(&mut dag_sep, FpOp::Mul(x0, y0), FpFormat::F32);
    push(&mut dag_sep, FpOp::Add(prod, z0), FpFormat::F32);
    let rep_sep = verify_fptaylor_dag(&dag_sep, &ErrorBudget::Abs(rat(1, 1_000)?))?;
    let (x1, y1, z1) = (
        inp(&mut dag_fma, 0, u12.clone(), FpFormat::F32),
        inp(&mut dag_fma, 1, u12.clone(), FpFormat::F32),
        inp(&mut dag_fma, 2, u12, FpFormat::F32),
    );
    push(&mut dag_fma, FpOp::Fma(x1, y1, z1), FpFormat::F32);
    let rep_fma = verify_fptaylor_dag(&dag_fma, &ErrorBudget::Abs(rat(1, 1_000)?))?;
    assert!(rep_fma.total_abs_error < rep_sep.total_abs_error);

    // 4. Doppler + elementary compound expression.
    let (mut elem, f64f) = (FpTaylorDag::default(), FpFormat::F64);
    let (v, t, s, n) = (
        inp(&mut elem, 0, iv(1, 1, 2, 1)?, f64f),
        inp(&mut elem, 1, iv(3, 1, 4, 1)?, f64f),
        inp(&mut elem, 2, iv(1, 4, 1, 2)?, f64f),
        inp(&mut elem, 3, iv(-1, 2, 1, 2)?, f64f),
    );
    let neg_v = push(&mut elem, FpOp::Neg(v), f64f);
    let abs_n = push(&mut elem, FpOp::Abs(n), f64f);
    let div_vt = push(&mut elem, FpOp::Div(neg_v, t), f64f);
    let ex = elem.push(
        FpNode::new(FpOp::Exp(s), f64f)
            .with_extra_rel(rat_inv_pow2(50))
            .with_extra_abs(rat_inv_pow2(60)),
    );
    let (sq, lg, sn, cs) = (
        push(&mut elem, FpOp::Sqrt(ex), f64f),
        push(&mut elem, FpOp::Log(t), f64f),
        push(&mut elem, FpOp::Sin(s), f64f),
        push(&mut elem, FpOp::Cos(s), f64f),
    );
    let p1 = push(&mut elem, FpOp::Add(div_vt, sq), f64f);
    let p2 = push(&mut elem, FpOp::Add(p1, lg), f64f);
    let p3 = push(&mut elem, FpOp::Add(p2, sn), f64f);
    let p4 = push(&mut elem, FpOp::Add(p3, cs), f64f);
    push(&mut elem, FpOp::Add(p4, abs_n), f64f);
    assert!(
        verify_fptaylor_dag(&elem, &ErrorBudget::Abs(rat(1, 1_000_000)?))?
            .total_abs_error
            .is_positive()
    );
    let elem_cert = certify_fptaylor(&elem, ErrorBudget::Abs(rat(1, 1_000_000)?))?;
    assert_eq!(verify_fptaylor_cert(&elem, &elem_cert), Ok(Grade::Proved));
    let fma_rt = decode_fptaylor_cert(&encode_fptaylor_cert(&certify_fptaylor(
        &dag_fma,
        ErrorBudget::Rel(rat(1, 1_000)?),
    )?))?;
    assert_eq!(verify_fptaylor_cert(&dag_fma, &fma_rt), Ok(Grade::Proved));

    // 5. Log reduction across both < 3/4 and > 3/2, plus negative-input Abs branch.
    let mut misc = FpTaylorDag::new();
    let (small, big, neg_only, pos_only) = (
        inp(&mut misc, 0, iv(1, 16, 1, 8)?, f64f),
        inp(&mut misc, 1, iv(8, 1, 16, 1)?, f64f),
        inp(&mut misc, 2, iv(-3, 1, -2, 1)?, f64f),
        inp(&mut misc, 3, iv(2, 1, 3, 1)?, f64f),
    );
    let (l1, l2, a1, a2, e_big) = (
        push(&mut misc, FpOp::Log(small), f64f),
        push(&mut misc, FpOp::Log(big), f64f),
        push(&mut misc, FpOp::Abs(neg_only), f64f),
        push(&mut misc, FpOp::Abs(pos_only), f64f),
        push(&mut misc, FpOp::Exp(pos_only), f64f),
    );
    let s1 = push(&mut misc, FpOp::Add(l1, l2), f64f);
    let s2 = push(&mut misc, FpOp::Add(a1, a2), f64f);
    let s3 = push(&mut misc, FpOp::Add(s1, s2), f64f);
    push(&mut misc, FpOp::Add(s3, e_big), f64f);
    let _rep_misc = verify_fptaylor_dag(&misc, &ErrorBudget::Abs(rat(1, 1_000_000)?))?;
    Ok(())
}

#[test]
fn refusals_singularities_subnormal_and_witnesses() -> TestRes {
    // Empty DAG.
    let empty = FpTaylorDag::new();
    assert_eq!(
        verify_fptaylor_dag(&empty, &ErrorBudget::Abs(Rat::one())),
        Err(FpTaylorError::EmptyDag)
    );

    // Non-positive budgets & out-of-order operands & invalid intervals/extra errors.
    let mut trivial = FpTaylorDag::new();
    cnst(&mut trivial, Rat::one(), FpFormat::F64);
    for b in [
        ErrorBudget::Abs(Rat::zero()),
        ErrorBudget::Rel(rat(-1, 10)?),
        ErrorBudget::Both {
            abs: Rat::zero(),
            rel: Rat::one(),
        },
    ] {
        assert!(matches!(
            verify_fptaylor_dag(&trivial, &b),
            Err(FpTaylorError::InvalidParameter { .. })
        ));
    }
    for bad_node in [
        FpOp::Neg(1),
        FpOp::Add(5, 0),
        FpOp::Fma(5, 0, 0),
        FpOp::Fma(0, 5, 0),
    ] {
        let mut d = FpTaylorDag::new();
        cnst(&mut d, Rat::one(), FpFormat::F64);
        push(&mut d, bad_node, FpFormat::F64);
        assert!(matches!(
            check_one(&d),
            Err(FpTaylorError::InvalidOperand { .. })
        ));
    }
    let mut bad_iv = FpTaylorDag::new();
    inp(
        &mut bad_iv,
        0,
        RatInterval {
            lo: Rat::one(),
            hi: Rat::zero(),
        },
        FpFormat::F64,
    );
    assert!(matches!(
        check_one(&bad_iv),
        Err(FpTaylorError::InvalidParameter { .. })
    ));
    let mut bad_er = FpTaylorDag::new();
    bad_er.push(FpNode::new(FpOp::Const(Rat::one()), FpFormat::F64).with_extra_rel(rat(-1, 2)?));
    assert!(matches!(
        check_one(&bad_er),
        Err(FpTaylorError::InvalidParameter { .. })
    ));
    let mut bad_ea = FpTaylorDag::new();
    bad_ea.push(FpNode::new(FpOp::Const(Rat::one()), FpFormat::F64).with_extra_abs(rat(-1, 2)?));
    assert!(matches!(
        check_one(&bad_ea),
        Err(FpTaylorError::InvalidParameter { .. })
    ));

    // Division by zero, perturbed sqrt, negative sqrt, non-positive/perturbed log, exp overflow.
    let mut div0 = FpTaylorDag::new();
    let n0 = cnst(&mut div0, Rat::one(), FpFormat::F32);
    let d0 = inp(&mut div0, 0, iv(-1, 1, 1, 1)?, FpFormat::F32);
    push(&mut div0, FpOp::Div(n0, d0), FpFormat::F32);
    assert!(matches!(
        check_one(&div0),
        Err(FpTaylorError::DivisionByZero { node: 2, .. })
    ));

    let mut sqrt_pert = FpTaylorDag::new();
    let sx = inp(&mut sqrt_pert, 0, iv(1, 1_000_000, 1, 100)?, FpFormat::Bf16);
    let sc = cnst(&mut sqrt_pert, Rat::zero(), FpFormat::Bf16);
    let ssum = sqrt_pert
        .push(FpNode::new(FpOp::Add(sx, sc), FpFormat::Bf16).with_extra_abs(rat(1, 1_000)?));
    push(&mut sqrt_pert, FpOp::Sqrt(ssum), FpFormat::Bf16);
    assert!(matches!(
        check_one(&sqrt_pert),
        Err(FpTaylorError::DerivativeSingularity { op: "sqrt", .. })
    ));

    let mut bad_sqrt = FpTaylorDag::new();
    let x = inp(&mut bad_sqrt, 0, iv(-1, 1, 1, 1)?, FpFormat::F64);
    push(&mut bad_sqrt, FpOp::Sqrt(x), FpFormat::F64);
    assert!(matches!(
        check_one(&bad_sqrt),
        Err(FpTaylorError::DomainViolation { op: "sqrt", .. })
    ));

    let mut bad_log = FpTaylorDag::new();
    let lx = inp(&mut bad_log, 0, iv(0, 1, 2, 1)?, FpFormat::F64);
    push(&mut bad_log, FpOp::Log(lx), FpFormat::F64);
    assert!(matches!(
        check_one(&bad_log),
        Err(FpTaylorError::DomainViolation { op: "log", .. })
    ));

    let mut pert_log = FpTaylorDag::new();
    let plx = inp(&mut pert_log, 0, iv(1, 10_000, 1, 100)?, FpFormat::Bf16);
    let plc = cnst(&mut pert_log, Rat::zero(), FpFormat::Bf16);
    let pls = pert_log
        .push(FpNode::new(FpOp::Add(plx, plc), FpFormat::Bf16).with_extra_abs(rat(1, 1_000)?));
    push(&mut pert_log, FpOp::Log(pls), FpFormat::Bf16);
    assert!(matches!(
        check_one(&pert_log),
        Err(FpTaylorError::DomainViolation { op: "log", .. })
    ));

    let mut bad_exp = FpTaylorDag::new();
    let ex = inp(&mut bad_exp, 0, iv(0, 1, 500, 1)?, FpFormat::F64);
    push(&mut bad_exp, FpOp::Exp(ex), FpFormat::F64);
    assert!(matches!(
        check_one(&bad_exp),
        Err(FpTaylorError::DomainViolation { op: "exp", .. })
    ));

    let mut zero_out = FpTaylorDag::new();
    let zx = inp(&mut zero_out, 0, iv(-1, 1, 1, 1)?, FpFormat::F32);
    let zy = cnst(&mut zero_out, Rat::zero(), FpFormat::F32);
    push(&mut zero_out, FpOp::Add(zx, zy), FpFormat::F32);
    assert!(matches!(
        verify_fptaylor_dag(&zero_out, &ErrorBudget::Rel(rat(1, 10)?)),
        Err(FpTaylorError::DerivativeSingularity { op: "relErr", .. })
    ));

    let horner_f16 = build_horner_dag(FpFormat::F16, iv(-1, 2, 1, 2)?)?;
    for b in [
        ErrorBudget::Abs(rat_inv_pow2(30)),
        ErrorBudget::Rel(rat_inv_pow2(30)),
    ] {
        assert!(
            matches!(verify_fptaylor_dag(&horner_f16, &b), Err(FpTaylorError::BudgetExceeded { ref witness, .. }) if witness.inputs.len() == 1)
        );
    }

    let mut sub_dag = FpTaylorDag::new();
    let tiny = iv(0, 1, 1, 1_000_000)?;
    let sa = inp(&mut sub_dag, 0, tiny.clone(), FpFormat::F16);
    let sb = inp(&mut sub_dag, 1, tiny, FpFormat::F16);
    push(&mut sub_dag, FpOp::Mul(sa, sb), FpFormat::F16);
    assert!(
        verify_fptaylor_dag(&sub_dag, &ErrorBudget::Abs(rat(1, 1_000)?))?.first_order_error
            >= rat_inv_pow2(25)
    );

    let mut pdiv = FpTaylorDag::new();
    let dn = cnst(&mut pdiv, Rat::one(), FpFormat::Bf16);
    let dx = inp(&mut pdiv, 0, iv(1, 10_000, 1, 100)?, FpFormat::Bf16);
    let dz = cnst(&mut pdiv, Rat::zero(), FpFormat::Bf16);
    let ds = pdiv.push(FpNode::new(FpOp::Add(dx, dz), FpFormat::Bf16).with_extra_abs(rat(1, 100)?));
    push(&mut pdiv, FpOp::Div(dn, ds), FpFormat::Bf16);
    assert!(matches!(
        check_one(&pdiv),
        Err(FpTaylorError::DivisionByZero { .. })
    ));

    let mut pexp = FpTaylorDag::new();
    let ex0 = inp(&mut pexp, 0, iv(199, 1, 200, 1)?, FpFormat::F16);
    let ez = cnst(&mut pexp, Rat::zero(), FpFormat::F16);
    let es = pexp.push(FpNode::new(FpOp::Add(ex0, ez), FpFormat::F16).with_extra_abs(rat(5, 1)?));
    push(&mut pexp, FpOp::Exp(es), FpFormat::F16);
    assert!(matches!(
        check_one(&pexp),
        Err(FpTaylorError::DomainViolation { op: "exp", .. })
    ));

    let mut dup_in = FpTaylorDag::new();
    let i1 = inp(&mut dup_in, 0, iv(1, 1, 2, 1)?, FpFormat::F16);
    let i2 = inp(&mut dup_in, 0, iv(1, 1, 2, 1)?, FpFormat::F16);
    push(&mut dup_in, FpOp::Add(i1, i2), FpFormat::F16);
    for b in [
        ErrorBudget::Both {
            abs: rat_inv_pow2(40),
            rel: Rat::one(),
        },
        ErrorBudget::Both {
            abs: Rat::one(),
            rel: rat_inv_pow2(40),
        },
    ] {
        assert!(matches!(
            verify_fptaylor_dag(&dup_in, &b),
            Err(FpTaylorError::BudgetExceeded { .. })
        ));
    }
    Ok(())
}

#[test]
fn fixed_point_verification_widening_overflow_and_auto_synthesis() -> TestRes {
    assert_eq!(fixed_range(FixedFormat::signed(0, 8)), None);
    let r_q115 = fixed_range(FixedFormat::signed(1, 15)).ok_or("missing q1.15 range")?;
    assert_eq!(r_q115.lo, rat(-1, 1)?);
    assert_eq!(r_q115.hi, Rat::one().sub(&rat_inv_pow2(15)));
    let r_u88 = fixed_range(FixedFormat::unsigned(8, 8)).ok_or("missing u8.8 range")?;
    assert_eq!(r_u88.lo, Rat::zero());
    assert_eq!(r_u88.hi, rat(256, 1)?.sub(&rat_inv_pow2(8)));

    assert_eq!(required_int_bits(&iv(-1, 1, 0, 1)?, 8, false), None);
    assert_eq!(required_int_bits(&iv(0, 1, 7, 1)?, 8, false), Some(3));
    assert_eq!(required_int_bits(&iv(-4, 1, 3, 1)?, 8, true), Some(3));

    // Simple affine + mul DAG: `a * x + b` with x in [-0.5, 0.5], a = 0.5, b = 0.25.
    let mut dag = FpTaylorDag::new();
    let x = inp(&mut dag, 0, iv(-1, 2, 1, 2)?, FpFormat::F32);
    let a = dag.push(FpNode::new(FpOp::Const(rat(1, 2)?), FpFormat::F32));
    let b = dag.push(FpNode::new(FpOp::Const(rat(1, 4)?), FpFormat::F32));
    let p = dag.push(FpNode::new(FpOp::Mul(a, x), FpFormat::F32));
    dag.push(FpNode::new(FpOp::Add(p, b), FpFormat::F32));

    let vrep = verify_fixed_dag(&dag, FixedFormat::signed(2, 14), &rat(1, 1_000)?)?;
    assert_eq!(vrep.format, FixedFormat::signed(2, 14));
    assert!(vrep.total_error <= rat(1, 1_000)?);
    let prod_fmt = vrep.node_specs[p as usize]
        .widened_product_fmt
        .ok_or("expected widened product")?;
    assert_eq!(prod_fmt.frac_bits, 28);
    assert!(vrep.accumulator_container >= IntContainer::I32);

    assert!(matches!(
        verify_fixed_dag(&dag, FixedFormat::signed(0, 16), &rat(1, 100)?),
        Err(FpTaylorError::InvalidParameter { .. })
    ));
    assert!(matches!(
        verify_fixed_dag(&dag, FixedFormat::signed(2, 14), &Rat::zero()),
        Err(FpTaylorError::InvalidParameter { .. })
    ));

    let mut big_dag = FpTaylorDag::new();
    let bx = inp(&mut big_dag, 0, iv(2, 1, 5, 1)?, FpFormat::F32);
    let bc = big_dag.push(FpNode::new(FpOp::Const(rat(2, 1)?), FpFormat::F32));
    big_dag.push(FpNode::new(FpOp::Mul(bx, bc), FpFormat::F32));
    assert!(matches!(
        verify_fixed_dag(&big_dag, FixedFormat::signed(4, 12), &rat(1, 100)?),
        Err(FpTaylorError::FixedOverflow { node: 2, required_int_bits: 5, declared_int_bits: 4, ref witness, .. }) if !witness.inputs.is_empty()
    ));
    assert!(matches!(
        verify_fixed_dag(&dag, FixedFormat::signed(4, 4), &rat(1, 1_000_000)?),
        Err(FpTaylorError::BudgetExceeded { .. })
    ));

    let plan = synthesize_fixed_plan(&dag, &rat(1, 10_000)?, true)?;
    assert_eq!(plan.value_container, IntContainer::I16);
    assert!(plan.proved_error <= rat(1, 10_000)?);
    let fixed_dag = FpTaylorDag {
        nodes: dag
            .nodes
            .iter()
            .map(|n| FpNode::new(n.op.clone(), FpFormat::Fixed(plan.format)))
            .collect(),
    };
    assert_eq!(
        verify_fptaylor_cert(&fixed_dag, &plan.cert),
        Ok(Grade::Proved)
    );

    let mut pos_dag = FpTaylorDag::new();
    let px = inp(&mut pos_dag, 0, iv(1, 2, 3, 2)?, FpFormat::F32);
    let pc = pos_dag.push(FpNode::new(FpOp::Const(rat(1, 2)?), FpFormat::F32));
    pos_dag.push(FpNode::new(FpOp::Add(px, pc), FpFormat::F32));
    assert!(
        !synthesize_fixed_plan(&pos_dag, &rat(1, 1_000)?, false)?
            .format
            .signed
    );

    assert!(matches!(
        synthesize_fixed_plan(&dag, &Rat::zero(), true),
        Err(FpTaylorError::InvalidParameter { .. })
    ));
    assert!(matches!(
        synthesize_fixed_plan(&dag, &rat_inv_pow2(90), true),
        Err(FpTaylorError::FixedSynthesisFailed { .. })
    ));
    assert_eq!(required_int_bits(&iv(1, 1, 2, 1)?, 128, true), None);
    assert_eq!(
        verify_fixed_dag(&dag, FixedFormat::signed(16, 16), &rat(1, 1_000)?)?.accumulator_container,
        IntContainer::I64
    );
    assert_eq!(
        verify_fixed_dag(&dag, FixedFormat::signed(16, 33), &rat(1, 1_000)?)?.accumulator_container,
        IntContainer::I128
    );
    let mut huge_dag = FpTaylorDag::new();
    let hx = inp(
        &mut huge_dag,
        0,
        RatInterval::point(rat_pow2(125)),
        FpFormat::F64,
    );
    huge_dag.push(FpNode::new(FpOp::Add(hx, hx), FpFormat::F64));
    assert!(matches!(
        synthesize_fixed_plan(&huge_dag, &Rat::one(), true),
        Err(FpTaylorError::FixedSynthesisFailed { .. })
    ));
    Ok(())
}

#[test]
fn iterative_25000_deep_chain_verifies_without_stack_overflow() -> TestRes {
    let mut dag = FpTaylorDag::new();
    let mut cur = inp(&mut dag, 0, iv(1, 2, 1, 1)?, FpFormat::F64);
    let c = dag.push(FpNode::new(FpOp::Const(rat(1, 1_000_000)?), FpFormat::F64));
    for _ in 0..25_000 {
        cur = dag.push(FpNode::new(FpOp::Add(cur, c), FpFormat::F64));
    }
    let _ = cur;
    let rep = verify_fptaylor_dag(&dag, &ErrorBudget::Abs(rat(1, 1_000_000)?))?;
    assert_eq!(rep.node_count, 25_002);
    assert!(rep.total_abs_error.is_positive());
    Ok(())
}

#[test]
fn canonical_cert_codec_and_12_plus_tamper_mutations_fail_closed() -> TestRes {
    let dag = build_horner_dag(FpFormat::F64, iv(1, 2, 3, 2)?)?;
    let budget = ErrorBudget::Both {
        abs: rat(1, 1_000_000_000)?,
        rel: rat(1, 1_000_000_000)?,
    };
    let cert = certify_fptaylor(&dag, budget)?;
    assert_eq!(verify_fptaylor_cert(&dag, &cert), Ok(Grade::Proved));
    assert_eq!(KIND_FPTAYLOR_CERT, 9);
    assert_eq!(FPTAYLOR_CERT_HASH_TAG, "zed.verify.fptaylor.cert.v1");

    // Canonical binary encode/decode round-trip + deterministic digest.
    let bytes = encode_fptaylor_cert(&cert);
    let decoded = decode_fptaylor_cert(&bytes)?;
    assert_eq!(decoded, cert);
    assert_eq!(fptaylor_cert_digest(&decoded), fptaylor_cert_digest(&cert));
    assert_eq!(dag_digest(&dag), cert.dag_digest);

    // Also cover codec round-trip for Fixed, F16, Bf16, F32, Exact, Abs, Rel, None rel_error.
    for (fmt, dom) in [
        (FpFormat::Exact, iv(-1, 4, 1, 4)?),
        (FpFormat::F16, iv(-1, 4, 1, 4)?),
        (FpFormat::Bf16, iv(-1, 4, 1, 4)?),
        (FpFormat::F32, iv(-1, 4, 1, 4)?),
        (
            FpFormat::Fixed(FixedFormat::signed(4, 12)),
            iv(-1, 4, 1, 4)?,
        ),
        (
            FpFormat::Fixed(FixedFormat::unsigned(4, 12)),
            iv(1, 4, 3, 4)?,
        ),
    ] {
        let mut d = FpTaylorDag::new();
        let x = inp(&mut d, 0, dom, fmt);
        let y = d.push(FpNode::new(FpOp::Const(Rat::zero()), fmt));
        d.push(FpNode::new(FpOp::Add(x, y), fmt));
        let c = certify_fptaylor(&d, ErrorBudget::Abs(Rat::one()))?;
        let rt = decode_fptaylor_cert(&encode_fptaylor_cert(&c))?;
        assert_eq!(rt, c);
        assert_eq!(verify_fptaylor_cert(&d, &rt), Ok(Grade::Proved));
    }

    // Codec negative controls: bad magic, wrong version, wrong kind, truncated, trailing bytes, bad tags.
    let mut bad_magic = bytes.clone();
    bad_magic[0] ^= 0xff;
    assert_eq!(decode_fptaylor_cert(&bad_magic), Err(CertError::BadMagic));
    let mut bad_ver = bytes.clone();
    bad_ver[8] ^= 0xff;
    assert!(matches!(
        decode_fptaylor_cert(&bad_ver),
        Err(CertError::UnsupportedVersion { .. })
    ));
    let mut bad_kind = bytes.clone();
    bad_kind[10] = 7;
    assert_eq!(
        decode_fptaylor_cert(&bad_kind),
        Err(CertError::WrongKind {
            expected: KIND_FPTAYLOR_CERT,
            found: 7
        })
    );
    for cut in 0..bytes.len() {
        assert!(decode_fptaylor_cert(&bytes[..cut]).is_err());
    }
    let mut trailing = bytes.clone();
    trailing.push(0x42);
    assert!(matches!(
        decode_fptaylor_cert(&trailing),
        Err(CertError::TrailingBytes { .. })
    ));
    let mut sm = FpTaylorDag::new();
    cnst(
        &mut sm,
        Rat::one(),
        FpFormat::Fixed(FixedFormat::signed(4, 12)),
    );
    let sm_bytes = encode_fptaylor_cert(&certify_fptaylor(&sm, ErrorBudget::Abs(Rat::one()))?);
    for (idx, val) in [(44, 9), (47, 2), (48, 9)] {
        let mut b = sm_bytes.clone();
        b[idx] = val;
        assert!(
            matches!(decode_fptaylor_cert(&b), Err(CertError::InvalidTag { tag, .. }) if tag == val)
        );
    }
    for idx in [45usize, 46] {
        let mut b = sm_bytes.clone();
        b.splice(idx..=idx, [0xf0, 0xa2, 0x04]);
        assert!(matches!(
            decode_fptaylor_cert(&b),
            Err(CertError::VarintOutOfRange { .. })
        ));
    }
    let mut z0 = FpTaylorDag::new();
    cnst(&mut z0, Rat::zero(), FpFormat::Exact);
    let z0_bytes = encode_fptaylor_cert(&certify_fptaylor(&z0, ErrorBudget::Abs(Rat::one()))?);
    let mut bad_otag = z0_bytes.clone();
    let last_i = bad_otag.len() - 1;
    bad_otag[last_i] = 2;
    assert!(matches!(
        decode_fptaylor_cert(&bad_otag),
        Err(CertError::InvalidTag { tag: 2, .. })
    ));
    for edits in [vec![(48, 0)], vec![(47, 2), (49, 2)]] {
        let mut b = z0_bytes.clone();
        for (i, v) in edits {
            b[i] = v;
        }
        assert!(matches!(
            decode_fptaylor_cert(&b),
            Err(CertError::NonCanonicalInt { .. })
        ));
    }

    // >= 12 adversarial tamper mutations on `FpTaylorCert`: ZERO false accepts!
    let tiny = rat_inv_pow2(200);
    let mut wide_m = cert.clone();
    wide_m.input_domains[0].1 = iv(0, 1, 2, 1)?;
    assert!(verify_fptaylor_cert(&dag, &wide_m).is_err());
    let mutators: [fn(&mut FpTaylorCert, &Rat); 13] = [
        |c, _| c.dag_digest = dag_digest(&FpTaylorDag::new()),
        |c, _| c.output_format = FpFormat::F32,
        |c, t| c.budget = ErrorBudget::Abs(t.clone()),
        |c, t| c.budget = ErrorBudget::Rel(t.clone()),
        |c, _| c.value_interval.lo = c.value_interval.lo.add(&Rat::one()),
        |c, _| c.value_interval.hi = c.value_interval.hi.sub(&Rat::one()),
        |c, t| c.first_order_error = t.clone(),
        |c, _| c.remainder_error = Rat::zero(),
        |c, _| c.total_abs_error = c.first_order_error.clone(),
        |c, t| c.total_rel_error = Some(t.clone()),
        |c, _| c.total_rel_error = None,
        |c, _| c.total_abs_error = Rat::one(),
        |c, _| c.total_rel_error = Some(Rat::one()),
    ];
    for f in mutators {
        let mut mutated = cert.clone();
        f(&mut mutated, &tiny);
        assert!(verify_fptaylor_cert(&dag, &mutated).is_err());
    }
    let mut z_dag = FpTaylorDag::new();
    let zx = inp(&mut z_dag, 0, iv(-1, 1, 1, 1)?, FpFormat::F64);
    let zy = z_dag.push(FpNode::new(FpOp::Const(Rat::zero()), FpFormat::F64));
    z_dag.push(FpNode::new(FpOp::Add(zx, zy), FpFormat::F64));
    let mut z_cert = certify_fptaylor(&z_dag, ErrorBudget::Abs(Rat::one()))?;
    z_cert.total_rel_error = Some(rat(1, 10)?);
    assert!(verify_fptaylor_cert(&z_dag, &z_cert).is_err());
    let mut a_cert = certify_fptaylor(&z_dag, ErrorBudget::Abs(rat(1, 10)?))?;
    a_cert.total_abs_error = Rat::one();
    assert!(verify_fptaylor_cert(&z_dag, &a_cert).is_err());
    let mut r_cert = certify_fptaylor(&dag, ErrorBudget::Rel(rat(1, 1_000_000)?))?;
    r_cert.total_rel_error = None;
    assert!(verify_fptaylor_cert(&dag, &r_cert).is_err());
    Ok(())
}

#[test]
fn round2_soundness_regressions_defects_1_to_3() -> TestRes {
    // Defect 1a: normal small f64 sqrt(x + 0.0) on [2^-96, 2^-95] and [2^-1000, 2^-999]
    // MUST yield strictly positive lower bound, first-order error, and R2 remainder.
    for exp in [96u16, 1000u16] {
        let mut d = FpTaylorDag::new();
        let dom = RatInterval::new(rat_inv_pow2(exp), rat_inv_pow2(exp - 1))
            .ok_or("bad small sqrt domain")?;
        let x = inp(&mut d, 0, dom, FpFormat::F64);
        let z = d.push(FpNode::new(FpOp::Const(Rat::zero()), FpFormat::F64));
        let s = d.push(FpNode::new(FpOp::Add(x, z), FpFormat::F64));
        d.push(FpNode::new(FpOp::Sqrt(s), FpFormat::F64));
        let rep = verify_fptaylor_dag(&d, &ErrorBudget::Abs(Rat::one()))?;
        assert!(rep.value_interval.lo.is_positive(), "exp={exp} sq_lo > 0");
        assert!(rep.first_order_error.is_positive(), "exp={exp} e1 > 0");
        assert!(rep.remainder_error.is_positive(), "exp={exp} r2 > 0");
    }
    // Defect 1b: out-of-range sqrt(2^-2060), 17-step squaring 2^(2^17), huge input 2^20000,
    // perturbed-overflow on Div/Sqrt/Exp, negative divisor, deep underflow 2^-10000 & 2^-20000.
    assert!(matches!(
        RatInterval::point(rat_inv_pow2(2060)).sqrt(0),
        Err(FpTaylorError::DomainViolation { op: "sqrt", .. })
    ));
    let assert_ov = |d: &FpTaylorDag| {
        assert!(matches!(
            check_one(d),
            Err(FpTaylorError::DomainViolation { op: "overflow", .. })
        ));
    };
    let mut sq17 = FpTaylorDag::new();
    let mut cur = cnst(&mut sq17, rat(2, 1)?, FpFormat::F64);
    for _ in 0..17 {
        cur = push(&mut sq17, FpOp::Mul(cur, cur), FpFormat::F64);
    }
    assert_ov(&sq17);
    let mut huge_in = FpTaylorDag::new();
    cnst(&mut huge_in, rat_pow2(20_000), FpFormat::Exact);
    assert_ov(&huge_in);
    for (mk_op, fmt) in [
        (FpOp::Div(2, 3), FpFormat::Exact),
        (FpOp::Mul(2, 3), FpFormat::F64),
    ] {
        let mut pov = FpTaylorDag::new();
        let (big, pad) = (
            cnst(&mut pov, rat_pow2(16_383), FpFormat::Exact),
            cnst(&mut pov, rat_pow2(16_380), FpFormat::Exact),
        );
        cnst(&mut pov, Rat::one(), FpFormat::Exact);
        pov.push(
            FpNode::new(FpOp::Add(big, pad), FpFormat::Exact).with_extra_abs(rat_pow2(16_383)),
        );
        push(&mut pov, mk_op, fmt);
        assert_ov(&pov);
    }
    let mut pov_exp = FpTaylorDag::new();
    let (e_in, e_z) = (
        cnst(&mut pov_exp, rat(100, 1)?, FpFormat::Exact),
        cnst(&mut pov_exp, Rat::zero(), FpFormat::Exact),
    );
    let e_s = pov_exp.push(
        FpNode::new(FpOp::Add(e_in, e_z), FpFormat::Exact)
            .with_extra_abs(rat_pow2(16_384).sub(&rat_pow2(16_331))),
    );
    push(&mut pov_exp, FpOp::Exp(e_s), FpFormat::Exact);
    assert_ov(&pov_exp);
    let (mut uf, e) = (FpTaylorDag::new(), FpFormat::Exact);
    let tp = cnst(&mut uf, rat_inv_pow2(10_000), e);
    let tn = cnst(&mut uf, rat_inv_pow2(10_000).neg(), e);
    let t20 = cnst(&mut uf, rat_inv_pow2(20_000), e);
    let t20n = cnst(&mut uf, rat_inv_pow2(20_000).neg(), e);
    let n2 = cnst(&mut uf, rat(-2, 1)?, e);
    let up = push(&mut uf, FpOp::Mul(tp, tp), e);
    let un = push(&mut uf, FpOp::Mul(tp, tn), e);
    let dv = push(&mut uf, FpOp::Div(t20, n2), e);
    let t3k = cnst(&mut uf, rat_inv_pow2(3_000), e);
    let s1 = push(&mut uf, FpOp::Add(up, un), e);
    let s2 = push(&mut uf, FpOp::Add(s1, t20n), e);
    let s3 = push(&mut uf, FpOp::Add(s2, dv), e);
    push(&mut uf, FpOp::Add(s3, t3k), e);
    let uf_rep = check_one(&uf)?;
    assert!(uf_rep.value_interval.lo <= Rat::zero() && uf_rep.value_interval.hi >= Rat::zero());
    let mut t3_dag = FpTaylorDag::new();
    cnst(&mut t3_dag, rat_inv_pow2(3_000), e);
    assert_eq!(check_one(&t3_dag)?.value_interval.lo, Rat::zero());

    // Defect 2: log(2^±300) ≈ ±207.944 (NOT ±238!), log(2^20000) fails closed, sin/cos(2^80) -> [-1, 1].
    let lpos = RatInterval::point(rat_pow2(300)).log(0)?;
    assert!(lpos.lo >= rat(207, 1)? && lpos.hi <= rat(209, 1)?);
    let lneg = RatInterval::point(rat_inv_pow2(300)).log(0)?;
    assert!(lneg.lo >= rat(-209, 1)? && lneg.hi <= rat(-207, 1)?);
    assert!(matches!(
        RatInterval::point(rat_pow2(20_000)).log(0),
        Err(FpTaylorError::DomainViolation { op: "log", .. })
    ));
    let big_arg = RatInterval::point(rat_pow2(80));
    assert_eq!(
        (big_arg.sin(), big_arg.cos()),
        (iv(-1, 1, 1, 1)?, iv(-1, 1, 1, 1)?)
    );

    // Defect 3: Fixed(34, 48) widened product >128 -> FixedOverflow; invalid Fixed(0, 60000) rejected on API & wire;
    // verify_fptaylor_dag enforces FixedFormat range; non-exact Const(1/3, 1/10) charged; exact Const(1/2, 2^-1074) = 0.
    let mut wide_mul = FpTaylorDag::new();
    let wm_x = inp(
        &mut wide_mul,
        0,
        iv(1_000_000_000, 1, 2_000_000_000, 1)?,
        FpFormat::F64,
    );
    let wm_y = inp(&mut wide_mul, 1, iv(1, 1, 2, 1)?, FpFormat::F64);
    push(&mut wide_mul, FpOp::Mul(wm_x, wm_y), FpFormat::F64);
    assert!(matches!(
        verify_fixed_dag(&wide_mul, FixedFormat::signed(34, 48), &Rat::one()),
        Err(FpTaylorError::FixedOverflow { .. })
    ));
    let mut bad_fdag = FpTaylorDag::new();
    cnst(
        &mut bad_fdag,
        Rat::zero(),
        FpFormat::Fixed(FixedFormat::signed(0, 60_000)),
    );
    assert!(matches!(
        verify_fptaylor_dag(&bad_fdag, &ErrorBudget::Abs(Rat::one())),
        Err(FpTaylorError::InvalidParameter { .. })
    ));
    let mut ok_f = FpTaylorDag::new();
    cnst(
        &mut ok_f,
        Rat::one(),
        FpFormat::Fixed(FixedFormat::signed(4, 12)),
    );
    let mut bad_wire =
        encode_fptaylor_cert(&certify_fptaylor(&ok_f, ErrorBudget::Abs(Rat::one()))?);
    bad_wire[45] = 0;
    assert!(matches!(
        decode_fptaylor_cert(&bad_wire),
        Err(CertError::VarintOutOfRange { .. })
    ));
    let mut ov_f = FpTaylorDag::new();
    cnst(
        &mut ov_f,
        rat(1000, 1)?,
        FpFormat::Fixed(FixedFormat::signed(1, 15)),
    );
    assert!(matches!(
        verify_fptaylor_dag(&ov_f, &ErrorBudget::Abs(Rat::one())),
        Err(FpTaylorError::FixedOverflow { .. })
    ));
    let mut c_fix = FpTaylorDag::new();
    cnst(
        &mut c_fix,
        rat(1, 3)?,
        FpFormat::Fixed(FixedFormat::signed(4, 4)),
    );
    assert!(
        verify_fptaylor_dag(&c_fix, &ErrorBudget::Abs(Rat::one()))?.total_abs_error
            >= rat_inv_pow2(5)
    );
    assert!(verify_fptaylor_dag(&c_fix, &ErrorBudget::Abs(rat(1, 1_000_000)?)).is_err());
    let mut c_f32 = FpTaylorDag::new();
    cnst(&mut c_f32, rat(1, 10)?, FpFormat::F32);
    assert!(verify_fptaylor_dag(&c_f32, &ErrorBudget::Abs(rat(1, 1_000_000_000)?)).is_err());
    let mut c_exact = FpTaylorDag::new();
    cnst(&mut c_exact, rat(1, 2)?, FpFormat::F32);
    assert_eq!(
        verify_fptaylor_dag(&c_exact, &ErrorBudget::Abs(rat_inv_pow2(50)))?.total_abs_error,
        Rat::zero()
    );
    let mut c_sub = FpTaylorDag::new();
    cnst(&mut c_sub, rat_inv_pow2(1074), FpFormat::F64);
    assert_eq!(
        verify_fptaylor_dag(&c_sub, &ErrorBudget::Abs(rat_inv_pow2(2000)))?.total_abs_error,
        Rat::zero()
    );
    Ok(())
}
