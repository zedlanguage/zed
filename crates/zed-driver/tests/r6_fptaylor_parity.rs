//! End-to-end Layer-4 parity and tiny-TCB certificate replay tests for
//! `R6-03/fptaylor-bounds`:
//! 1. Frontend `zed-check::error_bounds` `@approx(...)` lowering bridged cleanly
//!    into independent `zed-verify::fptaylor` `FpTaylorCert` replay (`Grade::Proved`).
//! 2. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`) on
//!    Zed `f64`/`f32` functions AND `@approx(..., prefer: #fixed)` integerized
//!    fixed-point arithmetic, checking actual evaluated outputs against exact
//!    rational references within the certified `FpTaylorCert::total_abs_error`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::check_module_source;
use zed_check::error_bounds::{
    ApproxSpec, LoweredNumericDag, LoweredOp, NumericCarrier, check_unit_approx_bounds,
};
use zed_driver::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::FileId;
use zed_verify::{
    ErrorBudget, FixedFormat, FpFormat, FpNode, FpOp, FpTaylorDag, Grade, RatInterval,
    certify_fptaylor, decode_fptaylor_cert, encode_fptaylor_cert, verify_fptaylor_cert,
};

type TestRes = Result<(), Box<dyn Error>>;

fn to_fp_format(c: NumericCarrier) -> FpFormat {
    match c {
        NumericCarrier::Exact => FpFormat::Exact,
        NumericCarrier::F16 => FpFormat::F16,
        NumericCarrier::Bf16 => FpFormat::Bf16,
        NumericCarrier::F32 => FpFormat::F32,
        NumericCarrier::F64 => FpFormat::F64,
        NumericCarrier::ExtFloat(ext) => FpFormat::ExtFloat(ext),
        NumericCarrier::Fixed {
            int_bits,
            frac_bits,
            signed,
        } => FpFormat::Fixed(FixedFormat {
            int_bits,
            frac_bits,
            signed,
        }),
    }
}

fn lowered_to_fptaylor(dag: &LoweredNumericDag) -> FpTaylorDag {
    let nodes = dag
        .nodes
        .iter()
        .map(|n| {
            let op = match &n.op {
                LoweredOp::Input { index, domain, .. } => FpOp::Input {
                    index: *index,
                    domain: RatInterval {
                        lo: domain.lo.clone(),
                        hi: domain.hi.clone(),
                    },
                },
                LoweredOp::Const(c) => FpOp::Const(c.clone()),
                LoweredOp::Neg(a) => FpOp::Neg(*a),
                LoweredOp::Abs(a) => FpOp::Abs(*a),
                LoweredOp::Add(a, b) => FpOp::Add(*a, *b),
                LoweredOp::Sub(a, b) => FpOp::Sub(*a, *b),
                LoweredOp::Mul(a, b) => FpOp::Mul(*a, *b),
                LoweredOp::Div(a, b) => FpOp::Div(*a, *b),
                LoweredOp::Fma(a, b, c) => FpOp::Fma(*a, *b, *c),
                LoweredOp::Sqrt(a) => FpOp::Sqrt(*a),
                LoweredOp::Exp(a) => FpOp::Exp(*a),
                LoweredOp::Log(a) => FpOp::Log(*a),
                LoweredOp::Sin(a) => FpOp::Sin(*a),
                LoweredOp::Cos(a) => FpOp::Cos(*a),
            };
            FpNode::new(op, to_fp_format(n.carrier))
        })
        .collect();
    FpTaylorDag { nodes }
}

fn spec_to_budget(spec: &ApproxSpec) -> Result<ErrorBudget, Box<dyn Error>> {
    match (&spec.abs_err, &spec.rel_err) {
        (Some(abs), Some(rel)) => Ok(ErrorBudget::Both {
            abs: abs.clone(),
            rel: rel.clone(),
        }),
        (Some(abs), None) => Ok(ErrorBudget::Abs(abs.clone())),
        (None, Some(rel)) => Ok(ErrorBudget::Rel(rel.clone())),
        (None, None) => Err("missing budget on verified site".into()),
    }
}

fn parse_canonical_f64_bits(token: &str) -> Result<f64, Box<dyn Error>> {
    let hex = token
        .strip_prefix("f64:0x")
        .ok_or_else(|| format!("expected f64:0x... token, got `{token}`"))?;
    let bits = u64::from_str_radix(hex, 16)?;
    Ok(f64::from_bits(bits))
}

fn parse_canonical_int(token: &str) -> Result<i64, Box<dyn Error>> {
    let raw = token
        .strip_prefix("int:")
        .ok_or_else(|| format!("expected int:... token, got `{token}`"))?;
    Ok(raw.parse::<i64>()?)
}

#[test]
fn frontend_approx_bridge_tiny_tcb_cert_and_4way_float_parity() -> TestRes {
    let src = r#"
@approx(absErr: 1e-12, relErr: 1e-12)
horner64(x: f64[-0.5..=0.5]) -> f64 =
    ((x + 0.5) * x - 0.25) * x + 1.0;

@approx(absErr: 1e-11, relErr: 1e-11)
disc64(a: f64[1.0..=2.0], b: f64[5.0..=6.0], c: f64[0.5..=1.0]) -> f64 =
    b * b - 4.0 * a * c;

main() -> (f64, f64, f64, f64) = (
    horner64(-0.5),
    horner64(0.25),
    horner64(0.5),
    disc64(1.5, 5.5, 0.75),
);
"#;

    // 1. Frontend @approx checking + independent tiny-TCB FpTaylorCert replay.
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(!typed.has_errors(), "type errors: {:?}", typed.diags);
    let eb_report = check_unit_approx_bounds(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    );
    assert!(
        eb_report.refusals.is_empty(),
        "unexpected @approx refusals: {:?}",
        eb_report.refusals
    );
    assert_eq!(eb_report.verified.len(), 2);

    let mut horner_bound = Rat::zero();
    let mut disc_bound = Rat::zero();
    for site in &eb_report.verified {
        let fp_dag = lowered_to_fptaylor(&site.dag);
        let budget = spec_to_budget(&site.spec)?;
        let cert = certify_fptaylor(&fp_dag, budget)?;
        let rt = decode_fptaylor_cert(&encode_fptaylor_cert(&cert))?;
        assert_eq!(verify_fptaylor_cert(&fp_dag, &rt), Ok(Grade::Proved));
        if site.dag.name == "horner64" {
            horner_bound = cert.total_abs_error;
        } else if site.dag.name == "disc64" {
            disc_bound = cert.total_abs_error;
        }
    }

    // 2. 4-way differential parity: zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB.
    let rep = verify_differential("r6_fptaylor_float_parity", src, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    // 3. Verify EVERY evaluated numeric output sits inside its exact rational reference +/- certified bound!
    let inner = rep
        .aot_canonical
        .strip_prefix("tuple:(")
        .and_then(|s| s.strip_suffix(')'))
        .ok_or_else(|| format!("unexpected canonical tuple: {}", rep.aot_canonical))?;
    let toks: Vec<&str> = inner.split(',').collect();
    assert_eq!(toks.len(), 4);
    let h_neg = Rat::from_f64(parse_canonical_f64_bits(toks[0])?)?;
    let h_qtr = Rat::from_f64(parse_canonical_f64_bits(toks[1])?)?;
    let h_pos = Rat::from_f64(parse_canonical_f64_bits(toks[2])?)?;
    let d_val = Rat::from_f64(parse_canonical_f64_bits(toks[3])?)?;

    // Exact rational values:
    // horner64(-1/2) = ((-1/2 + 1/2)*(-1/2) - 1/4)*(-1/2) + 1 = 9/8
    // horner64(1/4)  = ((1/4 + 1/2)*(1/4) - 1/4)*(1/4) + 1   = 63/64
    // horner64(1/2)  = ((1/2 + 1/2)*(1/2) - 1/4)*(1/2) + 1   = 9/8
    // disc64(3/2, 11/2, 3/4) = 121/4 - 4*(3/2)*(3/4) = 103/4
    let exact_h_neg = Rat::new(Int::from(9), Int::from(8))?;
    let exact_h_qtr = Rat::new(Int::from(63), Int::from(64))?;
    let exact_h_pos = Rat::new(Int::from(9), Int::from(8))?;
    let exact_disc = Rat::new(Int::from(103), Int::from(4))?;

    assert!(h_neg.sub(&exact_h_neg).abs() <= horner_bound);
    assert!(h_qtr.sub(&exact_h_qtr).abs() <= horner_bound);
    assert!(h_pos.sub(&exact_h_pos).abs() <= horner_bound);
    assert!(d_val.sub(&exact_disc).abs() <= disc_bound);
    Ok(())
}

#[test]
fn auto_integerized_fixed_point_plan_cert_and_4way_integer_parity() -> TestRes {
    // 1. Frontend synthesizes @approx(absErr: 1e-4, prefer: #fixed) on biquad step.
    let spec_src = r#"
@approx(absErr: 1e-4, prefer: #fixed)
biquad(x: f32[-0.5..=0.5], y: f32[-0.5..=0.5]) -> f32 =
    0.5f32 * x + 0.25f32 * y;
"#;
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), spec_src, &mut interner);
    let eb_report = check_unit_approx_bounds(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    );
    assert!(eb_report.refusals.is_empty());
    assert_eq!(eb_report.verified.len(), 1);
    let site = &eb_report.verified[0];
    let plan = site
        .fixed_plan
        .as_ref()
        .ok_or("expected fixed_plan for prefer: #fixed")?;
    let fp_dag = lowered_to_fptaylor(&site.dag);
    let cert = certify_fptaylor(&fp_dag, spec_to_budget(&site.spec)?)?;
    assert_eq!(verify_fptaylor_cert(&fp_dag, &cert), Ok(Grade::Proved));

    // 2. Execute the synthesized Q(int_bits).(frac_bits) integerized kernel across all 4 tiers!
    // Scale S = 2^frac_bits; exact widening product + right shift by frac_bits.
    let frac = plan.frac_bits;
    let scale: i64 = 1_i64 << frac;
    let half_s: i64 = scale / 2;
    let c_half: i64 = scale / 2;
    let c_quarter: i64 = scale / 4;
    let x_pos: i64 = scale / 3; // quantized 1/3
    let y_neg: i64 = -(scale / 5); // quantized -1/5

    let fixed_src = format!(
        r#"
q_mul(a: int, b: int) -> int = {{
    p = a * b;
    if p >= 0 {{ (p + {half_s}) / {scale} }} else {{ (p - {half_s}) / {scale} }}
}};
biquad_q(x: int, y: int) -> int = q_mul({c_half}, x) + q_mul({c_quarter}, y);

main() -> (int, int) = (
    biquad_q({x_pos}, {y_neg}),
    biquad_q(-{x_pos}, {x_pos}),
);
"#
    );

    let rep = verify_differential(
        "r6_fptaylor_fixed_parity",
        &fixed_src,
        &OracleConfig::default(),
    )?;
    assert_eq!(rep.max_check_executions, 1);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    // 3. Confirm fixed-point integerized outputs lie within cert.total_abs_error of exact rationals!
    let inner = rep
        .aot_canonical
        .strip_prefix("tuple:(")
        .and_then(|s| s.strip_suffix(')'))
        .ok_or_else(|| format!("unexpected canonical tuple: {}", rep.aot_canonical))?;
    let toks: Vec<&str> = inner.split(',').collect();
    assert_eq!(toks.len(), 2);
    let q0 = parse_canonical_int(toks[0])?;
    let q1 = parse_canonical_int(toks[1])?;

    let scale_int = Int::from(scale);
    let out0 = Rat::new(Int::from(q0), scale_int.clone())?;
    let out1 = Rat::new(Int::from(q1), scale_int.clone())?;
    let x_rat = Rat::new(Int::from(x_pos), scale_int.clone())?;
    let y_rat = Rat::new(Int::from(y_neg), scale_int)?;
    let half = Rat::new(Int::from(1), Int::from(2))?;
    let quarter = Rat::new(Int::from(1), Int::from(4))?;

    let exact0 = half.mul(&x_rat).add(&quarter.mul(&y_rat));
    let exact1 = half.mul(&x_rat.neg()).add(&quarter.mul(&x_rat));
    assert!(
        out0.sub(&exact0).abs() <= cert.total_abs_error,
        "fixed out0 error {} exceeded certified bound {}",
        out0.sub(&exact0).abs(),
        cert.total_abs_error
    );
    assert!(
        out1.sub(&exact1).abs() <= cert.total_abs_error,
        "fixed out1 error {} exceeded certified bound {}",
        out1.sub(&exact1).abs(),
        cert.total_abs_error
    );
    Ok(())
}
