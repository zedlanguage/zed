//! Exhaustive branch and AST-form coverage suite for `zed-check::inexact`
//! and `zed-check::quant` (`R6-01b/inexact-lat`, `R6-01b/fixed-quant`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::inexact::{
    ApproxBounds, E_PRECISION_LEAK, OriginArena, PrecisionLevel, PrecisionOriginKind,
    analyze_unit_precision, analyze_unit_precision_with_dead, diag_precision_leak,
    is_exact_pow2_rat, is_pow2_scale_proved_exact, is_rat_cast_proved_exact, is_sterbenz_exact,
};
use zed_check::quant::{
    E_FIXED_OVERFLOW, E_QUANT_INVALID_SPEC, E_QUANT_STOCHASTIC_SEED_REQUIRED, E_QUANT_STORAGE_ONLY,
    FixedExpr, check_fixed_overflow, check_unit_fixed_quant, check_unit_fixed_quant_with_dead,
    derive_required_int_bits, float_domain_to_fixed_bounds,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_domains::{FloatInterval16, FloatIntervalBf16};
use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_num::{CanonBf16, CanonF16, Int, Rat};
use zed_span::{FileId, Span};
use zed_syntax::ast::{Expr, ExprId};
use zed_types::quant::FixedSpec;
use zed_types::{FloatDomain, FloatKind};

type TestRes = Result<(), Box<dyn Error>>;

fn rat(n: i64, d: i64) -> Result<Rat, Box<dyn Error>> {
    Ok(Rat::new(Int::from(n), Int::from(d))?)
}

fn check_src(
    src: &str,
) -> (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
    Interner,
) {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::UNIFORM_BLOCKS);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    (parsed, resolved, typed, interner)
}

#[test]
fn inexact_core_lattice_diag_and_ast_parse_branches() -> TestRes {
    // 1. Cover inexact.rs Display & PrecisionOriginKind::label arms.
    let abs_only = ApproxBounds::new(None, Some(rat(1, 100)?));
    assert_eq!(abs_only.to_string(), "absErr: 1/100r");
    for kind in [
        PrecisionOriginKind::RoundingOp,
        PrecisionOriginKind::InexactFloatLiteral,
        PrecisionOriginKind::NarrowingCast,
        PrecisionOriginKind::FloatStringParse,
        PrecisionOriginKind::ApproxAnnot,
        PrecisionOriginKind::QuantizedOp,
        PrecisionOriginKind::Dequantize,
        PrecisionOriginKind::ParamAnnotation,
        PrecisionOriginKind::ExprAnnotation,
        PrecisionOriginKind::CallReturn,
    ] {
        assert!(!kind.label().is_empty());
    }

    // 2. Cover diag.rs empty-origin, empty-detail, and diamond-DAG dedup branches.
    let mut origins = OriginArena::new();
    let d_none = diag_precision_leak(
        Span::synthetic(),
        "none",
        &PrecisionLevel::Ieee,
        &PrecisionLevel::Exact,
        &origins,
        None,
    );
    assert!(d_none.derivation.is_empty());
    let o_empty = origins.push_site(
        PrecisionOriginKind::NarrowingCast,
        Span::synthetic(),
        PrecisionLevel::Ieee,
        "",
        None,
    );
    let o_left = origins.push_site(
        PrecisionOriginKind::FloatStringParse,
        Span::synthetic(),
        PrecisionLevel::Ieee,
        "parse",
        Some(o_empty),
    );
    let o_right = origins.push_site(
        PrecisionOriginKind::ExprAnnotation,
        Span::synthetic(),
        PrecisionLevel::Ieee,
        "annot",
        Some(o_empty),
    );
    let o_join = origins.join(Some(o_left), Some(o_right));
    let d_diamond = diag_precision_leak(
        Span::synthetic(),
        "diamond",
        &PrecisionLevel::Ieee,
        &PrecisionLevel::Exact,
        &origins,
        o_join,
    );
    assert_eq!(d_diamond.derivation.len(), 3);

    // 3. Cover lattice.rs remaining arms (Bf16/F32/F64, non-pow2, Sterbenz branches).
    assert_eq!(is_exact_pow2_rat(&rat(1, 3)?), None);
    assert_eq!(is_exact_pow2_rat(&rat(3, 1)?), None);
    assert_eq!(is_exact_pow2_rat(&rat(2, 3)?), None);
    assert!(is_pow2_scale_proved_exact(
        &rat(1, 1)?,
        &rat(2, 1)?,
        2,
        false,
        FloatKind::Bf16
    ));
    assert!(is_pow2_scale_proved_exact(
        &rat(1, 1)?,
        &rat(2, 1)?,
        2,
        false,
        FloatKind::F64
    ));
    assert!(!is_pow2_scale_proved_exact(
        &rat(1, 1)?,
        &rat(2, 1)?,
        1024,
        false,
        FloatKind::F64
    ));
    assert!(!is_pow2_scale_proved_exact(
        &rat(1, 1)?,
        &rat(2, 1)?,
        200,
        true,
        FloatKind::Bf16
    ));
    assert!(is_sterbenz_exact(
        &rat(-3, 2)?,
        &rat(-1, 1)?,
        &rat(-2, 1)?,
        &rat(-1, 1)?
    ));
    assert!(!is_sterbenz_exact(
        &rat(-5, 1)?,
        &rat(-1, 1)?,
        &rat(-1, 1)?,
        &rat(-1, 1)?
    ));
    assert!(!is_sterbenz_exact(
        &rat(1, 1)?,
        &rat(1, 1)?,
        &rat(3, 1)?,
        &rat(4, 1)?
    ));
    assert!(is_rat_cast_proved_exact(&rat(1, 2)?, FloatKind::Bf16));
    assert!(is_rat_cast_proved_exact(&rat(1, 4)?, FloatKind::F32));
    Ok(())
}

#[test]
fn inexact_all_ast_forms_facets_annots_loops_and_wide_arity() -> TestRes {
    let src = r#"
type WeightInt8 = Quant(elem: #i8);
type MyF = f64;
TOP_P = 0.1;

need_exact(x: f64 with inexact(false)) -> f64 = x;
need_exact_top(TOP_P: f64 with inexact(false)) -> f64 = TOP_P;

// Multi-facet type, unknown facet, precision atoms, and return seed raising.
multi_facets(
    a: f64 with inexact(false) with precision(#ieee) with other(1),
    b: f64 with precision(#approx) with precision(#quantized) with precision(#bad),
    c: f64 with precision(1) with inexact(1),
    d: [f64],
    e: f32[1.0..=2.0],
    f: f16[1.0..=2.0],
    g: bf16[1.0..=2.0],
    w: WeightInt8
) -> f64 with inexact() {
    local _p1 = (0.5 with inexact());
    local _p2 = (0.5 with inexact(1));
    local _p3 = (0.5 with precision(#approx));
    local _p4 = (0.5 with precision(#quantized));
    local _p5 = (0.5 with precision(#bad));
    local _p6 = (0.5 with precision(1));
    local _p7 = (0.5 with other(1));
    local _f1 = 0.5bf16 + 0.5f16 + 0.5f32 + 1e2 + (-1.5e2) + 1e5000;
    local _e1 = e * (-2.0);
    local _e2 = f * 2.0;
    local _e3 = g * 2.0;
    local _i1 = f64(1) + f64(2);
    local _m1 = Map(0.1);
    local _m2 = Set(0.1);
    local _u1 = ext_unknown(0.1);
    local _u2 = (0.1).ext_method(0.2);
    local _u3 = (0.1).sqrt();
    local _u4 = 0.1 ~ext_infix~ 0.2;
    local _n1 = !true;
    local _q: WeightInt8 = w;
    local _l: f64 with inexact() = 0.5;
    0.5
}

// Multi-annot, @inexact, @precision, @approx fallback args, and cyclic @approx widening (>2 updates).
@other
@inexact(true)
@precision(#ieee)
@approx(relErr: 1e-2, other: 1)
@approx(absErr: 1e-3)
annot_fn(x: f64) -> f64 = x;

@approx(relErr: 1e-5)
cyc_a(n: int) -> f64 = if n <= 0 { 0.5 } else { cyc_b(n - 1) };
@approx(relErr: 1e-4)
cyc_b(n: int) -> f64 = if n <= 0 { 0.5 } else { cyc_c(n - 1) };
@approx(relErr: 1e-3)
cyc_c(n: int) -> f64 = if n <= 0 { 0.5 } else { cyc_d(n - 1) };
@approx(relErr: 1e-2)
cyc_d(n: int) -> f64 = if n <= 0 { 0.5 } else { cyc_a(n - 1) };

// Method on non-quant receiver using `this`.
MyF.self_id() -> MyF = this;

// Control flow, Range, With, For, Loop, Initial, IndexedDef, Push, Interp, Lambda, Pun, Shadowing.
all_forms(c: bool, xs: [f64], ia: int[0..=5], ib: int[0..=5]) -> f64 {
    local r = { a: 0.1, TOP_P: };
    local r2 = r with { a = 0.2 };
    local _rg1 = 1..=5;
    local _rg2 = 1..;
    local _f1 = for x in xs where x > 0.0 { x + 0.1 };
    local _f2 = for _ in xs { 0.1 };
    local _lp = loop t {
        initial yi: f64 with inexact() = 0.5;
        initial p1, p2 = (0.1, 0.2);
        initial arr[0] = 0.1;
        fam[i in 0..<2] = 0.1 with fam[-1] = 0.0;
        m.out[0] <- 0.1;
        while t < 1;
        until t > 0;
        break;
        yi
    };
    local _s = "val=${0.1 == 0.2}";
    local _c1 = ((v: f64) -> v + 0.1)(0.5);
    local _c2 = need_exact_top(TOP_P:);
    local _sh = 0.1;
    local _inner = {
        local _sh = 0.5;
        _sh
    };
    local _sc = false && (0.1 == 0.2);
    local _el = (1 div 1) else #divByZero -> 0.1;
    local _int_ops = (f64(ia) - f64(ib)) + (f64(ia) * f64(ib));
    local _p_w, _ = (0.1, 0.2);
    if c {
        return 0.1;
    } else {
        return 0.2;
    }
}

// > 16 parameters to exercise the FastHashMap branch in map_args_to_param_slots.
wide_18(
    p0: f64, p1: f64, p2: f64, p3: f64, p4: f64, p5: f64,
    p6: f64, p7: f64, p8: f64, p9: f64, p10: f64, p11: f64,
    p12: f64, p13: f64, p14: f64, p15: f64, p16: f64, p17: f64 with inexact(false)
) -> f64 = p0;
call_wide() -> f64 = wide_18(
    0.5, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5,
    0.5, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5, p17: 0.1
);
"#;
    let (p, r, t, i) = check_src(src);
    let ptab = analyze_unit_precision(&p.arena, &p.top_decls, &r, &t, &i);
    assert!(ptab.has_errors());
    assert!(
        ptab.diagnostics
            .iter()
            .filter(|d| d.code.as_str() == E_PRECISION_LEAK)
            .count()
            >= 2
    );
    assert!(ptab.warning_count >= 2);
    Ok(())
}

#[test]
fn quant_all_ast_forms_parser_errors_and_fixed_lower_branches() -> TestRes {
    // 1. Exhaustive Quant & Fixed AST parser error matrix (`parse_scale.rs` + `parse_ty.rs`).
    let bad_specs = r#"
type S1 = Quant(elem: #i8, scale: f32);
type S2 = Quant(elem: #i8, rounding: #bogus);
type S3 = Quant(elem: #i8, rounding: f32);
type S4 = Quant(elem: #i8, rounding: #stochastic());
type S5 = Quant(elem: #i8, rounding: #stochastic(42));
type S6 = Quant(elem: #i8, rounding: #stochastic(bad: 1));
type S7 = Quant(elem: #i8, rounding: #stochastic(seed: 999999999999999999999999999));
type S8 = Quant(elem: #i8, rounding: #stochastic(seed: #bad));
type S9 = Quant(elem: #i8, scale: #perTensor());
type S10 = Quant(elem: #i8, scale: #perTensor(f32, #asymmetric, #extra));
type S11 = Quant(elem: #i8, scale: #perChannel(axis: 0, zeroPoint: #asymmetric));
type S12 = Quant(elem: #i8, scale: #perChannel(axis: 0, dtype: f32, bad: 1));
type S13 = Quant(elem: #i8, scale: #group(size: 32));
type S14 = Quant(elem: #i8, scale: #group(size: 32, dtype: f32, bad: 1));
type S15 = Quant(elem: #fp4_e2m1, scale: #nvfp4(block: 16, bad: 1));
type S16 = Quant(elem: #i8, scale: #perTensor(dtype: i128));
type S17 = Quant(elem: #i8, scale: #perTensor(dtype: 123));
type S18 = Quant(elem: #i8, scale: #perTensor(dtype: f32, zeroPoint: #bogus));
type S19 = Quant(elem: #e8m0, scale: #perTensor(dtype: f32));
type S20 = Quant(scale: #none);
type S21 = Quant(elem: #i8, bad: #none);
type S22 = Quant(#i8, #none, #nearestEven, #extra);
type F1 = Fixed(intBits: 1);
type F2 = Fixed(intBits: 1, fracBits: 15, extra: 2);
type F3 = Fixed(1, 15, 3);
type F4 = Fixed(intBits: 70000, fracBits: 1);
type F5 = Fixed(intBits: #bad, fracBits: 1);
type Other = Map(int, int);
"#;
    let (ps, rs, ts, is_) = check_src(bad_specs);
    let rep_s = check_unit_fixed_quant(&ps.arena, &ps.top_decls, &rs, &ts, &is_);
    assert!(
        rep_s
            .diagnostics
            .iter()
            .filter(|d| d.code.as_str() == E_QUANT_INVALID_SPEC)
            .count()
            >= 20,
        "expected >=20 invalid spec diagnostics: {:?}",
        rep_s.diagnostics
    );
    assert!(
        rep_s
            .diagnostics
            .iter()
            .any(|d| d.code.as_str() == E_QUANT_STOCHASTIC_SEED_REQUIRED)
    );

    // 2. All AST forms in quant walker + Fixed method `this`, abs/min/max, returns, blocks.
    let q_forms = r#"
type AudioSample = Fixed(intBits: 1, fracBits: 15);
type BlockMxFp4 = Quant(elem: #fp4_e2m1, scale: #mx(block: 32, dtype: #e8m0));
type QNone = Quant(elem: #fp8_e4m3);
type QFnuz = Quant(elem: #fp8_e4m3fnuz);

TOP_FNUZ: QFnuz = f32(0.0).quantize(to: QFnuz);
take_std(x: QNone) -> QNone = x;
take_top_std(TOP_FNUZ: QNone) -> QNone = TOP_FNUZ;

AudioSample.double_this() -> AudioSample = this + this;
fixed_abs(a: f64[0.0..=2.0]) -> AudioSample = abs(a - 1.0);
fixed_minmax(a: AudioSample, b: AudioSample) -> AudioSample = min(a, b) + max(a, b);
fixed_dead_then(a: AudioSample, b: AudioSample) -> AudioSample = if true { a + b } else { a };
fixed_returns(flag: bool, a: AudioSample, b: AudioSample) -> AudioSample {
    local x = a;
    local _y = {
        local x = b;
        x
    };
    if flag {
        return (@approx(absErr: 1e-4) (a + b));
    } else {
        return a;
    }
}
fixed_unlowerable(a: AudioSample, b: AudioSample) -> AudioSample {
    local _d = a / b;
    local _u = unknown_fn(a);
    local _c = ((z: AudioSample) -> z)(a);
    local _p = abs(a:);
    return a, b;
}

quant_all_forms(
    c: bool,
    a: BlockMxFp4,
    b: BlockMxFp4,
    s: QNone,
    f: QFnuz,
    ws: [BlockMxFp4],
    raw: [f32]
) -> QNone {
    local _rhs = 1.0 + a;
    local _ops = (a - b, a * b, a / b, a ^ b, a == b);
    local _mm1 = matmul(s, f);
    local _mm2 = s.matmul(f);
    local _q1 = quantize(raw, to: QNone, rounding: #stochastic(seed: 7));
    local _q2 = quantize(raw, #stochastic);
    local _um = a.unknown_m();
    local _ui = a ~unknown_inf~ b;
    local _arr = [a, b];
    local _rec = { k: f, TOP_FNUZ: };
    local _w = _rec with { k = a + b };
    local _fld = (_rec.k, _rec?.k, a::quant, a is QNone);
    local _disp = ({}, { a }, { a -> b });
    local _rg = (0..=1, 0..);
    local _pb = (a == b) &&& (s == f);
    local _si = "x=${a + b}";
    local _m = match c {
        true where (a == b) -> s,
        false -> f,
    };
    local _e = (1 div 1) else #divByZero -> a + b;
    local _fr = for e in ws where (e == a) { e };
    local _fr2 = for _ in ws { a };
    local _lp = loop t {
        initial q0: QNone = f;
        initial p1, p2 = (s, f);
        initial arr[0] = a + b;
        fam[i in 0..<2] = a + b with fam[-1] = s;
        m.out[0] <- a + b;
        while t < 1;
        until t > 0;
        break;
        q0
    };
    local _lam = ((q: BlockMxFp4, bad: Quant(elem: #bf8)) -> q + q)(a, f);
    local _sh = s;
    local _blk = {
        local _sh = f;
        _sh
    };
    local _bad_loc: Quant(elem: #bf8) = f;
    local _pa, _ = (a, b);
    local _pun = take_top_std(TOP_FNUZ:);
    (@approx(absErr: 1e-4) s)
}
"#;
    let (pq, rq, tq, iq) = check_src(q_forms);
    let rep_q = check_unit_fixed_quant(&pq.arena, &pq.top_decls, &rq, &tq, &iq);
    assert!(
        rep_q
            .diagnostics
            .iter()
            .filter(|d| d.code.as_str() == E_FIXED_OVERFLOW)
            .count()
            >= 3,
        "expected >=3 fixed overflows: {:?}",
        rep_q.diagnostics
    );
    assert!(
        rep_q
            .diagnostics
            .iter()
            .filter(|d| d.code.as_str() == E_QUANT_STORAGE_ONLY)
            .count()
            >= 5,
        "expected >=5 storageOnly errors: {:?}",
        rep_q.diagnostics
    );
    Ok(())
}

#[test]
fn fixed_check_and_witness_exhaustive_branches() -> TestRes {
    // 1. FloatDomain F16/Bf16 conversions & >128-bit overflow.
    let f16_fd = FloatDomain::F16(FloatInterval16::closed(
        CanonF16::from_f32(-0.5),
        CanonF16::from_f32(0.5),
        false,
    ));
    let bf16_fd = FloatDomain::Bf16(FloatIntervalBf16::closed(
        CanonBf16::from_f32(-1.0),
        CanonBf16::from_f32(1.0),
        false,
    ));
    assert!(float_domain_to_fixed_bounds(f16_fd).is_some());
    assert!(float_domain_to_fixed_bounds(bf16_fd).is_some());
    assert_eq!(
        derive_required_int_bits(&Rat::zero(), &Rat::from_int(Int::pow2(130)), 0, true),
        None
    );

    let q1_15 = FixedSpec::signed(1, 15)?;
    let q64_64 = FixedSpec::signed(64, 64)?;
    let uq2_6 = FixedSpec::unsigned(2, 6)?;

    // 2. Inverted Input bounds -> Err(E_QUANT_INVALID_SPEC).
    let inv = check_fixed_overflow(
        &[FixedExpr::Input {
            name: "x".to_owned(),
            lo: rat(2, 1)?,
            hi: rat(1, 1)?,
            spec: None,
        }],
        q1_15,
        Span::synthetic(),
    )
    .err()
    .ok_or("expected inverted bounds error")?;
    assert_eq!(inv.code.as_str(), E_QUANT_INVALID_SPEC);

    // 3. Peak accumulator > 128 bits (`Q64.64 * Q64.64`).
    let wide_mul = vec![
        FixedExpr::Input {
            name: "a".to_owned(),
            lo: rat(-1, 1)?,
            hi: rat(1, 1)?,
            spec: Some(q64_64),
        },
        FixedExpr::Input {
            name: "b".to_owned(),
            lo: rat(-1, 1)?,
            hi: rat(1, 1)?,
            spec: Some(q64_64),
        },
        FixedExpr::Mul(0, 1),
    ];
    let wide_err = check_fixed_overflow(&wide_mul, q1_15, Span::synthetic())
        .err()
        .ok_or("expected peak_accum > 128 error")?;
    assert_eq!(wide_err.code.as_str(), E_FIXED_OVERFLOW);

    // 4. Ties-to-even round-up inside Rescale (rem > half and odd tie) + witness through Rescale.
    let q2_1 = FixedSpec::signed(2, 1)?; // [-2, 1.5], step = 0.5
    let round_up = vec![
        FixedExpr::Input {
            name: "x".to_owned(),
            lo: rat(3, 4)?,  // 0.75 * 2 = 1.5 (odd tie -> 2 -> 1.0)
            hi: rat(15, 8)?, // 1.875 * 2 = 3.75 (rem > half -> 4 -> 2.0 > 1.5 -> overflow!)
            spec: None,
        },
        FixedExpr::Rescale { src: 0, dst: q2_1 },
    ];
    assert_eq!(
        check_fixed_overflow(&round_up, q2_1, Span::synthetic())
            .err()
            .map(|d| d.code.as_str()),
        Some(E_FIXED_OVERFLOW)
    );

    // 5. Abs branches (all-neg, straddling |al|>ah, straddling ah>|al|) + witness polarities for Abs/Min/Max/Join/Mul/diamond.
    let witness_cases: Vec<(Vec<FixedExpr>, FixedSpec)> = vec![
        // Abs max + Abs min on positive/negative inputs + diamond reuse
        (
            vec![
                FixedExpr::Input {
                    name: "a".to_owned(),
                    lo: rat(-3, 1)?,
                    hi: rat(-2, 1)?,
                    spec: None,
                },
                FixedExpr::Abs(0),
                FixedExpr::Add(1, 1), // diamond -> visited dedup
            ],
            q1_15,
        ),
        (
            vec![
                FixedExpr::Input {
                    name: "a".to_owned(),
                    lo: rat(2, 1)?,
                    hi: rat(3, 1)?,
                    spec: None,
                },
                FixedExpr::Abs(0),
                FixedExpr::Neg(1), // overflows low (-3) -> want_max=false on Neg -> Abs max_dir=true; flip via Sub for Abs min
            ],
            q1_15,
        ),
        (
            vec![
                FixedExpr::Input {
                    name: "a".to_owned(),
                    lo: rat(2, 1)?,
                    hi: rat(3, 1)?,
                    spec: None,
                },
                FixedExpr::Abs(0),
                FixedExpr::Const(rat(10, 1)?),
                FixedExpr::Sub(1, 2), // [2-10, 3-10] = [-8, -7] -> want_max=false on Abs(pos)
            ],
            uq2_6,
        ),
        (
            vec![
                FixedExpr::Input {
                    name: "a".to_owned(),
                    lo: rat(-3, 1)?,
                    hi: rat(-2, 1)?,
                    spec: None,
                },
                FixedExpr::Abs(0),
                FixedExpr::Const(rat(10, 1)?),
                FixedExpr::Sub(1, 2), // want_max=false on Abs(neg)
            ],
            uq2_6,
        ),
        (
            vec![
                FixedExpr::Input {
                    name: "a".to_owned(),
                    lo: rat(-1, 1)?,
                    hi: rat(3, 1)?,
                    spec: None,
                },
                FixedExpr::Abs(0),
            ],
            q1_15,
        ),
        // Min max_dir=true, max_dir=false (left & right)
        (
            vec![
                FixedExpr::Input {
                    name: "a".to_owned(),
                    lo: rat(2, 1)?,
                    hi: rat(3, 1)?,
                    spec: None,
                },
                FixedExpr::Input {
                    name: "b".to_owned(),
                    lo: rat(2, 1)?,
                    hi: rat(4, 1)?,
                    spec: None,
                },
                FixedExpr::Min(0, 1),
            ],
            q1_15,
        ),
        (
            vec![
                FixedExpr::Input {
                    name: "a".to_owned(),
                    lo: rat(-4, 1)?,
                    hi: rat(0, 1)?,
                    spec: None,
                },
                FixedExpr::Input {
                    name: "b".to_owned(),
                    lo: rat(-2, 1)?,
                    hi: rat(0, 1)?,
                    spec: None,
                },
                FixedExpr::Min(0, 1),
            ],
            q1_15,
        ),
        (
            vec![
                FixedExpr::Input {
                    name: "a".to_owned(),
                    lo: rat(-2, 1)?,
                    hi: rat(0, 1)?,
                    spec: None,
                },
                FixedExpr::Input {
                    name: "b".to_owned(),
                    lo: rat(-4, 1)?,
                    hi: rat(0, 1)?,
                    spec: None,
                },
                FixedExpr::Min(0, 1),
            ],
            q1_15,
        ),
        // Max max_dir=true (left & right), max_dir=false
        (
            vec![
                FixedExpr::Input {
                    name: "a".to_owned(),
                    lo: rat(0, 1)?,
                    hi: rat(5, 1)?,
                    spec: None,
                },
                FixedExpr::Input {
                    name: "b".to_owned(),
                    lo: rat(0, 1)?,
                    hi: rat(2, 1)?,
                    spec: None,
                },
                FixedExpr::Max(0, 1),
            ],
            q1_15,
        ),
        (
            vec![
                FixedExpr::Input {
                    name: "a".to_owned(),
                    lo: rat(0, 1)?,
                    hi: rat(2, 1)?,
                    spec: None,
                },
                FixedExpr::Input {
                    name: "b".to_owned(),
                    lo: rat(0, 1)?,
                    hi: rat(5, 1)?,
                    spec: None,
                },
                FixedExpr::Max(0, 1),
            ],
            q1_15,
        ),
        (
            vec![
                FixedExpr::Input {
                    name: "a".to_owned(),
                    lo: rat(-5, 1)?,
                    hi: rat(-2, 1)?,
                    spec: None,
                },
                FixedExpr::Input {
                    name: "b".to_owned(),
                    lo: rat(-4, 1)?,
                    hi: rat(-2, 1)?,
                    spec: None,
                },
                FixedExpr::Max(0, 1),
            ],
            q1_15,
        ),
        // Join max_dir=true (left & right), max_dir=false (left & right) + Rescale witness
        (
            vec![
                FixedExpr::Input {
                    name: "a".to_owned(),
                    lo: rat(-4, 1)?,
                    hi: rat(0, 1)?,
                    spec: None,
                },
                FixedExpr::Input {
                    name: "b".to_owned(),
                    lo: rat(-2, 1)?,
                    hi: rat(0, 1)?,
                    spec: None,
                },
                FixedExpr::Join(0, 1),
            ],
            q1_15,
        ),
        (
            vec![
                FixedExpr::Input {
                    name: "a".to_owned(),
                    lo: rat(-2, 1)?,
                    hi: rat(0, 1)?,
                    spec: None,
                },
                FixedExpr::Input {
                    name: "b".to_owned(),
                    lo: rat(-4, 1)?,
                    hi: rat(0, 1)?,
                    spec: None,
                },
                FixedExpr::Join(0, 1),
            ],
            q1_15,
        ),
        (
            vec![
                FixedExpr::Input {
                    name: "a".to_owned(),
                    lo: rat(0, 1)?,
                    hi: rat(5, 1)?,
                    spec: None,
                },
                FixedExpr::Input {
                    name: "b".to_owned(),
                    lo: rat(0, 1)?,
                    hi: rat(2, 1)?,
                    spec: None,
                },
                FixedExpr::Join(0, 1),
            ],
            q1_15,
        ),
        // Mul minimizing corner (want_max=false)
        (
            vec![
                FixedExpr::Input {
                    name: "a".to_owned(),
                    lo: rat(-2, 1)?,
                    hi: rat(1, 2)?,
                    spec: None,
                },
                FixedExpr::Input {
                    name: "b".to_owned(),
                    lo: rat(1, 2)?,
                    hi: rat(2, 1)?,
                    spec: None,
                },
                FixedExpr::Mul(0, 1), // min = -4 -> overflows low
                FixedExpr::Rescale {
                    src: 2,
                    dst: FixedSpec::signed(4, 4)?,
                },
            ],
            q1_15,
        ),
    ];
    for (dag, tgt) in &witness_cases {
        let err = check_fixed_overflow(dag, *tgt, Span::synthetic())
            .err()
            .ok_or("expected overflow witness case")?;
        assert_eq!(err.code.as_str(), E_FIXED_OVERFLOW);
        assert!(err.notes.iter().any(|n| n.contains("overflow witness")));
    }
    Ok(())
}

#[test]
fn remaining_fallback_and_error_branches_close_all_files_above_95() -> TestRes {
    // 1. Inexact remaining branches: live Else, Name on top-level binds, labeled-before-positional,
    // float Pow, precision meet/call errors, decimal parse errors, untyped fallbacks, dead root.
    let p_src = r#"
TOP_EXACT = 0.5;
TOP_INEXACT = 0.1;
TOP_INT = 1;

strict_pair(strict: f64 with inexact(false), loose: f64) -> f64 = loose;
uniq_f(x: f64 with inexact(false)) -> f64 = x;
ovl_f(x: f64) -> f64 = x;
ovl_f(x: int) -> int = x;

@approx(relErr:)
edge_inexact(
    n: int,
    a: f64 with precision(#ieee) with inexact(false),
    b: f64 with precision(foo(1)) with precision(#other(1)),
    t: (int, int),
    ib: int[1..=4],
    s: Utf8String
) -> f64 {
    local _top = TOP_EXACT + TOP_INEXACT;
    local _ti = TOP_INT;
    local _th = this;
    local _no_else = if true { 0.5 };
    local _el = (1 div n) else #divByZero -> 0.1;
    local _pow = 0.5 ^ 2.0;
    local _pos_after_lbl = strict_pair(loose: 0.5, 0.1);
    local _pos_after_lbl2 = strict_pair(strict: 0.5, 0.1);
    local _p1 = f64("1eabc") + f64("-1.5") + f64("abc") + f64("1e-5000") + f64("1.00000e-4095") + f64(2);
    local _i_mul = (ib * 2.0) + (n * 2.0) + (s * 2.0) + (0.5 * 2);
    local _ex_f = (0.5 with precision(#exact)) + (0.5 with precision()) + (@other 0.5);
    local _fb1 = uniq_f(1, 2);
    local _fb2 = (1).uniq_f(2);
    local _fb3 = ovl_f(1, 2, 3);
    local _fb4 = unknown_callee(TOP_INEXACT:, TOP_EXACT:, missing_pun:);
    local _fb5 = unknown_callee({ TOP_INEXACT:, TOP_EXACT:, missing_pun: });
    local _fb6 = 0.5 + "bad";
    _top
}
"#;
    let (p, r, t, mut i) = check_src(p_src);
    let ptab = analyze_unit_precision(&p.arena, &p.top_decls, &r, &t, &i);
    assert!(ptab.has_errors());
    // Run with an empty TypedUnit to exercise fallback paths when expr_types / selected_puns are absent.
    let (_, _, empty_typed) =
        check_module_source_with_config(FileId(1), "", &mut i, CheckConfig::UNIFORM_BLOCKS);
    let fb_tab = analyze_unit_precision(&p.arena, &p.top_decls, &r, &empty_typed, &i);
    assert!(fb_tab.error_count > 0 || fb_tab.warning_count == 0);
    // Also exercise `dead.is_dead(eid)` root check in `eval_expr` and `flow_edges`.
    let mut all_dead: FastHashSet<ExprId> = FastHashSet::default();
    for idx in 0..p.arena.expr_count() {
        all_dead.insert(ExprId(u32::try_from(idx).unwrap_or(0)));
    }
    let dead_tab = analyze_unit_precision_with_dead(&p.arena, &p.top_decls, &r, &t, &i, &all_dead);
    assert!(
        dead_tab
            .diagnostics
            .iter()
            .all(|d| d.code.as_str() != E_PRECISION_LEAK),
        "all body precision leaks must be skipped when all exprs are dead: {:?}",
        dead_tab.diagnostics
    );

    // 2. Quant remaining branches: live Else & guarded Match, parse_scale error positions,
    // ast_call fallbacks/unknown-label/positional-seed/RHS-ok, fixed_lower unlowerable/dead/this.
    let q_src = r#"
type AudioSample = Fixed(intBits: 1, fracBits: 15);
type BlockMxFp4 = Quant(elem: #fp4_e2m1, scale: #mx(block: 32, dtype: #e8m0));
type QNone = Quant(elem: #fp8_e4m3);
type QFnuz = Quant(elem: #fp8_e4m3fnuz);

type BP1 = Quant(elem: #i8, scale: #perTensor(#bad));
type BP2 = Quant(elem: #i8, scale: #perTensor(f32, #badzp));
type BP3 = Quant(elem: #i8, scale: #perChannel(axis: #x));
type BP4 = Quant(elem: #i8, scale: #perChannel(axis: 0, dtype: #x));
type BP5 = Quant(elem: #i8, scale: #perChannel(axis: 0, dtype: f32, zeroPoint: #x));
type BP6 = Quant(elem: #i8, scale: #perChannel(#x));
type BP7 = Quant(elem: #i8, scale: #perChannel(0, #x));
type BP8 = Quant(elem: #i8, scale: #perChannel(0, f32, #x));
type BP9 = Quant(elem: #i8, scale: #group(size: #x));
type BP10 = Quant(elem: #i8, scale: #group(size: 32, dtype: #x));
type BP11 = Quant(elem: #i8, scale: #group(size: 32, dtype: f32, zeroPoint: #x));
type BP12 = Quant(elem: #i8, scale: #group(#x));
type BP13 = Quant(elem: #i8, scale: #group(32, #x));
type BP14 = Quant(elem: #i8, scale: #group(32, f32, #x));
type BP15 = Quant(elem: #fp4_e2m1, scale: #mx(block: #x));
type BP16 = Quant(elem: #fp4_e2m1, scale: #mx(block: 32, dtype: #x));
type BP17 = Quant(elem: #fp4_e2m1, scale: #mx(#x));
type BP18 = Quant(elem: #fp4_e2m1, scale: #mx(32, #x));
type BP19 = Quant(elem: #fp4_e2m1, scale: #nvfp4(block: #x));
type BP20 = Quant(elem: #fp4_e2m1, scale: #nvfp4(block: 16, dtype: #x));
type BP21 = Quant(elem: #fp4_e2m1, scale: #nvfp4(block: 16, outer: #x));
type BP22 = Quant(elem: #fp4_e2m1, scale: #nvfp4(#x));
type BP23 = Quant(elem: #fp4_e2m1, scale: #nvfp4(16, #x));
type BP24 = Quant(elem: #fp4_e2m1, scale: #nvfp4(16, #fp8_e4m3, #x));

TOP_FNUZ: QFnuz = f32(0.0).quantize(to: QFnuz);
uniq_q(x: QNone) -> QNone = x;

QNone.non_fixed_this() -> AudioSample = this;
fixed_edge(flag: bool, a: AudioSample, b: AudioSample) -> AudioSample {
    local _x, _y = (1, 2);
    a;
    if flag {
        return unknown_val(a);
    } else {
        unbound_var
    }
}

quant_edge(n: int, s: QNone, f: QFnuz, a: BlockMxFp4, raw: [f32]) -> QNone {
    local _rhs_ok = 1.0 + s;
    local _el = (1 div n) else #divByZero -> a + a;
    local _m = match n {
        1 where (n > 0) -> s,
        _ -> f,
    };
    local _q_pos = quantize(raw, to:, rounding: #stochastic(42));
    local _unk_lbl = uniq_q(unknown_lbl: f);
    local _fb1 = uniq_q(f, s);
    local _fb2 = f.uniq_q(s);
    local _fb3 = unknown_q(TOP_FNUZ:);
    local _fb4 = unknown_q({ TOP_FNUZ: });
    s
}
"#;
    let (pq, rq, tq, iq) = check_src(q_src);
    let rep_q = check_unit_fixed_quant(&pq.arena, &pq.top_decls, &rq, &tq, &iq);
    assert!(
        rep_q
            .diagnostics
            .iter()
            .filter(|d| d.code.as_str() == E_QUANT_INVALID_SPEC)
            .count()
            >= 24
    );
    // Exercise dead root + both-dead-if-branches in `ast_walk_sched` & `fixed_lower`.
    let mut dead_q: FastHashSet<ExprId> = FastHashSet::default();
    for idx in 0..pq.arena.expr_count() {
        let eid = ExprId(u32::try_from(idx).unwrap_or(0));
        if let Some(Expr::If {
            then_branch,
            else_branch,
            ..
        }) = pq.arena.expr(eid)
        {
            dead_q.insert(*then_branch);
            if let Some(eb) = else_branch {
                dead_q.insert(*eb);
            }
        }
    }
    let _ = check_unit_fixed_quant_with_dead(&pq.arena, &pq.top_decls, &rq, &tq, &iq, &dead_q);
    for idx in 0..pq.arena.expr_count() {
        dead_q.insert(ExprId(u32::try_from(idx).unwrap_or(0)));
    }
    let _ = check_unit_fixed_quant_with_dead(&pq.arena, &pq.top_decls, &rq, &tq, &iq, &dead_q);
    Ok(())
}
