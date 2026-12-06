//! Integration and unit tests for `R6-01b/inexact-lat` (`zed-check::inexact`)
//! and `R6-01b/fixed-quant` (`zed-check::quant`) (`design/04-05 §3, §5, §6`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::inexact::{
    ApproxBounds, E_PRECISION_LEAK, E_PRECISION_NON_REMOVABLE, ExactIntBinOp, OriginArena,
    PrecisionLevel, W_INEXACT_EQ, W_INEXACT_MAP_KEY, W_INEXACT_ROUNDED_EQ, analyze_unit_precision,
    analyze_unit_precision_with_dead, check_without_precision_rejected, exact_int_limit,
    is_exact_pow2_rat, is_int_cast_proved_exact, is_int_op_proved_exact,
    is_pow2_scale_proved_exact, is_rat_cast_proved_exact, is_rounding_fn_name, is_sterbenz_exact,
    is_unary_or_minmax_exact, is_widening_float_cast,
};
use zed_check::quant::{
    E_FIXED_OVERFLOW, E_QUANT_FORMAT_MISMATCH, E_QUANT_INVALID_SPEC,
    E_QUANT_STOCHASTIC_SEED_REQUIRED, E_QUANT_STORAGE_ONLY, FixedExpr, QuantArithOp,
    check_fixed_overflow, check_quant_assign_or_call_compat, check_quant_dequant,
    check_quant_fused_matmul, check_quant_scalar_op, check_stochastic_rounding_seed,
    check_unit_fixed_quant, check_unit_fixed_quant_with_dead, derive_required_int_bits,
    float_domain_to_fixed_bounds, int_interval_to_fixed_bounds, quant_type_error_to_diag,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_diag::Severity;
use zed_domains::{FloatInterval32, FloatInterval64, Interval};
use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_resolve::DefId;
use zed_span::{FileId, Span};
use zed_syntax::ast::{Decl, Expr, ExprId};
use zed_types::quant::{
    FixedSpec, QuantElem, QuantRounding, QuantScale, QuantSpec, QuantTypeError,
};
use zed_types::{FacetArg, FacetRegistry, FloatDomain, FloatKind};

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

fn def_by_name(
    parsed: &zed_syntax::ParseOutput,
    resolved: &zed_resolve::ResolvedUnit,
    interner: &Interner,
    target: &str,
) -> Result<DefId, Box<dyn Error>> {
    for &raw_did in &parsed.top_decls {
        let mut did = raw_did;
        while let Some(Decl::Annotated { decl, .. }) = parsed.arena.decl(did) {
            did = *decl;
        }
        let name = match parsed.arena.decl(did) {
            Some(Decl::Function { name, .. } | Decl::Method { name, .. }) => Some(*name),
            Some(Decl::Bind { targets, .. }) => match targets.first() {
                Some(zed_syntax::ast::BindTarget::Name(sym)) => Some(*sym),
                _ => None,
            },
            _ => None,
        };
        if name.and_then(|s| interner.resolve(s)) == Some(target) {
            return resolved
                .decl_def(did)
                .ok_or_else(|| format!("missing DefId for `{target}`").into());
        }
    }
    Err(format!("def `{target}` not found").into())
}

#[test]
fn precision_lattice_algebra_and_without_rejection() -> TestRes {
    let exact = PrecisionLevel::Exact;
    let ieee = PrecisionLevel::Ieee;
    let a_tight = PrecisionLevel::Approx(ApproxBounds::new(Some(rat(1, 10000)?), None));
    let a_loose = PrecisionLevel::Approx(ApproxBounds::new(Some(rat(1, 100)?), Some(rat(1, 50)?)));
    let a_unb = PrecisionLevel::Approx(ApproxBounds::unbounded());
    let quant = PrecisionLevel::Quantized;

    let elems = [
        exact.clone(),
        ieee.clone(),
        a_tight.clone(),
        a_loose.clone(),
        a_unb.clone(),
        quant.clone(),
    ];
    for a in &elems {
        assert!(a.le(a));
        assert_eq!(a.join(a), *a);
        assert_eq!(a.meet(a), *a);
        for b in &elems {
            assert_eq!(a.join(b), b.join(a));
            assert_eq!(a.meet(b), b.meet(a));
            assert!(a.le(&a.join(b)));
            assert!(b.le(&a.join(b)));
            assert!(a.meet(b).le(a));
            assert!(a.meet(b).le(b));
            if a.le(b) && b.le(a) {
                assert_eq!(a, b);
            }
        }
    }
    assert!(exact.le(&ieee) && ieee.le(&a_tight) && a_tight.le(&a_unb) && a_unb.le(&quant));
    assert!(!ieee.le(&exact) && !a_tight.le(&ieee) && !quant.le(&a_unb));
    assert!(!exact.is_inexact());
    assert!(ieee.is_inexact() && a_tight.is_inexact() && quant.is_inexact());
    assert_eq!(
        PrecisionLevel::from_inexact_flag(false),
        PrecisionLevel::Exact
    );
    assert_eq!(
        PrecisionLevel::from_inexact_flag(true),
        PrecisionLevel::Ieee
    );
    assert_eq!(
        (
            exact.tier_rank(),
            ieee.tier_rank(),
            a_unb.tier_rank(),
            quant.tier_rank()
        ),
        (0, 1, 2, 3)
    );
    assert_eq!(exact.to_string(), "#exact");
    assert_eq!(ieee.to_string(), "#ieee");
    assert_eq!(quant.to_string(), "#quantized");
    assert!(a_loose.to_string().contains("relErr:") && a_loose.to_string().contains("absErr:"));
    assert!(a_unb.to_string().contains("unbounded"));

    // Cross-verify `without inexact` / `without precision` against FacetRegistry.
    let reg = FacetRegistry::with_prelude();
    let d1 =
        check_without_precision_rejected(&reg, "inexact", &FacetArg::Bool(true), Span::synthetic());
    let d2 = check_without_precision_rejected(
        &reg,
        "precision",
        &FacetArg::Atom("ieee".to_owned()),
        Span::synthetic(),
    );
    assert_eq!(d1.code.as_str(), E_PRECISION_NON_REMOVABLE);
    assert_eq!(d2.code.as_str(), E_PRECISION_NON_REMOVABLE);

    let mut arena = OriginArena::new();
    assert!(arena.is_empty());
    let o1 = arena.push_site(
        zed_check::inexact::PrecisionOriginKind::RoundingOp,
        Span::synthetic(),
        PrecisionLevel::Ieee,
        "+",
        None,
    );
    let o2 = arena.push_site(
        zed_check::inexact::PrecisionOriginKind::ApproxAnnot,
        Span::synthetic(),
        a_tight,
        "@approx",
        Some(o1),
    );
    assert_eq!(arena.join(Some(o1), Some(o1)), Some(o1));
    assert!(arena.join(Some(o1), Some(o2)).is_some());
    assert_eq!(arena.len(), 3);
    Ok(())
}

#[test]
fn zed_domains_exactness_proof_catalog_covers_all_six_rules() -> TestRes {
    // 1. Exact integer significand bounds for f64/f32/f16/bf16.
    assert_eq!(exact_int_limit(FloatKind::F64), Int::pow2(53));
    assert_eq!(exact_int_limit(FloatKind::F32), Int::pow2(24));
    assert_eq!(exact_int_limit(FloatKind::F16), Int::pow2(11));
    assert_eq!(exact_int_limit(FloatKind::Bf16), Int::pow2(8));

    let iv_small = Interval::from_i64(-100, 100);
    let iv_big = Interval::from_i64(0, 1 << 25);
    assert!(is_int_op_proved_exact(
        ExactIntBinOp::Add,
        &iv_small,
        &iv_small,
        FloatKind::Bf16
    ));
    assert!(is_int_op_proved_exact(
        ExactIntBinOp::Sub,
        &iv_small,
        &iv_small,
        FloatKind::Bf16
    ));
    assert!(!is_int_op_proved_exact(
        ExactIntBinOp::Mul,
        &iv_small,
        &iv_small,
        FloatKind::Bf16
    ));
    assert!(is_int_op_proved_exact(
        ExactIntBinOp::Mul,
        &iv_small,
        &iv_small,
        FloatKind::F32
    ));
    assert!(!is_int_cast_proved_exact(&iv_big, FloatKind::F32));
    assert!(is_int_cast_proved_exact(&iv_big, FloatKind::F64));
    assert!(!is_int_cast_proved_exact(&Interval::top(), FloatKind::F64));

    // 2. Power-of-two scaling staying normal.
    assert_eq!(is_exact_pow2_rat(&rat(8, 1)?), Some(3));
    assert_eq!(is_exact_pow2_rat(&rat(-1, 4)?), Some(-2));
    assert_eq!(is_exact_pow2_rat(&rat(3, 4)?), None);
    assert_eq!(is_exact_pow2_rat(&Rat::zero()), None);
    assert!(is_pow2_scale_proved_exact(
        &rat(1, 1)?,
        &rat(10, 1)?,
        3,
        false,
        FloatKind::F32
    ));
    assert!(is_pow2_scale_proved_exact(
        &rat(1, 1)?,
        &rat(10, 1)?,
        2,
        true,
        FloatKind::F16
    ));
    assert!(is_pow2_scale_proved_exact(
        &Rat::zero(),
        &Rat::zero(),
        20,
        true,
        FloatKind::F16
    ));
    assert!(!is_pow2_scale_proved_exact(
        &rat(-1, 1)?,
        &rat(1, 1)?,
        2,
        true,
        FloatKind::F32
    ));
    assert!(!is_pow2_scale_proved_exact(
        &rat(1, 1)?,
        &rat(10, 1)?,
        20,
        false,
        FloatKind::F16
    )); // overflows f16
    assert!(!is_pow2_scale_proved_exact(
        &rat(1, 1)?,
        &rat(2, 1)?,
        20,
        true,
        FloatKind::F16
    )); // subnormal f16

    // 3. Sterbenz's lemma (positive and negative intervals).
    assert!(is_sterbenz_exact(
        &rat(1, 1)?,
        &rat(3, 2)?,
        &rat(1, 1)?,
        &rat(3, 2)?
    ));
    assert!(is_sterbenz_exact(
        &rat(-3, 2)?,
        &rat(-1, 1)?,
        &rat(-3, 2)?,
        &rat(-1, 1)?
    ));
    assert!(!is_sterbenz_exact(
        &rat(1, 4)?,
        &rat(2, 1)?,
        &rat(1, 1)?,
        &rat(3, 2)?
    ));
    assert!(!is_sterbenz_exact(
        &rat(-1, 1)?,
        &rat(1, 1)?,
        &rat(1, 1)?,
        &rat(2, 1)?
    ));

    // 4-6. Unary/minmax, widening float casts (f16 <-> bf16 NOT widening!), exact binary rationals.
    assert!(is_unary_or_minmax_exact("abs") && is_unary_or_minmax_exact("copySign"));
    assert!(is_rounding_fn_name("round") && is_rounding_fn_name("awayFromZero"));
    assert!(is_widening_float_cast(FloatKind::F16, FloatKind::F32));
    assert!(is_widening_float_cast(FloatKind::Bf16, FloatKind::F64));
    assert!(is_widening_float_cast(FloatKind::F32, FloatKind::F64));
    assert!(!is_widening_float_cast(FloatKind::F64, FloatKind::F32));
    assert!(!is_widening_float_cast(FloatKind::F16, FloatKind::Bf16));
    assert!(!is_widening_float_cast(FloatKind::Bf16, FloatKind::F16));
    assert!(is_rat_cast_proved_exact(&rat(1, 4)?, FloatKind::F16));
    assert!(!is_rat_cast_proved_exact(&rat(1, 10)?, FloatKind::F64));
    Ok(())
}

#[test]
fn precision_flow_refusals_warnings_non_numeric_and_dead_branch_exclusion() -> TestRes {
    let src = r#"
need_exact(x: f64 with inexact(false)) -> f64 = x;
need_ieee(x: f64 with precision(#ieee)) -> f64 = x;
pass_through(x: f64) -> f64 = x;

@approx(relErr: 1e-3)
approx_val(x: f64) -> f64 = x + 0.5;

exact_lit() -> f64 = 0.5 + 0.25;
inexact_lit() -> f64 = 0.1;
widen_ok(x: f32) -> f64 = f64(x);
narrow_ieee(x: f64) -> f32 = f32(x);
parse_exact() -> f64 = f64("0.5");
parse_inexact() -> f64 = f64("0.1");
rat_keeps_ieee() -> rat = rat(0.1);
str_strips_ieee() -> Utf8String = Utf8String(0.1);
cmp_strips_ieee(x: f64) -> bool = (x + 0.1) < 1.0;

// Branch selector precision must NOT flow into branch result (§3.1.4).
selector_no_leak(x: f64) -> f64 = if (x + 0.1) < 1.0 { 0.5 } else { 0.25 };

// Dead-branch exclusion: dead #approx and #quantized branches must NOT contaminate live output!
dead_if_exact() -> f64 with inexact(false) = if false { approx_val(0.5) } else { 0.5 };
dead_match_exact(x: int) -> f64 with inexact(false) = match x {
    1 where false -> approx_val(0.5),
    _ -> 0.5,
};
dead_call_ok() -> f64 = need_exact(dead_if_exact());

// Live leaks into stricter boundaries -> E_PRECISION_LEAK with provenance trace.
leak_ieee_to_exact() -> f64 = need_exact(pass_through(inexact_lit()));
leak_approx_to_ieee() -> f64 = need_ieee(approx_val(0.5));
leak_quant_to_ieee(x: f32) -> f64 = need_ieee(f64(x.quantize(to: WeightInt8)));
leak_ret() -> f64 with inexact(false) = 0.1;
forbid_without(x: f64) -> f64 = without_inexact(x);

// Unconditional warnings (NEVER errors).
warn_eq() -> bool = 0.1 == 0.2;
warn_rounded_eq(x: f64) -> bool = round(x * 0.1) == 3;
warn_map_key() -> Map(f64, int) = { 0.1 -> 1 };
warn_set_key() -> Set(f64) = { 0.1 };
"#;
    let (parsed, resolved, typed, interner) = check_src(src);
    let ptab = analyze_unit_precision(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    );

    // Check inferred precision levels.
    for (name, want) in [
        ("inexact_lit", PrecisionLevel::Ieee),
        ("parse_exact", PrecisionLevel::Exact),
        ("parse_inexact", PrecisionLevel::Ieee),
        ("rat_keeps_ieee", PrecisionLevel::Ieee),
        ("str_strips_ieee", PrecisionLevel::Exact),
        ("cmp_strips_ieee", PrecisionLevel::Exact),
        ("selector_no_leak", PrecisionLevel::Exact),
        ("dead_if_exact", PrecisionLevel::Exact),
        ("dead_match_exact", PrecisionLevel::Exact),
        ("dead_call_ok", PrecisionLevel::Exact),
        ("narrow_ieee", PrecisionLevel::Ieee),
        ("widen_ok", PrecisionLevel::Exact),
    ] {
        let did = def_by_name(&parsed, &resolved, &interner, name)?;
        assert_eq!(ptab.def_level(did), &want, "precision mismatch on `{name}`");
    }

    // Verify exact error & warning counts and derivation chains.
    assert!(ptab.has_errors());
    let leak_diags: Vec<_> = ptab
        .diagnostics
        .iter()
        .filter(|d| d.code.as_str() == E_PRECISION_LEAK)
        .collect();
    assert_eq!(
        leak_diags.len(),
        4,
        "expected 4 precision leaks, got: {leak_diags:?}"
    );
    for d in &leak_diags {
        assert_eq!(d.severity, Severity::Error);
        assert!(
            !d.derivation.is_empty(),
            "leak diag must trace origin chain: {d:?}"
        );
        assert!(!d.repairs.is_empty());
    }
    assert!(
        ptab.diagnostics
            .iter()
            .any(|d| d.code.as_str() == E_PRECISION_NON_REMOVABLE)
    );

    let eq_warns = ptab
        .diagnostics
        .iter()
        .filter(|d| d.code.as_str() == W_INEXACT_EQ && d.severity == Severity::Warning)
        .count();
    let rnd_warns = ptab
        .diagnostics
        .iter()
        .filter(|d| d.code.as_str() == W_INEXACT_ROUNDED_EQ && d.severity == Severity::Warning)
        .count();
    let key_warns = ptab
        .diagnostics
        .iter()
        .filter(|d| d.code.as_str() == W_INEXACT_MAP_KEY && d.severity == Severity::Warning)
        .count();
    assert_eq!(eq_warns, 1);
    assert_eq!(rnd_warns, 1);
    assert_eq!(key_warns, 2);

    // Warnings-only module must NOT set `has_errors()`.
    let warn_only_src = r#"
w1() -> bool = 0.1 == 0.2;
w2(x: f64) -> bool = round(x * 0.1) == 1;
w3() -> Map(f64, int) = { 0.1 -> 7 };
"#;
    let (p2, r2, t2, i2) = check_src(warn_only_src);
    let tab2 = analyze_unit_precision(&p2.arena, &p2.top_decls, &r2, &t2, &i2);
    assert!(!tab2.has_errors());
    assert_eq!(tab2.warning_count, 3);

    // Custom FastHashSet<ExprId> DeadBranchOracle test (mirrors specialized CompileDag pruning).
    let spec_src = "f(c: bool) -> f64 with inexact(false) = if c { 0.1 } else { 0.5 };";
    let (p3, r3, t3, i3) = check_src(spec_src);
    let unpruned = analyze_unit_precision_with_dead(&p3.arena, &p3.top_decls, &r3, &t3, &i3, &());
    assert!(unpruned.has_errors());
    let mut custom_dead: FastHashSet<ExprId> = FastHashSet::default();
    for idx in 0..p3.arena.expr_count() {
        let eid = ExprId(idx as u32);
        if let Some(Expr::If { then_branch, .. }) = p3.arena.expr(eid) {
            custom_dead.insert(*then_branch);
        }
    }
    let pruned =
        analyze_unit_precision_with_dead(&p3.arena, &p3.top_decls, &r3, &t3, &i3, &custom_dead);
    assert!(
        !pruned.has_errors(),
        "custom pruned branch must not leak: {:?}",
        pruned.diagnostics
    );
    Ok(())
}

#[test]
fn fixed_overflow_verification_and_witnesses_via_zed_domains() -> TestRes {
    let q1_15 = FixedSpec::signed(1, 15)?; // [-1, 1 - 2^-15]
    let q3_13 = FixedSpec::signed(3, 13)?; // [-4, 4 - 2^-13]
    let uq2_6 = FixedSpec::unsigned(2, 6)?; // [0, 4 - 2^-6]

    // Convert zed-domains Interval and FloatDomain cleanly.
    let int_b = int_interval_to_fixed_bounds(&Interval::from_i64(-2, 1)).ok_or("int bounds")?;
    assert_eq!(int_b, (rat(-2, 1)?, rat(1, 1)?));
    assert!(int_interval_to_fixed_bounds(&Interval::top()).is_none());

    let f64_fd = FloatDomain::F64(FloatInterval64::closed(
        CanonF64::new(-0.5),
        CanonF64::new(0.25),
        false,
    ));
    let f64_b = float_domain_to_fixed_bounds(f64_fd).ok_or("f64 bounds")?;
    assert_eq!(f64_b, (rat(-1, 2)?, rat(1, 4)?));
    let nan_fd = FloatDomain::F32(FloatInterval32::closed(
        CanonF32::new(0.0),
        CanonF32::new(1.0),
        true,
    ));
    assert!(float_domain_to_fixed_bounds(nan_fd).is_none());

    // Valid non-overflowing DAG: a * b + c with small inputs fitting in Q1.15.
    let ok_dag = vec![
        FixedExpr::Input {
            name: "a".to_owned(),
            lo: rat(-1, 2)?,
            hi: rat(1, 2)?,
            spec: Some(q1_15),
        },
        FixedExpr::Input {
            name: "b".to_owned(),
            lo: rat(-1, 2)?,
            hi: rat(1, 2)?,
            spec: Some(q1_15),
        },
        FixedExpr::Mul(0, 1), // [-0.25, 0.25], widening frac = 30
        FixedExpr::Rescale { src: 2, dst: q1_15 },
        FixedExpr::Const(rat(1, 4)?),
        FixedExpr::Add(3, 4),
        FixedExpr::Abs(5),
        FixedExpr::Neg(6),
        FixedExpr::Min(7, 4),
        FixedExpr::Max(8, 0),
    ];
    let ok = check_fixed_overflow(&ok_dag, q1_15, Span::synthetic())
        .map_err(|d| format!("unexpected overflow: {d:?}"))?;
    assert_eq!(ok.required_int_bits, 1);
    assert!(ok.peak_accum_bits >= 30);

    // Overflowing DAG: x + y with x, y in [-1, 0.75] exceeds Q1.15 -> E_FIXED_OVERFLOW + witness!
    let bad_dag = vec![
        FixedExpr::Input {
            name: "x".to_owned(),
            lo: rat(-1, 1)?,
            hi: rat(3, 4)?,
            spec: Some(q1_15),
        },
        FixedExpr::Input {
            name: "y".to_owned(),
            lo: rat(-1, 1)?,
            hi: rat(3, 4)?,
            spec: Some(q1_15),
        },
        FixedExpr::Add(0, 1), // [-2, 1.5] requires intBits >= 3!
    ];
    let err = check_fixed_overflow(&bad_dag, q1_15, Span::synthetic())
        .err()
        .ok_or("expected overflow")?;
    assert_eq!(err.code.as_str(), E_FIXED_OVERFLOW);
    assert!(err.notes.iter().any(|n| n.contains("overflow witness")));
    assert!(!err.repairs.is_empty());
    // Widening to Q3.13 succeeds!
    assert!(check_fixed_overflow(&bad_dag, q3_13, Span::synthetic()).is_ok());

    // Unsigned UFixed rejects negative sub result.
    assert_eq!(
        derive_required_int_bits(&rat(-1, 1)?, &rat(1, 1)?, 6, false),
        None
    );
    let sub_dag = vec![
        FixedExpr::Input {
            name: "u".to_owned(),
            lo: Rat::zero(),
            hi: rat(1, 1)?,
            spec: Some(uq2_6),
        },
        FixedExpr::Const(rat(2, 1)?),
        FixedExpr::Sub(0, 1),
    ];
    let u_err = check_fixed_overflow(&sub_dag, uq2_6, Span::synthetic())
        .err()
        .ok_or("expected unsigned overflow")?;
    assert_eq!(u_err.code.as_str(), E_FIXED_OVERFLOW);
    Ok(())
}

#[test]
fn quant_storage_only_cdna3_non_aliasing_and_stochastic_seed_guards() -> TestRes {
    let mk = |elem: QuantElem| -> Result<QuantSpec, Box<dyn Error>> {
        Ok(QuantSpec::new(
            elem,
            QuantScale::None,
            QuantRounding::NearestEven,
        )?)
    };

    // Every storageOnly carrier MUST fail direct scalar arithmetic with 3 repairs (f32, f16, matmul).
    for elem in [
        QuantElem::I1,
        QuantElem::T1_58,
        QuantElem::I2,
        QuantElem::U2,
        QuantElem::I4,
        QuantElem::U4,
        QuantElem::Fp4E2M1,
        QuantElem::Fp6E2M3,
        QuantElem::Fp6E3M2,
        QuantElem::E8M0,
    ] {
        let spec = mk(elem)?;
        for op in [
            QuantArithOp::Add,
            QuantArithOp::Sub,
            QuantArithOp::Mul,
            QuantArithOp::Div,
            QuantArithOp::Pow,
            QuantArithOp::Neg,
        ] {
            let rhs = (op != QuantArithOp::Neg).then_some(spec);
            let err = check_quant_scalar_op(op, spec, rhs, Span::synthetic())
                .err()
                .ok_or_else(|| format!("expected storageOnly error for {elem} {op:?}"))?;
            assert_eq!(err.code.as_str(), E_QUANT_STORAGE_ONLY);
            assert_eq!(err.repairs.len(), 3);
        }
        // Explicit dequantization is allowed and returns PrecisionLevel::Quantized.
        assert_eq!(
            check_quant_dequant(spec, "f32", Span::synthetic()).map_err(|d| d.headline)?,
            PrecisionLevel::Quantized
        );
        // Fused matmul is allowed for all sub-byte carriers EXCEPT scale-only #e8m0!
        let mm = check_quant_fused_matmul(spec, spec, Span::synthetic());
        if elem == QuantElem::E8M0 {
            assert_eq!(
                mm.err().map(|d| d.code.as_str()),
                Some(E_QUANT_STORAGE_ONLY)
            );
        } else {
            assert_eq!(mm.map_err(|d| d.headline)?, PrecisionLevel::Quantized);
        }
    }

    // Compute-capable carriers allow scalar ops when carriers match, returning #quantized.
    for elem in [
        QuantElem::I8,
        QuantElem::U8,
        QuantElem::Fp8E4M3,
        QuantElem::Fp8E5M2,
        QuantElem::Fp8E4M3Fnuz,
        QuantElem::Fp8E5M2Fnuz,
        QuantElem::Fp8E3M4,
    ] {
        let s = mk(elem)?;
        let lvl = check_quant_scalar_op(QuantArithOp::Add, s, Some(s), Span::synthetic())
            .map_err(|d| d.headline)?;
        assert_eq!(lvl, PrecisionLevel::Quantized);
    }

    // CDNA3 #fp8_*fnuz NEVER aliases standard #fp8_e4m3 / #fp8_e5m2!
    let e4m3 = mk(QuantElem::Fp8E4M3)?;
    let e4m3_fnuz = mk(QuantElem::Fp8E4M3Fnuz)?;
    let e5m2 = mk(QuantElem::Fp8E5M2)?;
    let e5m2_fnuz = mk(QuantElem::Fp8E5M2Fnuz)?;
    for (a, b) in [(e4m3, e4m3_fnuz), (e5m2, e5m2_fnuz), (e4m3_fnuz, e5m2_fnuz)] {
        let d_op = check_quant_scalar_op(QuantArithOp::Add, a, Some(b), Span::synthetic())
            .err()
            .ok_or("expected CDNA3 non-aliasing error")?;
        assert_eq!(d_op.code.as_str(), E_QUANT_FORMAT_MISMATCH);
        assert!(d_op.notes.iter().any(|n| n.contains("CDNA3")));
        let d_call = check_quant_assign_or_call_compat(a, b, Span::synthetic())
            .err()
            .ok_or("expected assign non-aliasing error")?;
        assert_eq!(d_call.code.as_str(), E_QUANT_FORMAT_MISMATCH);
        let d_mm = check_quant_fused_matmul(a, b, Span::synthetic())
            .err()
            .ok_or("expected matmul non-aliasing error")?;
        assert_eq!(d_mm.code.as_str(), E_QUANT_FORMAT_MISMATCH);
    }

    // Stochastic rounding seed check & error mapping.
    assert!(check_stochastic_rounding_seed(true, Span::synthetic()).is_ok());
    let no_seed = check_stochastic_rounding_seed(false, Span::synthetic())
        .err()
        .ok_or("expected missing seed error")?;
    assert_eq!(no_seed.code.as_str(), E_QUANT_STOCHASTIC_SEED_REQUIRED);
    let bf8_diag = quant_type_error_to_diag(
        &QuantTypeError::AmbiguousFormatAlias {
            alias: "bf8".to_owned(),
            canonical: "fp8_e5m2",
        },
        Span::synthetic(),
    );
    assert_eq!(bf8_diag.code.as_str(), E_QUANT_INVALID_SPEC);
    assert!(!bf8_diag.repairs.is_empty());
    Ok(())
}

#[test]
fn ast_end_to_end_fixed_quant_checking_and_dead_branch_exclusion() -> TestRes {
    let src = r#"
type AudioSample = Fixed(intBits: 1, fracBits: 15);
type Accum32 = Fixed(intBits: 9, fracBits: 23);
type BlockMxFp4 = Quant(elem: #fp4_e2m1, scale: #mx(block: 32, dtype: #e8m0));
type BlockNvFp4 = Quant(elem: #fp4_e2m1, scale: #nvfp4(block: 16, dtype: #fp8_e4m3, outer: f32));
type WeightInt4 = Quant(elem: #i4, scale: #group(size: 128, dtype: f16, zeroPoint: #symmetric));
type WeightInt8 = Quant(elem: #i8, scale: #perChannel(axis: 0, dtype: f32));
type WeightBitNet = Quant(elem: #t1_58, scale: #perTensor(dtype: f32));
type Fp8Std = Quant(elem: #fp8_e4m3);
type Fp8Cdna3 = Quant(elem: #fp8_e4m3fnuz);
type BadBf8 = Quant(elem: #bf8);

// Valid Fixed widening: Q1.15 * Q1.15 fits in Q9.23 (max 1.0 < 256.0).
ok_fixed(a: AudioSample, b: AudioSample) -> Accum32 = a * b;
// Overflowing Fixed: Q1.15 + Q1.15 = [-2, 2) overflows Q1.15!
bad_fixed(a: AudioSample, b: AudioSample) -> AudioSample = a + b;

// Valid dequant and fused matmul on storageOnly carriers.
ok_dequant(a: BlockMxFp4, b: BlockMxFp4) -> f32 = f32(a) + f32(b);
ok_matmul(a: [BlockMxFp4], b: [BlockMxFp4]) -> f32 = a.matmul(b);
ok_fp8_math(a: Fp8Std, b: Fp8Std) -> Fp8Std = a + b;
ok_stochastic(w: [f32], seed: u64) -> BlockNvFp4 = w.quantize(to: BlockNvFp4, rounding: #stochastic(seed: seed));

// Dead-branch exclusion: storageOnly op inside `if false` is excluded!
dead_storage_only(a: BlockMxFp4, b: BlockMxFp4) -> f32 = if false { a + b } else { f32(a) };

// Rejected sites:
bad_storage_add(a: BlockMxFp4, b: BlockMxFp4) -> BlockMxFp4 = a + b;
bad_cdna3_mix(a: Fp8Std, b: Fp8Cdna3) -> Fp8Std = a + b;
bad_stochastic_noseed(w: [f32]) -> BlockNvFp4 = w.quantize(to: BlockNvFp4, rounding: #stochastic);
"#;
    let (parsed, resolved, typed, mut interner) = check_src(src);
    let rep = check_unit_fixed_quant(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    );

    assert!(rep.has_errors());
    assert!(rep.fixed_alias(interner.intern("AudioSample")).is_some());
    assert!(rep.quant_alias(interner.intern("BlockMxFp4")).is_some());
    assert!(rep.quant_alias(interner.intern("BlockNvFp4")).is_some());
    assert!(rep.quant_alias(interner.intern("WeightInt4")).is_some());
    assert!(rep.quant_alias(interner.intern("WeightInt8")).is_some());
    assert!(rep.quant_alias(interner.intern("WeightBitNet")).is_some());

    let codes: Vec<&str> = rep.diagnostics.iter().map(|d| d.code.as_str()).collect();
    assert_eq!(
        codes.iter().filter(|&&c| c == E_QUANT_INVALID_SPEC).count(),
        1,
        "codes: {codes:?}"
    );
    assert_eq!(
        codes.iter().filter(|&&c| c == E_FIXED_OVERFLOW).count(),
        1,
        "codes: {codes:?}"
    );
    assert_eq!(
        codes.iter().filter(|&&c| c == E_QUANT_STORAGE_ONLY).count(),
        1,
        "codes: {codes:?}"
    );
    assert_eq!(
        codes
            .iter()
            .filter(|&&c| c == E_QUANT_FORMAT_MISMATCH)
            .count(),
        1,
        "codes: {codes:?}"
    );
    assert_eq!(
        codes
            .iter()
            .filter(|&&c| c == E_QUANT_STOCHASTIC_SEED_REQUIRED)
            .count(),
        1,
        "codes: {codes:?}"
    );

    // Verify `check_unit_fixed_quant_with_dead` with empty oracle catches the branch in `dead_storage_only`.
    let unpruned = check_unit_fixed_quant_with_dead(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
        &(),
    );
    let unpruned_so = unpruned
        .diagnostics
        .iter()
        .filter(|d| d.code.as_str() == E_QUANT_STORAGE_ONLY)
        .count();
    assert_eq!(unpruned_so, 2);
    Ok(())
}

#[test]
fn precision_and_quant_edge_coverage_matrix() -> TestRes {
    // 1. Recursive SCC, blocks, shadowing, Unary/Is/Else/WithFacet/Annotated/Index/Display/Tuple/Array,
    // exact float proofs (Sterbenz, pow2 mul/div, int-range), and all rounding/cast/method paths.
    let src = r#"
TOP_INEXACT = 0.1;
rec_a(n: int, x: f64) -> f64 = if n == 0 { x + 0.1 } else { rec_b(n - 1, x) };
rec_b(n: int, x: f64) -> f64 = rec_a(n, x);

sterbenz_ok(a: f64[1.0..=1.5], b: f64[1.0..=1.5]) -> f64 = a - b;
pow2_mul_r(a: f64[1.0..=4.0]) -> f64 = a * 2.0;
pow2_mul_l(a: f64[1.0..=4.0]) -> f64 = 4.0 * a;
pow2_div_r(a: f64[1.0..=4.0]) -> f64 = a / 2.0;
int_add_f(a: int[0..=10], b: int[0..=10]) -> f64 = f64(a) + f64(b);

facets_and_ops(
    p_ieee: f64 with inexact(),
    p_exact: f64 with precision(#exact),
    p_approx: f64 with precision(#approx(relErr: 1e-2, absErr: 1e-3)),
    p_quant: Quant(elem: #fp8_e4m3)
) -> f64 {
    local x: f64 with inexact(false) = 0.1;
    local y = (0.5 with inexact(true));
    local z = (@approx(absErr: 1e-4) (y + 1.0));
    local m = {};
    local _k = m[0.1];
    local _ins = m.insert(0.1, 1);
    local _b = (x is f64) && false;
    local _t = (p_ieee, p_exact, p_approx, p_quant.dequant());
    local _a = [abs(-y), sqrt(y), f16(0.25r), bf16(0.5), int(0.5), dequant(p_quant), quantize(y)];
    local _w = without_precision(y);
    local _e = (1 div 1) else #divByZero -> 0.5;
    _e;
    z
}
"#;
    let (parsed, resolved, typed, interner) = check_src(src);
    let ptab = analyze_unit_precision_with_dead(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
        &typed,
    );
    assert!(ptab.has_errors());
    assert!(ptab.warning_count >= 2);
    assert_eq!(
        ptab.def_level(def_by_name(&parsed, &resolved, &interner, "rec_a")?),
        &PrecisionLevel::Ieee
    );
    assert_eq!(
        ptab.def_level(def_by_name(&parsed, &resolved, &interner, "sterbenz_ok")?),
        &PrecisionLevel::Exact
    );
    assert_eq!(
        ptab.def_level(def_by_name(&parsed, &resolved, &interner, "pow2_mul_r")?),
        &PrecisionLevel::Exact
    );
    assert_eq!(
        ptab.def_level(def_by_name(&parsed, &resolved, &interner, "pow2_mul_l")?),
        &PrecisionLevel::Exact
    );
    assert_eq!(
        ptab.def_level(def_by_name(&parsed, &resolved, &interner, "pow2_div_r")?),
        &PrecisionLevel::Exact
    );
    let fa_def = def_by_name(&parsed, &resolved, &interner, "facets_and_ops")?;
    assert!(ptab.def_summary(fa_def).is_some());
    assert_eq!(ptab.expr_level(ExprId(u32::MAX)), &PrecisionLevel::Exact);

    // 2. Quant AST & parser edge cases: positional Fixed/UFixed, all rounding atoms,
    // scale mismatches, user-call CDNA3 mismatch, return mismatch, unary neg on storageOnly,
    // Fixed from int/rat/float bounds, and invalid spec errors.
    let qsrc = r#"
type UQ = UFixed(4, 4);
type PosF = Fixed(2, 6);
type QNone = Quant(#fp8_e4m3, #none, #nearestEven);
type QAway = Quant(elem: #fp8_e5m2, scale: #perTensor(f32, #asymmetric), rounding: #nearestAway);
type QZero = Quant(elem: #i8, scale: #perChannel(0, f32, #asymmetric), rounding: #toZero);
type QSeedConst = Quant(elem: #i4, scale: #group(64, f16, #asymmetric), rounding: #stochastic(seed: 7));
type QSeedDyn = Quant(elem: #fp4_e2m1, scale: #mx(32, #e8m0), rounding: #stochastic(seed: s));
type QNvPos = Quant(#fp4_e2m1, #nvfp4(16, #fp8_e4m3, f32), #nearestEven);
type QFnuz = Quant(elem: #fp8_e4m3fnuz);
type QBadRound = Quant(elem: #i8, rounding: #stochastic);
type QBadScale = Quant(elem: #i8, scale: #unknown(1));
type QBadElem = Quant(elem: f32);
type QBadFixed = Fixed(intBits: 0, fracBits: 8);

take_std(x: QNone) -> QNone = x;
ret_mismatch(x: QFnuz) -> QNone = x;
call_mismatch(x: QFnuz) -> QNone = take_std(x);
unary_so(x: QSeedConst) -> QSeedConst = -x;
block_ops(a: QSeedConst, b: QSeedConst, w: [f32]) -> f32 {
    local x = a;
    local _d = x.dequant();
    local _m = matmul(a, b);
    local _p = a.dot(b);
    local _q = w.quantize(to: QSeedConst, rounding: #stochastic());
    f16(x);
    f32(b)
}
fixed_from_int(a: int[0..=1]) -> PosF = -a + 1r;
"#;
    let (p2, r2, t2, i2) = check_src(qsrc);
    let qrep = check_unit_fixed_quant(&p2.arena, &p2.top_decls, &r2, &t2, &i2);
    assert!(qrep.has_errors());
    assert!(
        qrep.diagnostics
            .iter()
            .any(|d| d.code.as_str() == E_QUANT_STORAGE_ONLY)
    );
    assert!(
        qrep.diagnostics
            .iter()
            .any(|d| d.code.as_str() == E_QUANT_FORMAT_MISMATCH)
    );
    assert!(
        qrep.diagnostics
            .iter()
            .any(|d| d.code.as_str() == E_QUANT_INVALID_SPEC)
    );
    assert!(
        qrep.diagnostics
            .iter()
            .filter(|d| d.code.as_str() == E_QUANT_STOCHASTIC_SEED_REQUIRED)
            .count()
            >= 2
    );

    // 3. Direct guard/fixed_check edge branches.
    let e4m3_none = QuantSpec::new(
        QuantElem::Fp8E4M3,
        QuantScale::None,
        QuantRounding::NearestEven,
    )?;
    let e4m3_mx = QuantSpec::new(
        QuantElem::Fp8E4M3,
        QuantScale::Mx {
            block_size: 32,
            scale_type: zed_types::quant::ScaleCarrier::E8M0,
        },
        QuantRounding::NearestEven,
    )?;
    assert_eq!(
        check_quant_assign_or_call_compat(e4m3_none, e4m3_mx, Span::synthetic())
            .err()
            .map(|d| d.code.as_str()),
        Some(E_QUANT_FORMAT_MISMATCH)
    );
    assert_eq!(
        check_quant_dequant(e4m3_none, "i32", Span::synthetic())
            .err()
            .map(|d| d.code.as_str()),
        Some(E_QUANT_INVALID_SPEC)
    );
    let empty_ok = check_fixed_overflow(&[], FixedSpec::signed(4, 4)?, Span::synthetic())
        .map_err(|d| d.headline)?;
    assert_eq!(empty_ok.out_lo, Rat::zero());
    assert_eq!(
        quant_type_error_to_diag(
            &QuantTypeError::FixedValueOverflow {
                value: "99".to_owned(),
                spec: "Fixed(1, 15)".to_owned(),
            },
            Span::synthetic()
        )
        .code
        .as_str(),
        E_FIXED_OVERFLOW
    );
    assert_eq!(
        quant_type_error_to_diag(&QuantTypeError::MissingStochasticSeed, Span::synthetic())
            .code
            .as_str(),
        E_QUANT_STOCHASTIC_SEED_REQUIRED
    );
    Ok(())
}
