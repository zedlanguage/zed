//! `#1077` regressions for `PB22` W4 (`quant`):
//! `NEW-P0-1` (fail-closed `E_FIXED_UNVERIFIED` + Fixed-returning helper lowering),
//! `NEW-P0-2` (`Stmt::Decl` local functions & annotated binds), `NEW-P1-1` (local shadowing),
//! `P1-3` (`IntDiv`/`Mod`, scalar builtin calls, inline `quantize(to: Quant(...))`),
//! and `P1-4` (spec-less `Input` / large `Const` peak accumulator width).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::quant::{
    E_FIXED_OVERFLOW, E_FIXED_UNVERIFIED, E_QUANT_FORMAT_MISMATCH, E_QUANT_INVALID_SPEC,
    E_QUANT_STOCHASTIC_SEED_REQUIRED, E_QUANT_STORAGE_ONLY, FixedExpr, QuantArithOp,
    check_fixed_overflow, check_quant_scalar_op, check_unit_fixed_quant,
};
use zed_check::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::{FileId, Span};
use zed_syntax::parse_module;
use zed_types::quant::{FixedSpec, QuantElem, QuantRounding, QuantScale, QuantSpec};

type TestRes = Result<(), Box<dyn Error>>;

fn run_quant(src: &str) -> Result<zed_check::quant::QuantCheckReport, Box<dyn Error>> {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    if !parsed.errors.is_empty() {
        return Err(format!("parse errors: {:?}", parsed.errors).into());
    }
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        None,
        CheckConfig::default(),
    );
    Ok(check_unit_fixed_quant(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    ))
}

use zed_resolve::resolve_unit;

#[test]
fn b22_new_p0_1_unlowerable_fixed_emits_error_and_fixed_helper_lowers() -> TestRes {
    let src = r#"
type Q1_7 = Fixed(intBits: 1, fracBits: 7);
type Q2_7 = Fixed(intBits: 2, fracBits: 7);
helper(a: Q1_7) -> Q1_7 = a;
ok_sum(a: Q1_7, b: Q1_7) -> Q2_7 = helper(a) + b;
bad_sum(a: Q1_7, b: Q1_7) -> Q1_7 = helper(a) + b;
unverifiable_div(a: Q1_7, b: Q1_7) -> Q1_7 = a / b;
unverifiable_call(a: Q1_7) -> Q1_7 = unknown_ext(a);
"#;
    let rep = run_quant(src)?;
    let unv = rep
        .diagnostics
        .iter()
        .filter(|d| d.code.as_str() == E_FIXED_UNVERIFIED)
        .count();
    let ovf = rep
        .diagnostics
        .iter()
        .filter(|d| d.code.as_str() == E_FIXED_OVERFLOW)
        .count();
    assert_eq!(
        unv, 2,
        "expected 2 E_FIXED_UNVERIFIED for div and unknown call: {:?}",
        rep.diagnostics
    );
    assert_eq!(
        ovf, 1,
        "expected 1 E_FIXED_OVERFLOW for `bad_sum` (helper(a) + b into Q1_7): {:?}",
        rep.diagnostics
    );
    Ok(())
}

#[test]
fn b22_new_p0_2_and_new_p1_1_stmt_decl_and_shadowing_checked() -> TestRes {
    let src = r#"
type Q4 = Quant(elem: #fp4_e2m1);
type Q1_7 = Fixed(intBits: 1, fracBits: 7);
outer(x: Q1_7) -> int = {
    inner_bad(a: Q4, b: Q4) -> Q4 = a + b;
    @note
    local bad_fix: Q1_7 = 50.0;
    0
};
shadow_decl_bad(x: Q1_7) -> Q1_7 = {
    @note
    local x = 50.0;
    x
};
shadow_multi_bad(x: Q1_7) -> Q1_7 = {
    local x, _y = (50.0, 1.0);
    x
};
"#;
    let rep = run_quant(src)?;
    let stor = rep
        .diagnostics
        .iter()
        .filter(|d| d.code.as_str() == E_QUANT_STORAGE_ONLY)
        .count();
    let ovf = rep
        .diagnostics
        .iter()
        .filter(|d| d.code.as_str() == E_FIXED_OVERFLOW)
        .count();
    let unv = rep
        .diagnostics
        .iter()
        .filter(|d| d.code.as_str() == E_FIXED_UNVERIFIED)
        .count();
    assert!(
        stor >= 1,
        "nested local fn `inner_bad` must trigger E_QUANT_STORAGE_ONLY: {:?}",
        rep.diagnostics
    );
    assert!(
        ovf >= 2,
        "annotated local bind and decl-shadowed `x = 50.0` must trigger E_FIXED_OVERFLOW: {:?}",
        rep.diagnostics
    );
    assert!(
        unv >= 1,
        "multi-target shadowed `x` must trigger E_FIXED_UNVERIFIED instead of reading outer param: {:?}",
        rep.diagnostics
    );
    Ok(())
}

#[test]
fn b22_p1_3_storage_only_div_mod_builtins_and_inline_quantize() -> TestRes {
    // 1. Direct guard check for IntDiv and Mod.
    let fp4 = QuantSpec::new(
        QuantElem::Fp4E2M1,
        QuantScale::None,
        QuantRounding::NearestEven,
    )?;
    for op in [QuantArithOp::IntDiv, QuantArithOp::Mod] {
        assert!(!op.as_str().is_empty());
        let err = check_quant_scalar_op(op, fp4, Some(fp4), Span::synthetic())
            .err()
            .ok_or("expected storageOnly rejection")?;
        assert_eq!(err.code.as_str(), E_QUANT_STORAGE_ONLY);
    }

    // 2. AST checks for `div` (`//`), `mod` (`%`), `abs(a)`, `a.abs()`, and inline `quantize(to: Quant(...))`.
    let src = r#"
type Q4 = Quant(elem: #fp4_e2m1);
bad_ops(a: Q4, b: Q4, raw: f32) -> int = {
    local _q1 = a div b;
    local _q2 = a mod b;
    local _q3 = abs(a);
    local _q4 = a.abs();
    local q_inline = raw.quantize(to: Quant(elem: #fp4_e2m1));
    local _q5 = q_inline + q_inline;
    0
};
"#;
    let rep = run_quant(src)?;
    let stor = rep
        .diagnostics
        .iter()
        .filter(|d| d.code.as_str() == E_QUANT_STORAGE_ONLY)
        .count();
    assert_eq!(
        stor, 5,
        "expected 5 E_QUANT_STORAGE_ONLY diagnostics (div, mod, abs, .abs, inline quantize +): {:?}",
        rep.diagnostics
    );
    Ok(())
}

#[test]
fn b22_p1_4_specless_input_and_large_const_report_true_peak_accum_bits() -> TestRes {
    let target = FixedSpec::new(24, 4, true)?; // 28 total bits: fits 1_000_000 cleanly
    let big = Rat::from_int(Int::from(1_000_000));
    let zero = Rat::zero();

    // 1. Spec-less Input [0, 1_000_000] requires >= 25 bits (21 int + 4 frac), never 0.
    let nodes_in = vec![FixedExpr::Input {
        name: "big_in".to_owned(),
        lo: zero,
        hi: big.clone(),
        spec: None,
    }];
    let sum_in = check_fixed_overflow(&nodes_in, target, Span::synthetic())
        .map_err(|d| format!("unexpected err: {d:?}"))?;
    assert!(
        sum_in.peak_accum_bits >= 25,
        "spec-less Input peak_accum_bits must reflect [0, 1_000_000], got {}",
        sum_in.peak_accum_bits
    );

    // 2. Large Const(1_000_000) directly also reports true peak width >= 25 bits.
    let nodes_c = vec![FixedExpr::Const(big)];
    let sum_c = check_fixed_overflow(&nodes_c, target, Span::synthetic())
        .map_err(|d| format!("unexpected err: {d:?}"))?;
    assert!(
        sum_c.peak_accum_bits >= 25,
        "Const peak_accum_bits must reflect 1_000_000, got {}",
        sum_c.peak_accum_bits
    );
    Ok(())
}

#[test]
fn b22_quant_method_lower_inline_quantize_edges_and_stmt_decls() -> TestRes {
    let src = r#"
type Q1_7 = Fixed(intBits: 1, fracBits: 7);
type Q2_7 = Fixed(intBits: 2, fracBits: 7);
type Q4 = Quant(elem: #fp4_e2m1);

Q1_7.id_fix() -> Q1_7 = this;

method_and_binds(a: Q1_7, b: Q1_7, pair: (Q1_7, int)) -> Q2_7 = {
    local x, _ = pair;
    initial acc: Q1_7 = a.id_fix();
    initial s1, s2 = (a, b);
    @approx(relErr: 1r / 100r)
    local y: Q1_7 = min(max(abs(acc), a), b);
    @approx(relErr: 1r / 100r)
    local z1, _ = pair;
    @approx(relErr: 1r / 100r)
    0;
    local _shadow = x;
    local _s1 = s1;
    local _s2 = s2;
    local _z1 = z1;
    y + b
};

inline_quantize_edges(raw: f32, q: Q4) -> int = {
    local _ok_len = len(q);
    local _free_q = quantize(raw, to: Q4);
    local _bad_elem = raw.quantize(to: Quant(elem: #no_such_elem));
    local _bad_round = raw.quantize(to: Quant(elem: #fp4_e2m1, rounding: #stochastic));
    local _ok_round = raw.quantize(to: Quant(elem: #fp4_e2m1, rounding: #stochastic(seed: 7)));
    local _bad_spec = raw.quantize(to: Quant(elem: #i4));
    local _other_call = raw.quantize(to: foo(1));
    local _non_name = raw.quantize(to: (1 + 2)(1));
    local _lit_target = raw.quantize(to: 1);
    @approx(relErr: 1r / 100r)
    grid[i in 0..<2] = 0 with grid[-1] = 1;
    @approx(relErr: 1r / 100r)
    out[0] <- 0;
    0
};

unlowerable_fixed_edges(a: Q1_7, b: Q1_7) -> Q2_7 = {
    initial arr[0] = a;
    local _u1 = unknown_ext(a) + b;
    local _u2 = abs(unknown_ext(a));
    local _u3 = a.unknown_m();
    local _arr = arr;
    a + b
};
"#;
    let rep = run_quant(src)?;
    assert!(
        rep.checked_fixed_sites >= 2,
        "expected method_and_binds to lower and verify Fixed method call: {rep:?}"
    );
    assert!(
        !rep.diagnostics
            .iter()
            .any(|d| d.code.as_str() == E_FIXED_OVERFLOW),
        "Q1_7.id_fix() + Q1_7 fits in Q2_7: {:?}",
        rep.diagnostics
    );
    assert!(
        !rep.diagnostics.is_empty(),
        "expected invalid elem/rounding diagnostics on inline Quant(...)"
    );
    Ok(())
}

#[test]
fn b22_r2_mixed_precision_matmul_dot_and_e8m0_rejection() -> TestRes {
    let ok_src = r#"
type Q4 = Quant(elem: #fp4_e2m1);

w4a32_free_and_ufcs(w: Q4, x: f32) -> f32 = {
    local _a = matmul(w, x);
    local _b = dot(w, x);
    local _c = matmul(x, w);
    local _d = dot(x, w);
    local _e = w.matmul(x);
    local _f = w.dot(x);
    local _g = x.matmul(w);
    local _h = x.dot(w);
    x
};
"#;
    let ok_rep = run_quant(ok_src)?;
    assert!(
        ok_rep.diagnostics.is_empty(),
        "mixed-precision W4A32 matmul/dot (free and UFCS) must emit 0 errors: {:?}",
        ok_rep.diagnostics
    );

    let bad_src = r#"
type ScaleOnly = Quant(elem: #e8m0);

e8m0_matmul_bad(s: ScaleOnly, x: f32) -> f32 = {
    local _a = matmul(s, x);
    local _b = dot(x, s);
    local _c = s.matmul(x);
    local _d = x.dot(s);
    x
};
"#;
    let bad_rep = run_quant(bad_src)?;
    let storage_errs = bad_rep
        .diagnostics
        .iter()
        .filter(|d| d.code.as_str() == E_QUANT_STORAGE_ONLY)
        .count();
    assert_eq!(
        storage_errs, 4,
        "all 4 mixed-precision #e8m0 matmul/dot forms must emit E_QUANT_STORAGE_ONLY: {:?}",
        bad_rep.diagnostics
    );
    Ok(())
}

#[test]
fn b22_r2_inline_quantize_scale_and_rounding_acceptance_and_mismatch() -> TestRes {
    let ok_src = r#"
type BlockMxFp4 = Quant(elem: #fp4_e2m1, scale: #mx(block: 32, dtype: #e8m0));
type BlockNvFp4 = Quant(elem: #fp4_e2m1, scale: #nvfp4(block: 16, dtype: #fp8_e4m3, outer: f32));
type PerTen = Quant(elem: #i8, scale: #perTensor(dtype: f32, zeroPoint: #asymmetric));
type PerChan = Quant(elem: #i8, scale: #perChannel(axis: 0, dtype: f32, zeroPoint: #symmetric));
type Grouped = Quant(elem: #i4, scale: #group(size: 64, dtype: f16, zeroPoint: #symmetric));
type Unscaled = Quant(elem: #i8);

encode_mx(raw: f32) -> BlockMxFp4 =
    raw.quantize(to: Quant(elem: #fp4_e2m1, scale: #mx(block: 32, dtype: #e8m0), rounding: #nearestEven));
encode_mx_pos(raw: f32) -> BlockMxFp4 =
    raw.quantize(to: Quant(#fp4_e2m1, #mx(32, #e8m0), #nearestAway));
encode_nv_lab(raw: f32) -> BlockNvFp4 =
    raw.quantize(to: Quant(elem: #fp4_e2m1, scale: #nvfp4(block: 16, dtype: #fp8_e4m3, outer: f32), rounding: #toZero));
encode_nv_pos(raw: f32, seed: u64) -> BlockNvFp4 =
    raw.quantize(to: Quant(#fp4_e2m1, #nvfp4(16, #fp8_e4m3, f32), #stochastic(seed: seed)));
encode_pt_lab(raw: f32) -> PerTen =
    raw.quantize(to: Quant(elem: #i8, scale: #perTensor(dtype: f32, zeroPoint: #asymmetric), rounding: #stochastic(seed: 42)));
encode_pt_pos(raw: f32) -> PerTen =
    raw.quantize(to: Quant(#i8, #perTensor(f32, #asymmetric), #stochastic(7)));
encode_pc_lab(raw: f32, seed: u64) -> PerChan =
    raw.quantize(to: Quant(elem: #i8, scale: #perChannel(axis: 0, dtype: f32, zeroPoint: #symmetric), rounding: #stochastic(seed:)));
encode_pc_pos(raw: f32) -> PerChan =
    raw.quantize(to: Quant(#i8, #perChannel(0, f32, #symmetric)));
encode_grp_lab(raw: f32) -> Grouped =
    raw.quantize(to: Quant(elem: #i4, scale: #group(size: 64, dtype: f16, zeroPoint: #symmetric)));
encode_grp_pos(raw: f32) -> Grouped =
    raw.quantize(to: Quant(#i4, #group(64, f16, #symmetric)));
encode_none(raw: f32) -> Unscaled =
    raw.quantize(to: Quant(elem: #i8, scale: #none));
"#;
    let ok_rep = run_quant(ok_src)?;
    assert!(
        ok_rep.diagnostics.is_empty(),
        "valid inline Quant(elem:, scale:, rounding:) forms must pass with 0 errors: {:?}",
        ok_rep.diagnostics
    );

    let mismatch_src = r#"
type Q4 = Quant(elem: #fp4_e2m1);

mismatch_scale(raw: f32) -> Q4 =
    raw.quantize(to: Quant(elem: #fp4_e2m1, scale: #mx(block: 32, dtype: #e8m0)));
"#;
    let mis_rep = run_quant(mismatch_src)?;
    let mis_cnt = mis_rep
        .diagnostics
        .iter()
        .filter(|d| d.code.as_str() == E_QUANT_FORMAT_MISMATCH)
        .count();
    assert_eq!(
        mis_cnt, 1,
        "returning MX-scaled inline Quant into unscaled Q4 must emit E_QUANT_FORMAT_MISMATCH: {:?}",
        mis_rep.diagnostics
    );
    Ok(())
}

#[test]
fn b22_r2_inline_quantize_invalid_specs_and_missing_seeds_rejected() -> TestRes {
    let bad_src = r#"
bad_inline_specs(raw: f32) -> int = {
    local _a = raw.quantize(to: Quant(elem: #fp4_e2m1, scale: #mx(block: 16, dtype: #e8m0)));
    local _b = raw.quantize(to: Quant(elem: #e8m0, scale: #perTensor(dtype: f32)));
    local _c = raw.quantize(to: Quant(elem: #fp4_e2m1, #none, #stochastic));
    local _d = raw.quantize(to: Quant(elem: #fp4_e2m1, rounding: #stochastic()));
    local _e = raw.quantize(to: Quant(scale: #none));
    local _f = raw.quantize(to: Quant(elem: 1));
    local _g = raw.quantize(to: Quant(elem: #fp4_e2m1, bogus: 1));
    local _h = raw.quantize(to: Quant(#fp4_e2m1, #none, #toZero, 1));
    local _i = raw.quantize(to: Quant(elem:));
    local _j = raw.quantize(to: Quant(elem: #i8, scale: #bogus(1)));
    local _k = raw.quantize(to: Quant(elem: #i8, scale: foo(1)));
    local _l = raw.quantize(to: Quant(elem: #i8, scale: 1));
    local _m = raw.quantize(to: Quant(elem: #i8, scale: #perTensor()));
    local _n = raw.quantize(to: Quant(elem: #i8, scale: #perTensor(bogus: 1)));
    local _o = raw.quantize(to: Quant(elem: #fp4_e2m1, scale: #mx(outer: f32)));
    local _p = raw.quantize(to: Quant(elem: #i8, scale: #perTensor(dtype: bogus)));
    local _q = raw.quantize(to: Quant(elem: #i8, scale: #perTensor(dtype: 1)));
    local _r = raw.quantize(to: Quant(elem: #i8, scale: #perTensor(dtype: f32, zeroPoint: #bad)));
    local _s = raw.quantize(to: Quant(elem: #i8, scale: #perTensor(dtype: f32, zeroPoint: 1)));
    local _t = raw.quantize(to: Quant(elem: #fp4_e2m1, scale: #mx(block: "x")));
    local _u = raw.quantize(to: Quant(elem: #i8, scale: #perChannel(axis: 99999, dtype: f32)));
    local _v = raw.quantize(to: Quant(elem: #i8, rounding: #bogus));
    local _w = raw.quantize(to: Quant(elem: #i8, rounding: 1));
    local _x = raw.quantize(to: Quant(elem: #i8, rounding: #stochastic(bogus: 1)));
    local _y = raw.quantize(to: Quant(elem: #i8, rounding: #stochastic(seed: "x")));
    local _z = raw.quantize(to: Quant(elem: #i8, rounding: #stochastic(seed: 999999999999999999999999999)));
    local _aa = raw.quantize(to: Quant(elem: #i8, scale: #perTensor(dtype:)));
    local _ab = raw.quantize(to: Quant(elem: #fp4_e2m1, scale: #mx(block:)));
    local _ac = raw.quantize(to: Quant(elem: #i4, scale: #group(size: "x", dtype: f16)));
    local _ad = raw.quantize(to: Quant(elem: #fp4_e2m1, scale: #nvfp4(block: 16, outer: bogus)));
    0
};
"#;
    let rep = run_quant(bad_src)?;
    let seed_errs = rep
        .diagnostics
        .iter()
        .filter(|d| d.code.as_str() == E_QUANT_STOCHASTIC_SEED_REQUIRED)
        .count();
    let spec_errs = rep
        .diagnostics
        .iter()
        .filter(|d| d.code.as_str() == E_QUANT_INVALID_SPEC)
        .count();
    assert_eq!(
        seed_errs, 2,
        "positional #stochastic and empty #stochastic() must emit 2 seed errors: {:?}",
        rep.diagnostics
    );
    assert_eq!(
        spec_errs, 28,
        "all 28 invalid inline Quant(...) specs must emit E_QUANT_INVALID_SPEC: {:?}",
        rep.diagnostics
    );
    Ok(())
}
