//! Regression suite covering all 8 soundness defects (P0-1 through P0-8) across
//! `zed-check::inexact` (`R6-01b/inexact-lat`) and `zed-check::quant` (`R6-01b/fixed-quant`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::inexact::{
    E_PRECISION_LEAK, PrecisionLevel, W_INEXACT_EQ, W_INEXACT_MAP_KEY, analyze_unit_precision,
};
use zed_check::quant::{
    E_FIXED_OVERFLOW, E_QUANT_FORMAT_MISMATCH, E_QUANT_INVALID_SPEC,
    E_QUANT_STOCHASTIC_SEED_REQUIRED, E_QUANT_STORAGE_ONLY, FixedExpr, check_fixed_overflow,
    check_quant_fused_matmul, check_unit_fixed_quant,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_resolve::DefId;
use zed_span::{FileId, Span};
use zed_syntax::ast::{Decl, Expr, ExprId};
use zed_types::quant::{
    FixedSpec, QuantElem, QuantRounding, QuantScale, QuantSpec, ScaleCarrier, ZeroPointMode,
};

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

fn count_code(diags: &[zed_diag::DiagDoc], code: &str) -> usize {
    diags.iter().filter(|d| d.code.as_str() == code).count()
}

#[test]
fn p0_1_overloads_ufcs_infix_and_method_this() -> TestRes {
    let p_src = r#"
strict(x: f64 with inexact(false)) -> f64 = x;
strict(x: int) -> int = x;
need_exact(x: f64 with inexact(false)) -> f64 = x;
need_ieee(x: f64 with precision(#ieee)) -> f64 = x;
strict_bin(a: f64 with inexact(false), b: f64) -> f64 = b;

@approx(relErr: 1e-3)
approx_val(x: f64) -> f64 = x + 0.5;

type QWeight = Quant(elem: #i8);
QWeight.leak_this() -> f64 = need_ieee(f64(this));

// Overloaded call, UFCS call, UFCS return precision, InfixCall -> all 4 leak!
bad_overload() -> f64 = strict(0.1);
ok_overload_int() -> int = strict(1);
bad_ufcs_arg() -> f64 = (0.1).need_exact();
bad_ufcs_ret() -> f64 = need_ieee((0.5).approx_val());
bad_infix() -> f64 = 0.1 ~strict_bin~ 0.5;
"#;
    let (p, r, t, i) = check_src(p_src);
    let ptab = analyze_unit_precision(&p.arena, &p.top_decls, &r, &t, &i);
    assert_eq!(
        count_code(&ptab.diagnostics, E_PRECISION_LEAK),
        5,
        "expected 5 leaks (overload, ufcs arg, ufcs ret, infix, method this): {:?}",
        ptab.diagnostics
    );

    let q_src = r#"
type QNone = Quant(elem: #fp8_e4m3);
type QFnuz = Quant(elem: #fp8_e4m3fnuz);

take_std(x: QNone) -> QNone = x;
take_std(x: int) -> int = x;
mix_std(a: QNone, b: QNone) -> QNone = a;
QFnuz.bad_ret() -> QNone = this;

bad_ovl(x: QFnuz) -> QNone = take_std(x);
bad_ufcs(x: QFnuz) -> QNone = x.take_std();
bad_infix(a: QFnuz, b: QNone) -> QNone = a ~mix_std~ b;
"#;
    let (pq, rq, tq, iq) = check_src(q_src);
    let qrep = check_unit_fixed_quant(&pq.arena, &pq.top_decls, &rq, &tq, &iq);
    assert_eq!(
        count_code(&qrep.diagnostics, E_QUANT_FORMAT_MISMATCH),
        4,
        "expected 4 format mismatches (method this ret, overload, ufcs, infix): {:?}",
        qrep.diagnostics
    );
    Ok(())
}

#[test]
fn p0_2_punned_and_reordered_labeled_arguments() -> TestRes {
    let p_src = r#"
need_exact(x: f64 with inexact(false)) -> f64 = x;
pair_fn(strict: f64 with inexact(false), loose: f64) -> f64 = loose;

bad_pun() -> f64 {
    local x = 0.1;
    need_exact(x:)
}
bad_reordered() -> f64 = pair_fn(loose: 0.5, strict: 0.1);
ok_reordered() -> f64 = pair_fn(loose: 0.1, strict: 0.5);
"#;
    let (p, r, t, i) = check_src(p_src);
    let ptab = analyze_unit_precision(&p.arena, &p.top_decls, &r, &t, &i);
    assert_eq!(
        count_code(&ptab.diagnostics, E_PRECISION_LEAK),
        2,
        "expected 2 leaks (punned + reordered): {:?}",
        ptab.diagnostics
    );

    let q_src = r#"
type QNone = Quant(elem: #fp8_e4m3);
type QFnuz = Quant(elem: #fp8_e4m3fnuz);
type BlockNvFp4 = Quant(elem: #fp4_e2m1, scale: #nvfp4(block: 16, dtype: #fp8_e4m3, outer: f32));

take_std(x: QNone) -> QNone = x;
q_pair(a: QNone, b: QFnuz) -> QNone = a;

bad_q_pun(x: QFnuz) -> QNone = take_std(x:);
bad_q_reordered(s: QNone, f: QFnuz) -> QNone = q_pair(b: s, a: f);
ok_q_reordered(s: QNone, f: QFnuz) -> QNone = q_pair(b: f, a: s);
ok_punned_seed(w: [f32]) -> BlockNvFp4 {
    local seed = 7;
    w.quantize(to: BlockNvFp4, rounding: #stochastic(seed:))
}
"#;
    let (pq, rq, tq, iq) = check_src(q_src);
    let qrep = check_unit_fixed_quant(&pq.arena, &pq.top_decls, &rq, &tq, &iq);
    assert_eq!(
        count_code(&qrep.diagnostics, E_QUANT_STOCHASTIC_SEED_REQUIRED),
        0,
        "punned #stochastic(seed:) must pass: {:?}",
        qrep.diagnostics
    );
    assert_eq!(
        count_code(&qrep.diagnostics, E_QUANT_FORMAT_MISMATCH),
        3,
        "expected 3 mismatches (bad_q_pun + 2 swapped args in bad_q_reordered): {:?}",
        qrep.diagnostics
    );
    Ok(())
}

#[test]
fn p0_3_inexact_true_is_lower_bound_never_upper_cap() -> TestRes {
    let src = r#"
@approx(relErr: 1e-3)
approx_val(x: f64) -> f64 = x + 0.5;

need_exact(x: f64 with inexact(false)) -> f64 = x;
accept_inexact(x: f64 with inexact(true)) -> f64 = x;
ok_pass_approx() -> f64 = accept_inexact(approx_val(0.5));
ok_ret_inexact() -> f64 with inexact() = approx_val(0.5);
still_leaks_to_exact(x: f64 with inexact(true)) -> f64 = need_exact(x);
"#;
    let (p, r, t, i) = check_src(src);
    let ptab = analyze_unit_precision(&p.arena, &p.top_decls, &r, &t, &i);
    assert_eq!(
        count_code(&ptab.diagnostics, E_PRECISION_LEAK),
        1,
        "only `still_leaks_to_exact` may fail; `inexact(true)`/`inexact()` must accept #approx: {:?}",
        ptab.diagnostics
    );
    Ok(())
}

#[test]
fn p0_4_cyclic_scc_worklist_converges_long_cycles_and_param_prop() -> TestRes {
    let src = r#"
need_exact(x: f64 with inexact(false)) -> f64 = x;

// 6-cycle: f0 -> f1 -> f2 -> f3 -> f4 -> f5 -> f0 where f5 returns 0.1.
f0(n: int) -> f64 = if n <= 0 { 0.5 } else { f1(n - 1) };
f1(n: int) -> f64 = f2(n);
f2(n: int) -> f64 = f3(n);
f3(n: int) -> f64 = f4(n);
f4(n: int) -> f64 = f5(n);
f5(n: int) -> f64 = if n == 0 { 0.1 } else { f0(n - 1) };
leak_cycle6() -> f64 = need_exact(f0(6));

// 3-cycle propagating param `x`: g0 -> g1 -> g2 -> g0.
g0(c: bool, x: f64) -> f64 = g1(c, x);
g1(c: bool, x: f64) -> f64 = g2(c, x);
g2(c: bool, x: f64) -> f64 = if c { x } else { g0(c, x) };
leak_param_cycle(c: bool) -> f64 = need_exact(g0(c, 0.1));
ok_param_cycle(c: bool) -> f64 = need_exact(g0(c, 0.5));
"#;
    let (p, r, t, i) = check_src(src);
    let ptab = analyze_unit_precision(&p.arena, &p.top_decls, &r, &t, &i);
    let f0_def = def_by_name(&p, &r, &i, "f0")?;
    assert_eq!(ptab.def_level(f0_def), &PrecisionLevel::Ieee);
    let g0_def = def_by_name(&p, &r, &i, "g0")?;
    assert!(
        ptab.def_summary(g0_def)
            .is_some_and(|s| s.propagates_param.get(1) == Some(&true)),
        "g0 must propagate param 1 around 3-cycle"
    );
    assert_eq!(
        count_code(&ptab.diagnostics, E_PRECISION_LEAK),
        2,
        "both 6-cycle and 3-cycle param propagation must leak: {:?}",
        ptab.diagnostics
    );
    Ok(())
}

#[test]
fn p0_5_quant_aliases_and_float_return_refined_map_key_warnings() -> TestRes {
    let src = r#"
type ChainedWeight = WeightInt8;
type WeightInt8 = Quant(elem: #i8);
need_ieee(x: f64 with precision(#ieee)) -> f64 = x;

leak_alias(w: WeightInt8) -> f64 = need_ieee(f64(w));
leak_chained(w: ChainedWeight) -> f64 = need_ieee(f64(w));

inexact_lit() -> f64 = 0.1;
warn_call_map() -> Map(f64, int) = { inexact_lit() -> 1 };
warn_call_idx(m: Map(f64, int)) -> int = m[inexact_lit()];
warn_refined_key(x_refined: f64[0.0..=1.0] with inexact()) -> Map(f64, int) = { x_refined -> 1 };
"#;
    let (p, r, t, i) = check_src(src);
    let ptab = analyze_unit_precision(&p.arena, &p.top_decls, &r, &t, &i);
    assert_eq!(
        count_code(&ptab.diagnostics, E_PRECISION_LEAK),
        2,
        "both direct and chained Quant aliases must seed #quantized: {:?}",
        ptab.diagnostics
    );
    assert_eq!(
        count_code(&ptab.diagnostics, W_INEXACT_MAP_KEY),
        3,
        "call return map literal, call return index, and refined float param must emit 3 W_INEXACT_MAP_KEY: {:?}",
        ptab.diagnostics
    );
    Ok(())
}

#[test]
fn p0_6_returns_blocks_indexing_bindings_free_quantize_and_ast_forms() -> TestRes {
    let p_src = r#"
ret_leak() -> f64 with inexact(false) {
    return 0.1;
}
block_expr() -> f64 { 0.1 }
guard_and_forms(x: int) -> f64 {
    local a, b = 0.1;
    local r = { a: };
    local _p = (0.1 == 0.2) &&& (0.1 == 0.3);
    local _m = match x {
        1 where 0.1 == 0.2 -> a,
        _ -> b,
    };
    local _l = (v: f64) -> { return 0.1; };
    r.a
}
"#;
    let (p, r, t, i) = check_src(p_src);
    let ptab = analyze_unit_precision(&p.arena, &p.top_decls, &r, &t, &i);
    assert_eq!(
        count_code(&ptab.diagnostics, E_PRECISION_LEAK),
        1,
        "Stmt::Return must check return precision constraint: {:?}",
        ptab.diagnostics
    );
    assert!(
        count_code(&ptab.diagnostics, W_INEXACT_EQ) >= 3,
        "ParBool operands and match guard must emit W_INEXACT_EQ: {:?}",
        ptab.diagnostics
    );
    // Verify `Expr::Block` records its own expression precision.
    let mut found_block_ieee = false;
    for idx in 0..p.arena.expr_count() {
        let eid = ExprId(u32::try_from(idx).unwrap_or(0));
        if matches!(p.arena.expr(eid), Some(Expr::Block { tail: Some(_), .. }))
            && ptab.expr_level(eid) == &PrecisionLevel::Ieee
        {
            found_block_ieee = true;
        }
    }
    assert!(
        found_block_ieee,
        "Expr::Block must record table.expr_precision"
    );

    let q_src = r#"
type AudioSample = Fixed(intBits: 1, fracBits: 15);
type BlockMxFp4 = Quant(elem: #fp4_e2m1, scale: #mx(block: 32, dtype: #e8m0));
type QNone = Quant(elem: #fp8_e4m3);
type QFnuz = Quant(elem: #fp8_e4m3fnuz);

TOP_FNUZ: QFnuz = f32(0.0).quantize(to: QFnuz);
TOP_MISMATCH: QNone = TOP_FNUZ;
TOP_FIXED_OVF: AudioSample = 100;

ret_storage(a: BlockMxFp4, b: BlockMxFp4) -> BlockMxFp4 {
    return a + b;
}
ret_mismatch(x: QFnuz) -> QNone {
    return x;
}
idx_storage(a: [BlockMxFp4], b: [BlockMxFp4]) -> BlockMxFp4 = a[0] + b[0];
local_checks(x_fnuz: QFnuz, w: [f32]) -> f32 {
    local _y: QNone = x_fnuz;
    local _f: AudioSample = 100;
    local _q = quantize(w, rounding: #stochastic);
    0.0
}
for_storage(ws: [BlockMxFp4]) -> BlockMxFp4 = for e in ws { e + e };
"#;
    let (pq, rq, tq, iq) = check_src(q_src);
    let qrep = check_unit_fixed_quant(&pq.arena, &pq.top_decls, &rq, &tq, &iq);
    assert_eq!(
        count_code(&qrep.diagnostics, E_FIXED_OVERFLOW),
        2,
        "top-level and local typed Fixed bindings must check overflow: {:?}",
        qrep.diagnostics
    );
    assert_eq!(
        count_code(&qrep.diagnostics, E_QUANT_STORAGE_ONLY),
        3,
        "return a+b, a[0]+b[0], and for-comprehension e+e must all hit storageOnly: {:?}",
        qrep.diagnostics
    );
    assert_eq!(
        count_code(&qrep.diagnostics, E_QUANT_FORMAT_MISMATCH),
        3,
        "TOP_MISMATCH, return x_fnuz, and local y: QNone = x_fnuz must hit format mismatch: {:?}",
        qrep.diagnostics
    );
    assert_eq!(
        count_code(&qrep.diagnostics, E_QUANT_STOCHASTIC_SEED_REQUIRED),
        1,
        "free-fn quantize(..., rounding: #stochastic) must require seed: {:?}",
        qrep.diagnostics
    );
    Ok(())
}

#[test]
fn p0_7_fixed_dag_root_tracking_bounds_rescale_and_witnesses() -> TestRes {
    let src = r#"
type AudioSample = Fixed(intBits: 1, fracBits: 15);
type Accum32 = Fixed(intBits: 9, fracBits: 23);

narrow(big: Accum32, small: AudioSample) -> AudioSample = big;
safe(small: AudioSample, big: Accum32) -> AudioSample = small;
block_ovf(a: AudioSample, b: AudioSample) -> AudioSample {
    local s = a + b;
    s
}
dead_if_ovf(a: AudioSample, b: AudioSample) -> AudioSample = if false { a } else { a + b };
live_if_ovf(flag: bool, a: AudioSample, b: AudioSample) -> AudioSample = if flag { a } else { a + b };
float_ovf(a: AudioSample) -> AudioSample = a + 100.0;
bool_param_ovf(flag: bool, a: AudioSample, b: AudioSample) -> AudioSample = a + b;
"#;
    let (p, r, t, i) = check_src(src);
    let rep = check_unit_fixed_quant(&p.arena, &p.top_decls, &r, &t, &i);
    assert_eq!(
        count_code(&rep.diagnostics, E_FIXED_OVERFLOW),
        6,
        "expected 6 overflows (`safe` must NOT overflow, all 6 others MUST): {:?}",
        rep.diagnostics
    );

    let q1_15 = FixedSpec::signed(1, 15)?;
    // Invalid / forward indices must return Err (NEVER panic).
    let oob = check_fixed_overflow(&[FixedExpr::Neg(99)], q1_15, Span::synthetic())
        .err()
        .ok_or("expected Err on oob index")?;
    assert_eq!(oob.code.as_str(), E_QUANT_INVALID_SPEC);
    let fwd = check_fixed_overflow(
        &[FixedExpr::Add(0, 1), FixedExpr::Const(Rat::zero())],
        q1_15,
        Span::synthetic(),
    )
    .err()
    .ok_or("expected Err on forward index")?;
    assert_eq!(fwd.code.as_str(), E_QUANT_INVALID_SPEC);

    // Exact boundary Rescale into q1_15 must SUCCEED (no spurious +- radius).
    let exact_rescale = vec![
        FixedExpr::Input {
            name: "x".to_owned(),
            lo: q1_15.min_rat(),
            hi: q1_15.max_rat(),
            spec: Some(FixedSpec::signed(4, 20)?),
        },
        FixedExpr::Rescale { src: 0, dst: q1_15 },
    ];
    assert!(
        check_fixed_overflow(&exact_rescale, q1_15, Span::synthetic()).is_ok(),
        "exact boundary ties-to-even Rescale must pass"
    );

    // Intermediate Rescale overflow must fail even if later multiplied by 0!
    let mid_ovf = vec![
        FixedExpr::Input {
            name: "x".to_owned(),
            lo: rat(-2, 1)?,
            hi: rat(2, 1)?,
            spec: None,
        },
        FixedExpr::Rescale { src: 0, dst: q1_15 },
        FixedExpr::Const(Rat::zero()),
        FixedExpr::Mul(1, 2),
    ];
    let mid_err = check_fixed_overflow(&mid_ovf, q1_15, Span::synthetic())
        .err()
        .ok_or("expected intermediate Rescale overflow")?;
    assert_eq!(mid_err.code.as_str(), E_FIXED_OVERFLOW);

    // Polarity-aware overflow witnesses for `a - b`, `-a`, and negative `a * b`.
    let sub_dag = vec![
        FixedExpr::Input {
            name: "a".to_owned(),
            lo: rat(-1, 1)?,
            hi: rat(3, 4)?,
            spec: Some(q1_15),
        },
        FixedExpr::Input {
            name: "b".to_owned(),
            lo: rat(-1, 1)?,
            hi: rat(3, 4)?,
            spec: Some(q1_15),
        },
        FixedExpr::Sub(0, 1), // max = 3/4 - (-1) = 7/4 > 1
    ];
    let sub_err = check_fixed_overflow(&sub_dag, q1_15, Span::synthetic())
        .err()
        .ok_or("expected sub overflow")?;
    assert!(
        sub_err
            .notes
            .iter()
            .any(|n| n.contains("a = 3/4") && n.contains("b = -1")),
        "sub witness must flip b polarity: {:?}",
        sub_err.notes
    );

    let neg_dag = vec![
        FixedExpr::Input {
            name: "a".to_owned(),
            lo: rat(-1, 1)?,
            hi: rat(1, 2)?,
            spec: Some(q1_15),
        },
        FixedExpr::Neg(0), // -(-1) = 1 > 1 - 2^-15
    ];
    let neg_err = check_fixed_overflow(&neg_dag, q1_15, Span::synthetic())
        .err()
        .ok_or("expected neg overflow")?;
    assert!(
        neg_err.notes.iter().any(|n| n.contains("a = -1")),
        "neg witness must choose lo = -1: {:?}",
        neg_err.notes
    );

    let mul_dag = vec![
        FixedExpr::Input {
            name: "a".to_owned(),
            lo: rat(-2, 1)?,
            hi: rat(1, 2)?,
            spec: None,
        },
        FixedExpr::Input {
            name: "b".to_owned(),
            lo: rat(-2, 1)?,
            hi: rat(1, 2)?,
            spec: None,
        },
        FixedExpr::Mul(0, 1), // (-2)*(-2) = 4 > 1
    ];
    let mul_err = check_fixed_overflow(&mul_dag, q1_15, Span::synthetic())
        .err()
        .ok_or("expected mul overflow")?;
    assert!(
        mul_err
            .notes
            .iter()
            .any(|n| n.contains("a = -2") && n.contains("b = -2")),
        "mul witness must pick (-2, -2) corner: {:?}",
        mul_err.notes
    );
    Ok(())
}

#[test]
fn p0_8_per_tensor_guard_unknown_scale_args_fnuz_matmul_and_forward_aliases() -> TestRes {
    let src = r#"
type FwdA = FwdB;
type FwdB = Quant(elem: #fp8_e4m3);
type FwdFixA = FwdFixB;
type FwdFixB = Fixed(intBits: 1, fracBits: 15);
type OkPerTensor = Quant(elem: #i8, scale: #perTensor(zeroPoint: #asymmetric, dtype: f32));
type BadMx = Quant(elem: #fp4_e2m1, scale: #mx(block: 32, bad: #foo));
type BadPerT = Quant(elem: #i8, scale: #perTensor(dtype: f32, bogus: #x));
"#;
    let (p, r, t, mut i) = check_src(src);
    let rep = check_unit_fixed_quant(&p.arena, &p.top_decls, &r, &t, &i);
    assert_eq!(
        rep.quant_alias(i.intern("FwdA")).map(|q| q.elem),
        Some(QuantElem::Fp8E4M3)
    );
    assert_eq!(
        rep.fixed_alias(i.intern("FwdFixA")),
        Some(FixedSpec::signed(1, 15)?)
    );
    assert_eq!(
        rep.quant_alias(i.intern("OkPerTensor")).map(|q| q.scale),
        Some(QuantScale::PerTensor {
            scale_type: ScaleCarrier::F32,
            zero_point: ZeroPointMode::Asymmetric,
        })
    );
    assert_eq!(
        count_code(&rep.diagnostics, E_QUANT_INVALID_SPEC),
        2,
        "unknown scale args in BadMx & BadPerT must fail E_QUANT_INVALID_SPEC: {:?}",
        rep.diagnostics
    );

    let e4m3 = QuantSpec::new(
        QuantElem::Fp8E4M3,
        QuantScale::None,
        QuantRounding::NearestEven,
    )?;
    let e5m2 = QuantSpec::new(
        QuantElem::Fp8E5M2,
        QuantScale::None,
        QuantRounding::NearestEven,
    )?;
    let e4m3_fnuz = QuantSpec::new(
        QuantElem::Fp8E4M3Fnuz,
        QuantScale::None,
        QuantRounding::NearestEven,
    )?;
    let e5m2_fnuz = QuantSpec::new(
        QuantElem::Fp8E5M2Fnuz,
        QuantScale::None,
        QuantRounding::NearestEven,
    )?;
    for (a, b) in [
        (e4m3_fnuz, e5m2),
        (e5m2, e4m3_fnuz),
        (e5m2_fnuz, e4m3),
        (e4m3, e5m2_fnuz),
    ] {
        let err = check_quant_fused_matmul(a, b, Span::synthetic())
            .err()
            .ok_or("expected fnuz cross-width matmul rejection")?;
        assert_eq!(err.code.as_str(), E_QUANT_FORMAT_MISMATCH);
    }
    // Same-family IEEE/OCP mixed FP8 matmul remains allowed.
    assert!(check_quant_fused_matmul(e4m3, e5m2, Span::synthetic()).is_ok());
    Ok(())
}
