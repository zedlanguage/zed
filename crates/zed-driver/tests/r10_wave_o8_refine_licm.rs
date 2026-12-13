//! Wave O8 verification suite (`Gamma` branch-predicate refinement + pure
//! `Theta` general LICM): CLIF before/after check elision & hoisting,
//! fail-closed negative controls, 4-way differential parity + stripped
//! `< 1 MB` AOT ELF, and `1x -> 8x` `zed-benchkit` scaling (`MustAllocate`
//! + `ExpectZero` + quadratic `WorkLimitExceeded` negative control).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation,
    check_scaling, check_scaling_fresh,
};
use zed_codegen::proof_opts::analyze_module_opts;
use zed_codegen::{AtomTable, OptLevel, dump_module_clif};
use zed_driver::{
    BuildConfig, CompileConfig, OracleConfig, SyntaxMode, build_aot, compile_source_with_mode,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{hoist_pure_theta_invariants, refine_gamma_predicates};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParBoolOp, ParamSpec, PrimOp,
    Purity, RegionKind, ZirModule, ZirType, alpha_hash_module, plan_module_rc, validate_module,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}
fn pn(interner: &mut Interner, name: &str, fact: EdgeFact) -> ParamSpec {
    ParamSpec {
        name: Some(interner.intern(name)),
        fact,
    }
}

/// Builds `safe_div(x, d) = if d != 0 then x / d else d + 7` for `#divByZero` elision + `d == 0` fold.
fn build_gamma_div_and_fold_module(
    cryptosafe: bool,
) -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let fname = interner.intern("safe_div");
    let mut d_fact = f_int();
    d_fact.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(100),
    )));
    let params = [
        pn(&mut interner, "x", f_int()),
        pn(&mut interner, "d", d_fact),
    ];
    let mut b = ModuleBuilder::new();
    let (fid, root, pv) = b.begin_function(fname, &params, true, sp())?;
    b.set_entry(fid);
    if cryptosafe {
        b.record_cryptosafe(fid);
    }
    let (_, z) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, pred) = b.emit_prim(root, PrimOp::Ne, &[pv[1], z], f_bool(), sp())?;

    let (r_false, fp) = b.create_region(RegionKind::GammaBranch, &[p(f_int()), p(f_int())])?;
    let (_, seven) = b.emit_const(r_false, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    let (_, f_sum) = b.emit_prim(r_false, PrimOp::Add, &[fp[1], seven], f_int(), sp())?;
    b.set_region_results(r_false, &[f_sum])?;

    let (r_true, tp) = b.create_region(RegionKind::GammaBranch, &[p(f_int()), p(f_int())])?;
    let (_, q) = b.emit_prim(r_true, PrimOp::Div, &[tp[0], tp[1]], f_int(), sp())?;
    b.set_region_results(r_true, &[q])?;

    let (_, outs) = b.emit_gamma(
        root,
        pred,
        &[pv[0], pv[1]],
        &[r_false, r_true],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(root, &outs)?;
    let module = b.finish();
    validate_module(&module)?;
    Ok((module, interner))
}

/// Builds a `Theta` loop with invariant pure nodes (`a * b`, `(a * b) + 1`, `ArrayLen(xs)`).
fn build_theta_licm_module(cryptosafe: bool) -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let fname = interner.intern("licm_loop");
    let params = [
        pn(&mut interner, "a", f_int()),
        pn(&mut interner, "b", f_int()),
        pn(&mut interner, "n", f_int()),
        pn(&mut interner, "xs", f_arr_int()),
    ];
    let mut b = ModuleBuilder::new();
    let (fid, root, pv) = b.begin_function(fname, &params, true, sp())?;
    b.set_entry(fid);
    if cryptosafe {
        b.record_cryptosafe(fid);
    }
    let (_, zero) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let lf = [f_int(), f_int(), f_int(), f_int(), f_int(), f_arr_int()];
    let lp: Vec<ParamSpec> = lf.iter().cloned().map(p).collect();
    let (body, bp) = b.create_region(RegionKind::ThetaBody, &lp)?;
    let (_, prod) = b.emit_prim(body, PrimOp::Mul, &[bp[2], bp[3]], f_int(), sp())?;
    let (_, one) = b.emit_const(body, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, inv_k) = b.emit_prim(body, PrimOp::Add, &[prod, one], f_int(), sp())?;
    let (_, nlen) = b.emit_prim(body, PrimOp::ArrayLen, &[bp[5]], f_int(), sp())?;
    let (_, step) = b.emit_prim(body, PrimOp::Add, &[inv_k, nlen], f_int(), sp())?;
    let (_, acc_next) = b.emit_prim(body, PrimOp::Add, &[bp[1], step], f_int(), sp())?;
    let (_, i_next) = b.emit_prim(body, PrimOp::Add, &[bp[0], one], f_int(), sp())?;
    let (_, cond) = b.emit_prim(body, PrimOp::Lt, &[i_next, bp[4]], f_bool(), sp())?;
    b.set_region_results(body, &[cond, i_next, acc_next, bp[2], bp[3], bp[4], bp[5]])?;

    let (_, outs) = b.emit_theta(
        root,
        body,
        &[zero, zero, pv[0], pv[1], pv[2], pv[3]],
        &lf,
        sp(),
    )?;
    b.set_region_results(root, &[outs[1]])?;
    let module = b.finish();
    validate_module(&module)?;
    Ok((module, interner))
}

#[test]
fn wave_o8_gamma_refine_clif_before_after_elision() -> Res {
    let (mut module, mut interner) = build_gamma_div_and_fold_module(false)?;
    let atoms = AtomTable::from_interner(&mut interner);
    let rc_before = plan_module_rc(&module)?;
    let plan_before = analyze_module_opts(&module, &rc_before, true);
    let clif_before = dump_module_clif(&module, &rc_before, atoms, OptLevel::Speed, true)?;

    let rep = refine_gamma_predicates(&mut module)?;
    validate_module(&module)?;
    assert!(
        rep.facts_refined >= 2,
        "expected >= 2 refined edges, got {rep:?}"
    );

    let rc_after = plan_module_rc(&module)?;
    let plan_after = analyze_module_opts(&module, &rc_after, true);
    let clif_after = dump_module_clif(&module, &rc_after, atoms, OptLevel::Speed, true)?;

    assert!(
        plan_after.stats.elided_div_zero_checks > plan_before.stats.elided_div_zero_checks,
        "expected elided_div_zero_checks to rise: before={} after={}",
        plan_before.stats.elided_div_zero_checks,
        plan_after.stats.elided_div_zero_checks,
    );
    assert_eq!(
        rep.exact_consts_proved, 1,
        "expected exact singleton d==0 in false arm"
    );
    assert_eq!(
        rep.non_zero_proved, 1,
        "expected non-zero d in [1,100] in true arm"
    );
    assert!(
        plan_after.stats.elided_overflow_checks > plan_before.stats.elided_overflow_checks,
        "expected elided_overflow_checks to rise: before={} after={}",
        plan_before.stats.elided_overflow_checks,
        plan_after.stats.elided_overflow_checks,
    );
    eprintln!(
        "GAMMA_CLIF before_len={} after_len={} elided_div={}->{} const_folded={}->{}",
        clif_before.len(),
        clif_after.len(),
        plan_before.stats.elided_div_zero_checks,
        plan_after.stats.elided_div_zero_checks,
        plan_before.stats.const_folded,
        plan_after.stats.const_folded,
    );
    assert_ne!(
        clif_before, clif_after,
        "CLIF must reflect elided div-zero guard and const fold"
    );
    Ok(())
}

#[test]
fn wave_o8_theta_licm_clif_before_after_hoist() -> Res {
    let (mut module, mut interner) = build_theta_licm_module(false)?;
    let atoms = AtomTable::from_interner(&mut interner);
    let rc_before = plan_module_rc(&module)?;
    let clif_before = dump_module_clif(&module, &rc_before, atoms, OptLevel::Speed, true)?;

    let rep = hoist_pure_theta_invariants(&mut module)?;
    validate_module(&module)?;
    assert!(
        rep.nodes_hoisted >= 4,
        "expected >= 4 hoisted nodes, got {rep:?}"
    );
    assert!(
        rep.invariant_slots_added >= 1,
        "expected >= 1 wired invariant, got {rep:?}"
    );

    let rc_after = plan_module_rc(&module)?;
    let clif_after = dump_module_clif(&module, &rc_after, atoms, OptLevel::Speed, true)?;
    eprintln!(
        "THETA_LICM hoisted={} wired={} clif_before_len={} clif_after_len={}",
        rep.nodes_hoisted,
        rep.invariant_slots_added,
        clif_before.len(),
        clif_after.len(),
    );
    assert_ne!(
        clif_before, clif_after,
        "CLIF must reflect hoisted invariants"
    );
    let rep2 = hoist_pure_theta_invariants(&mut module)?;
    assert_eq!(rep2.nodes_hoisted, 0);
    Ok(())
}

#[test]
fn wave_o8_negative_controls_fail_closed() -> Res {
    // 1. @cryptosafe functions: both passes must be strict no-ops.
    let (mut cs_gamma, gi) = build_gamma_div_and_fold_module(true)?;
    let d_g = alpha_hash_module(&cs_gamma, &gi)?;
    let rg = refine_gamma_predicates(&mut cs_gamma)?;
    assert_eq!(rg.facts_refined, 0);
    assert_eq!(alpha_hash_module(&cs_gamma, &gi)?, d_g);

    let (mut cs_theta, ti) = build_theta_licm_module(true)?;
    let d_t = alpha_hash_module(&cs_theta, &ti)?;
    let rt = hoist_pure_theta_invariants(&mut cs_theta)?;
    assert_eq!(rt.nodes_hoisted, 0);
    assert_eq!(alpha_hash_module(&cs_theta, &ti)?, d_t);

    // 2. Unproved fallible Div, allocating ArrayMake, and impure node inside Theta: 0 hoisted.
    let mut interner = Interner::new();
    let mut d_fact = f_int();
    d_fact.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(100),
    )));
    let params = [
        pn(&mut interner, "x", f_int()),
        pn(&mut interner, "d", d_fact),
    ];
    let mut b = ModuleBuilder::new();
    let (fid, root, pv) = b.begin_function(interner.intern("neg_theta"), &params, true, sp())?;
    b.set_entry(fid);
    let (_, zero) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let lf = [f_int(), f_int(), f_int()];
    let lp: Vec<ParamSpec> = lf.iter().cloned().map(p).collect();
    let (body, bp) = b.create_region(RegionKind::ThetaBody, &lp)?;
    let (_, q) = b.emit_prim(body, PrimOp::Div, &[bp[1], bp[2]], f_int(), sp())?;
    let (_, arr) = b.emit_prim(body, PrimOp::ArrayMake, &[bp[1]], f_arr_int(), sp())?;
    let (_, alen) = b.emit_prim(body, PrimOp::ArrayLen, &[arr], f_int(), sp())?;
    let mut imp_fact = f_int();
    imp_fact.purity = Purity::Impure;
    let (_, imp_v) = b.emit_prim(body, PrimOp::Add, &[bp[1], bp[2]], imp_fact, sp())?;
    let (_, sum1) = b.emit_prim(body, PrimOp::Add, &[q, alen], f_int(), sp())?;
    let (_, sum2) = b.emit_prim(body, PrimOp::Add, &[sum1, imp_v], f_int(), sp())?;
    let (_, cond) = b.emit_prim(body, PrimOp::Lt, &[bp[0], sum2], f_bool(), sp())?;
    b.set_region_results(body, &[cond, bp[0], bp[1], bp[2]])?;
    let (_, outs) = b.emit_theta(root, body, &[zero, pv[0], pv[1]], &lf, sp())?;
    b.set_region_results(root, &[outs[0]])?;
    let mut neg_m = b.finish();
    validate_module(&neg_m)?;
    let neg_rep = hoist_pure_theta_invariants(&mut neg_m)?;
    assert_eq!(
        neg_rep.nodes_hoisted, 0,
        "fallible/allocating/impure nodes must never hoist"
    );

    // 3. ParBool(full_scan: true) predicate in Gamma: must not refine.
    let mut b2 = ModuleBuilder::new();
    let p_a = [pn(&mut interner, "a", f_bool())];
    let (fid2, root2, pv2) = b2.begin_function(interner.intern("neg_parbool"), &p_a, true, sp())?;
    b2.set_entry(fid2);
    let (pbr1, pbp1) = b2.create_region(RegionKind::ParBoolBranch, &[p(f_bool())])?;
    b2.set_region_results(pbr1, &[pbp1[0]])?;
    let (pbr2, pbp2) = b2.create_region(RegionKind::ParBoolBranch, &[p(f_bool())])?;
    b2.set_region_results(pbr2, &[pbp2[0]])?;
    let (_, pb) = b2.emit_par_bool(
        root2,
        ParBoolOp::And,
        true,
        &[pv2[0]],
        &[pbr1, pbr2],
        f_bool(),
        sp(),
    )?;
    let (rf, fp) = b2.create_region(RegionKind::GammaBranch, &[p(f_bool())])?;
    b2.set_region_results(rf, &[fp[0]])?;
    let (rt2, tp) = b2.create_region(RegionKind::GammaBranch, &[p(f_bool())])?;
    b2.set_region_results(rt2, &[tp[0]])?;
    let (_, go) = b2.emit_gamma(root2, pb, &[pv2[0]], &[rf, rt2], &[f_bool()], sp())?;
    b2.set_region_results(root2, &go)?;
    let mut pb_m = b2.finish();
    let pb_rep = refine_gamma_predicates(&mut pb_m)?;
    assert_eq!(
        pb_rep.facts_refined, 0,
        "full_scan ParBool must fail closed"
    );
    Ok(())
}

#[test]
fn wave_o8_four_way_differential_parity_and_stripped_aot() -> Res {
    let src = r#"
safe_div(x: int, d: int) -> int =
    if d != 0 then x / d else d + 7;

sum_inv(a: int, b: int, n: int) -> int = {
    res = loop i {
        initial .acc: int = 0;
        while i < n;
        k = a * b + 3;
        acc' = acc + k + safe_div(100, a);
    };
    res.acc
};

main() -> int = sum_inv(5, 4, 10) + safe_div(84, 0) + safe_div(84, 7);
"#;
    let diff = verify_differential_with_mode(
        "wave_o8_parity.zed",
        src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(diff.kernel_canonical, "int:449");
    assert_eq!(diff.kernel_canonical, diff.jit_pre_pe_canonical);
    assert_eq!(diff.jit_pre_pe_canonical, diff.jit_post_pe_canonical);
    assert_eq!(diff.jit_post_pe_canonical, diff.aot_canonical);

    // Explicitly verify stripped AOT ELF < 1 MB and direct execution.
    let unit = compile_source_with_mode(
        "wave_o8_parity.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let tmp = std::env::temp_dir().join(format!("zed_wave_o8_aot_{}", std::process::id()));
    let mut scfg = BuildConfig::new(&tmp);
    scfg.strip = true;
    let built = build_aot(&unit, &scfg)?;
    let bin_bytes = fs::metadata(&built.binary.path)?.len();
    assert!(
        bin_bytes > 0 && bin_bytes < 1_048_576,
        "stripped ELF must be < 1 MB, got {bin_bytes}"
    );
    let out = Command::new(&built.binary.path).output()?;
    let _ = fs::remove_file(&built.binary.path);
    assert!(out.status.success(), "AOT binary exited non-zero: {out:?}");
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.trim().contains("449"),
        "expected 449 in AOT stdout, got {stdout:?}"
    );
    eprintln!(
        "FOUR_WAY_PARITY=449 STRIPPED_ELF_BYTES={bin_bytes} AOT_ORACLE_BYTES={}",
        diff.aot_size_bytes
    );
    Ok(())
}

/// Builds a linear chain of `n` `Gamma` + `Theta` nodes for `1x -> 8x` scaling verification.
fn build_scaled_o8_module(n: usize) -> Result<ZirModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut nz_fact = f_int();
    nz_fact.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::from(1),
        Int::from(100),
    )));
    let params = [
        pn(&mut interner, "x", f_int()),
        pn(&mut interner, "d", nz_fact),
    ];
    let mut b = ModuleBuilder::new();
    let (fid, root, pv) = b.begin_function(interner.intern("scaled_o8"), &params, true, sp())?;
    b.set_entry(fid);
    let (_, zero) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let mut cur = pv[0];
    for _ in 0..n {
        let (_, pred) = b.emit_prim(root, PrimOp::Ne, &[pv[1], zero], f_bool(), sp())?;
        let (rf, fp) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
        b.set_region_results(rf, &[fp[0]])?;
        let (rt, tp) = b.create_region(RegionKind::GammaBranch, &[p(f_int())])?;
        let (_, q) = b.emit_prim(rt, PrimOp::Div, &[tp[0], pv[1]], f_int(), sp())?;
        b.set_region_results(rt, &[q])?;
        let (_, go) = b.emit_gamma(root, pred, &[cur], &[rf, rt], &[f_int()], sp())?;
        let (tb, bp) = b.create_region(RegionKind::ThetaBody, &[p(f_int()), p(f_int())])?;
        let (_, inv) = b.emit_prim(tb, PrimOp::Add, &[bp[1], bp[1]], f_int(), sp())?;
        let (_, next) = b.emit_prim(tb, PrimOp::Add, &[bp[0], inv], f_int(), sp())?;
        let (_, c) = b.emit_prim(tb, PrimOp::Lt, &[next, bp[1]], f_bool(), sp())?;
        b.set_region_results(tb, &[c, next, bp[1]])?;
        let (_, to) = b.emit_theta(root, tb, &[go[0], pv[1]], &[f_int(), f_int()], sp())?;
        cur = to[0];
    }
    b.set_region_results(root, &[cur])?;
    Ok(b.finish())
}

#[test]
fn wave_o8_benchkit_scaling_and_negative_control() -> Res {
    let lin = check_scaling_fresh(
        "wave_o8_refine_licm_linear",
        64,
        RUNS,
        |n| build_scaled_o8_module(n).ok(),
        |m_opt| {
            let mut m = m_opt?;
            let r1 = refine_gamma_predicates(&mut m).ok()?;
            let r2 = hoist_pure_theta_invariants(&mut m).ok()?;
            Some(black_box(r1.facts_refined + r2.nodes_hoisted))
        },
    )?;
    let br = lin.bytes_ratio.ok_or("missing bytes_ratio")?;
    eprintln!(
        "SCALING_LINEAR: work={:.2}x ({}->{}) bytes={:.2}x ({}->{} B) metric={:?}",
        lin.work_ratio,
        lin.work_small,
        lin.work_large,
        br,
        lin.bytes_small,
        lin.bytes_large,
        lin.metric,
    );
    lin.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    lin.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(lin.work_ratio <= PREFERRED_RATIO && br <= PREFERRED_RATIO);

    let zero_rep = check_scaling(
        "wave_o8_o1_zero_alloc_probe",
        128,
        RUNS,
        |n| {
            let mut m = build_scaled_o8_module(n).expect("build");
            let _ = refine_gamma_predicates(&mut m);
            let _ = hoist_pure_theta_invariants(&mut m);
            m
        },
        |m| {
            let mut acc = 0usize;
            for _ in 0..256 {
                acc = acc.wrapping_add(black_box(m.funcs.len() + m.regions.len()));
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "SCALING_ZERO_ALLOC: work={:.2}x ({}->{}) bytes={}->{} B",
        zero_rep.work_ratio,
        zero_rep.work_small,
        zero_rep.work_large,
        zero_rep.bytes_small,
        zero_rep.bytes_large,
    );
    zero_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    zero_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    let quad = check_scaling(
        "wave_o8_neg_quadratic",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i.wrapping_mul(j)) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    Ok(())
}
