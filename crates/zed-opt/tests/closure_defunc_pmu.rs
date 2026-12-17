//! Comprehensive soundness, certification negative-control, coverage, and
//! Core-0 Hardware-PMU `1x -> 8x` scaling tests for [`zed_opt::closure_defunc`].

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, WorkMetric, check_scaling,
};
use zed_intern::{Interner, SymId};
use zed_num::{CanonF32, CanonF64, Int};
use zed_opt::closure_defunc::{
    ClosureDefuncConfig, ClosureDefuncStats, defunctionalize_known_closures,
};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn fn1_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    })
}

fn build_affine_factory(
    b: &mut ModuleBuilder,
    name: SymId,
    span: Span,
) -> Result<FuncId, Box<dyn Error>> {
    let (fid, rid, p) = b.begin_function(
        name,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
        false,
        span,
    )?;
    let (lb, lp) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(int_f()),
            ParamSpec::new(int_f()),
            ParamSpec::new(int_f()),
        ],
    )?;
    let (_, m) = b.emit_prim(lb, PrimOp::Mul, &[lp[1], lp[0]], int_f(), span)?;
    let (_, a) = b.emit_prim(lb, PrimOp::Add, &[m, lp[2]], int_f(), span)?;
    b.set_region_results(lb, &[a])?;
    let (_, lv) = b.emit_lambda(rid, lb, 1, 1, &[p[0], p[1]], fn1_f(), span)?;
    b.set_region_results(rid, &[lv])?;
    Ok(fid)
}

#[test]
fn disabled_and_empty_noop_paths() -> TestRes {
    let mut interner = Interner::new();
    let main_sym = interner.intern("main");
    let span = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (fid, rid, p) = b.begin_function(main_sym, &[ParamSpec::new(int_f())], true, span)?;
    b.set_region_results(rid, &[p[0]])?;
    b.set_entry(fid);
    let mut m = b.finish();

    assert!(!ClosureDefuncStats::default().changed());
    assert_eq!(
        ClosureDefuncConfig::default(),
        ClosureDefuncConfig::release()
    );

    let dis = defunctionalize_known_closures(&mut m, &interner, &ClosureDefuncConfig::disabled())?;
    assert!(!dis.stats.changed());
    assert!(dis.cert.is_none() && dis.audit.is_none());

    let noop = defunctionalize_known_closures(&mut m, &interner, &ClosureDefuncConfig::release())?;
    assert!(!noop.stats.changed());
    assert_eq!(noop.audit.ok_or("missing audit")?.entries_verified, 0);

    let mut nocert = ClosureDefuncConfig::release();
    nocert.certify = false;
    assert!(
        defunctionalize_known_closures(&mut m, &interner, &nocert)?
            .cert
            .is_none()
    );
    Ok(())
}

#[test]
fn factory_nested_lambda_theta_gamma_else_and_pruning() -> TestRes {
    let mut interner = Interner::new();
    let fac_sym = interner.intern("make_affine");
    let main_sym = interner.intern("main");
    let err_sym = interner.intern("boom");
    let span = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let mut b = ModuleBuilder::new();
    let fac_fid = build_affine_factory(&mut b, fac_sym, span)?;
    let (main_fid, rid, mp) = b.begin_function(
        main_sym,
        &[ParamSpec::new(bool_f.clone()), ParamSpec::new(int_f())],
        true,
        span,
    )?;
    let (_, c3) = b.emit_const(rid, ConstVal::Int(Int::from(3)), int_f(), span)?;
    let (_, c7) = b.emit_const(rid, ConstVal::Int(Int::from(7)), int_f(), span)?;
    let (_, f1o) = b.emit_apply(
        rid,
        ApplyTarget::Direct(fac_fid),
        &[c3, c7],
        &[fn1_f()],
        span,
    )?;
    let f1 = f1o[0];
    let (_, f2o) = b.emit_apply(
        rid,
        ApplyTarget::Direct(fac_fid),
        &[c7, c3],
        &[fn1_f()],
        span,
    )?;
    let f2 = f2o[0];

    // 1. Nested Lambda capturing f2 and calling f2(x).
    let (olb, olp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f()), ParamSpec::new(fn1_f())],
    )?;
    let (_, olc) = b.emit_apply(
        olb,
        ApplyTarget::Indirect,
        &[olp[1], olp[0]],
        &[int_f()],
        span,
    )?;
    b.set_region_results(olb, &[olc[0]])?;
    let (_, olam) = b.emit_lambda(rid, olb, 1, 1, &[f2], fn1_f(), span)?;
    let (_, r1) = b.emit_apply(rid, ApplyTarget::Indirect, &[olam, mp[1]], &[int_f()], span)?;

    // 2. Invariant Theta carrying f1 and calling f1(acc).
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f()), ParamSpec::new(fn1_f())],
    )?;
    let (_, tc) = b.emit_apply(tb, ApplyTarget::Indirect, &[tp[1], tp[0]], &[int_f()], span)?;
    let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), bool_f, span)?;
    b.set_region_results(tb, &[cf, tc[0], tp[1]])?;
    let (_, tout) = b.emit_theta(rid, tb, &[r1[0], f1], &[int_f(), fn1_f()], span)?;

    // 3. Gamma forwarding f1 into branches.
    let (gb0, gbp0) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_f()), ParamSpec::new(fn1_f())],
    )?;
    let (_, gc0) = b.emit_apply(
        gb0,
        ApplyTarget::Indirect,
        &[gbp0[1], gbp0[0]],
        &[int_f()],
        span,
    )?;
    b.set_region_results(gb0, &[gc0[0]])?;
    let (gb1, gbp1) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(int_f()), ParamSpec::new(fn1_f())],
    )?;
    b.set_region_results(gb1, &[gbp1[0]])?;
    let (_, gout) = b.emit_gamma(rid, mp[0], &[tout[0], f1], &[gb0, gb1], &[int_f()], span)?;

    // 4. ElseHandle forwarding f1 into body, arm handler, and default handler.
    let (eb, ep) = b.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::new(int_f()), ParamSpec::new(fn1_f())],
    )?;
    let (_, ec) = b.emit_apply(eb, ApplyTarget::Indirect, &[ep[1], ep[0]], &[int_f()], span)?;
    b.set_region_results(eb, &[ec[0]])?;
    let atom_any = EdgeFact::typed(ZirType::Atom(None));
    let (eh1, ehp1) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(atom_any.clone()),
            ParamSpec::new(int_f()),
            ParamSpec::new(fn1_f()),
        ],
    )?;
    b.set_region_results(eh1, &[ehp1[1]])?;
    let (edef, edp) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(atom_any),
            ParamSpec::new(int_f()),
            ParamSpec::new(fn1_f()),
        ],
    )?;
    b.set_region_results(edef, &[edp[1]])?;
    let (_, eout) = b.emit_else_handle(
        rid,
        eb,
        &[ElseArm {
            atom: err_sym,
            handler: eh1,
        }],
        Some(edef),
        &[gout[0], f1],
        &[int_f()],
        span,
    )?;

    b.set_region_results(rid, &[eout[0]])?;
    b.set_entry(main_fid);
    let mut m = b.finish();

    let res = defunctionalize_known_closures(&mut m, &interner, &ClosureDefuncConfig::release())?;
    assert!(res.stats.direct_calls_devirtualized >= 4);
    assert!(res.stats.factories_eliminated >= 1);
    assert!(res.stats.captures_unboxed >= 4);
    assert!(res.audit.ok_or("missing audit")?.indirect_after <= 1);
    Ok(())
}

#[test]
fn gamma_uniform_join_and_tagged_switch_with_diverse_capture_types() -> TestRes {
    let mut interner = Interner::new();
    let fac_sym = interner.intern("make_affine");
    let main_sym = interner.intern("main");
    let atom_sym = interner.intern("tagA");
    let span = Span::synthetic();

    let mut b = ModuleBuilder::new();
    let fac_fid = build_affine_factory(&mut b, fac_sym, span)?;
    let (main_fid, rid, mp) = b.begin_function(
        main_sym,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
        true,
        span,
    )?;

    // Part A: Uniform-lambda Gamma join (K = 1, both branches call make_affine).
    let (u0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, u0a) = b.emit_const(u0, ConstVal::Int(Int::from(2)), int_f(), span)?;
    let (_, u0b) = b.emit_const(u0, ConstVal::Int(Int::from(5)), int_f(), span)?;
    let (_, u0f) = b.emit_apply(
        u0,
        ApplyTarget::Direct(fac_fid),
        &[u0a, u0b],
        &[fn1_f()],
        span,
    )?;
    b.set_region_results(u0, &[u0f[0]])?;

    let (u1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, u1a) = b.emit_const(u1, ConstVal::Int(Int::from(4)), int_f(), span)?;
    let (_, u1b) = b.emit_const(u1, ConstVal::Int(Int::from(9)), int_f(), span)?;
    let (_, u1f) = b.emit_apply(
        u1,
        ApplyTarget::Direct(fac_fid),
        &[u1a, u1b],
        &[fn1_f()],
        span,
    )?;
    b.set_region_results(u1, &[u1f[0]])?;

    let (_, u_sel) = b.emit_gamma(rid, mp[0], &[], &[u0, u1], &[fn1_f()], span)?;
    let (_, u_res) = b.emit_apply(
        rid,
        ApplyTarget::Indirect,
        &[u_sel[0], mp[1]],
        &[int_f()],
        span,
    )?;

    // Part B: 3-tag Gamma switch covering Bool, F64, F32, Unit, Str, Bytes, Atom default consts.
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let f32_f = EdgeFact::typed(ZirType::F32);
    let unit_f = EdgeFact::typed(ZirType::Unit);
    let str_f = EdgeFact::typed(ZirType::Str);
    let bytes_f = EdgeFact::typed(ZirType::Bytes);
    let atom_f = EdgeFact::typed(ZirType::Atom(Some(atom_sym)));

    let (s0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cb) = b.emit_const(s0, ConstVal::Bool(true), bool_f.clone(), span)?;
    let (_, cf64) = b.emit_const(s0, ConstVal::F64(CanonF64::new(1.5)), f64_f.clone(), span)?;
    let (_, cf32) = b.emit_const(s0, ConstVal::F32(CanonF32::new(2.5)), f32_f.clone(), span)?;
    let (l0b, l0p) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(int_f()),
            ParamSpec::new(bool_f),
            ParamSpec::new(f64_f),
            ParamSpec::new(f32_f),
        ],
    )?;
    b.set_region_results(l0b, &[l0p[0]])?;
    let (_, l0v) = b.emit_lambda(s0, l0b, 1, 1, &[cb, cf64, cf32], fn1_f(), span)?;
    b.set_region_results(s0, &[l0v])?;

    let (s1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cu) = b.emit_const(s1, ConstVal::Unit, unit_f.clone(), span)?;
    let (_, cs) = b.emit_const(s1, ConstVal::Str("hi".into()), str_f.clone(), span)?;
    let (_, cby) = b.emit_const(s1, ConstVal::Bytes(vec![1]), bytes_f.clone(), span)?;
    let (_, cat) = b.emit_const(s1, ConstVal::Atom(atom_sym), atom_f.clone(), span)?;
    let (l1b, l1p) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(int_f()),
            ParamSpec::new(unit_f),
            ParamSpec::new(str_f),
            ParamSpec::new(bytes_f),
            ParamSpec::new(atom_f),
        ],
    )?;
    let (_, c1) = b.emit_const(l1b, ConstVal::Int(Int::from(1)), int_f(), span)?;
    let (_, add1) = b.emit_prim(l1b, PrimOp::Add, &[l1p[0], c1], int_f(), span)?;
    b.set_region_results(l1b, &[add1])?;
    let (_, l1v) = b.emit_lambda(s1, l1b, 1, 1, &[cu, cs, cby, cat], fn1_f(), span)?;
    b.set_region_results(s1, &[l1v])?;

    let (s2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ci) = b.emit_const(s2, ConstVal::Int(Int::from(10)), int_f(), span)?;
    let (l2b, l2p) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
    )?;
    let (_, mul2) = b.emit_prim(l2b, PrimOp::Mul, &[l2p[0], l2p[1]], int_f(), span)?;
    b.set_region_results(l2b, &[mul2])?;
    let (_, l2v) = b.emit_lambda(s2, l2b, 1, 1, &[ci], fn1_f(), span)?;
    b.set_region_results(s2, &[l2v])?;

    let (_, s_sel) = b.emit_gamma(rid, mp[0], &[], &[s0, s1, s2], &[fn1_f()], span)?;
    let (_, s_res) = b.emit_apply(
        rid,
        ApplyTarget::Indirect,
        &[s_sel[0], u_res[0]],
        &[int_f()],
        span,
    )?;

    b.set_region_results(rid, &[s_res[0]])?;
    b.set_entry(main_fid);
    let mut m = b.finish();

    let res = defunctionalize_known_closures(&mut m, &interner, &ClosureDefuncConfig::release())?;
    assert_eq!(res.stats.direct_calls_devirtualized, 1);
    assert_eq!(res.stats.switch_calls_devirtualized, 1);
    assert!(res.stats.lambdas_eliminated >= 3);
    assert_eq!(res.audit.ok_or("missing audit")?.indirect_after, 0);
    Ok(())
}

fn try_build_scaling_module(n: usize) -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let fac_sym = interner.intern("make_affine");
    let main_sym = interner.intern("main");
    let span = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let fac_fid = build_affine_factory(&mut b, fac_sym, span)?;
    let (mfid, rid, mp) = b.begin_function(main_sym, &[ParamSpec::new(int_f())], true, span)?;
    let mut acc = mp[0];
    for i in 0..n {
        let (_, a) = b.emit_const(rid, ConstVal::Int(Int::from((i as i64) + 1)), int_f(), span)?;
        let (_, c) = b.emit_const(rid, ConstVal::Int(Int::from((i as i64) + 2)), int_f(), span)?;
        let (_, f) = b.emit_apply(rid, ApplyTarget::Direct(fac_fid), &[a, c], &[fn1_f()], span)?;
        let (_, next) = b.emit_apply(rid, ApplyTarget::Indirect, &[f[0], acc], &[int_f()], span)?;
        acc = next[0];
    }
    b.set_region_results(rid, &[acc])?;
    b.set_entry(mfid);
    Ok((b.finish(), interner))
}

fn build_scaling_module(n: usize) -> (ZirModule, Interner) {
    match try_build_scaling_module(n) {
        Ok(pair) => pair,
        Err(_) => (ZirModule::new(), Interner::new()),
    }
}

#[test]
fn pmu_closure_defunc_pass_scales_linearly_1x_to_8x() -> TestRes {
    let report = check_scaling(
        "closure_defunc_pass_16_to_128",
        16,
        5,
        build_scaling_module,
        |(base_mod, interner)| {
            let mut m = base_mod.clone();
            let res =
                defunctionalize_known_closures(&mut m, interner, &ClosureDefuncConfig::release())
                    .expect("defunc pass");
            black_box(res.stats.direct_calls_devirtualized as u64)
        },
    )?;
    eprintln!(
        "[closure_defunc_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    }
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.5 })?;
    assert!(
        report.work_ratio <= LINEAR_WORK_CAP,
        "work_ratio {:.2}x > {:.2}x",
        report.work_ratio,
        LINEAR_WORK_CAP
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quad_256_to_2048",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            acc
        },
    );
    match quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => assert!(ratio > 20.0),
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    let alloc = check_scaling(
        "neg_ctrl_alloc_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(alloc.assert_bytes(BytesExpectation::ExpectZero).is_err());
    Ok(())
}
