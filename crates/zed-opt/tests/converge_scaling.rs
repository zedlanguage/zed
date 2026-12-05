//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`)
//! for `zed-opt::converge` (Corpus `#27` ZIR convergence):
//! 1. `converge_module_mixed_64_to_512`: `O(V + E)` convergence across `n -> 8n`
//!    tail-recursive + `loop { until }` parent-chain functions (`<= 9.0x` work & bytes, `MustAllocate`).
//! 2. `verify_converge_cert_64_to_512`: `O(V + E)` certificate verification (`<= 9.0x` work & bytes).
//! 3. Quadratic work and `ExpectZero` negative controls proving every check can fail.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{ConvergeConfig, converge_module, verify_converge_cert};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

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
fn emit_i64(b: &mut ModuleBuilder, r: RegionId, v: i64) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_const(r, ConstVal::Int(Int::from(v)), f_int(), sp())?
        .1)
}

fn build_parent_step_helper(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    oob_sym: zed_intern::SymId,
) -> Result<FuncId, Box<dyn Error>> {
    let ps = [ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())];
    let (fid, body, params) = b.begin_function(interner.intern("up"), &ps, true, sp())?;
    let (ebody, eps) = b.create_region(RegionKind::ElseBody, &ps)?;
    let got = b
        .emit_prim(ebody, PrimOp::ArrayGet, &[eps[0], eps[1]], f_int(), sp())?
        .1;
    b.set_region_results(ebody, &[got])?;
    let hps = [
        ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob_sym)))),
        ParamSpec::new(f_arr_int()),
        ParamSpec::new(f_int()),
    ];
    let (harm, hparams) = b.create_region(RegionKind::ElseHandler, &hps)?;
    b.set_region_results(harm, &[hparams[2]])?;
    let arm = ElseArm {
        atom: oob_sym,
        handler: harm,
    };
    let out = b
        .emit_else_handle(body, ebody, &[arm], None, &params, &[f_int()], sp())?
        .1[0];
    b.set_region_results(body, &[out])?;
    Ok(fid)
}

fn add_tail_rec_walk(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    name: &str,
    up_fid: FuncId,
) -> Result<(), Box<dyn Error>> {
    let ps = [ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())];
    let (fid, body, params) = b.begin_function(interner.intern(name), &ps, true, sp())?;
    let p = b
        .emit_apply(body, ApplyTarget::Direct(up_fid), &params, &[f_int()], sp())?
        .1[0];
    let eq = b
        .emit_prim(body, PrimOp::Eq, &[p, params[1]], f_bool(), sp())?
        .1;
    let br_ps = [
        ParamSpec::new(f_arr_int()),
        ParamSpec::new(f_int()),
        ParamSpec::new(f_int()),
    ];
    let (br_rec, rp) = b.create_region(RegionKind::GammaBranch, &br_ps)?;
    let rec = b
        .emit_apply(
            br_rec,
            ApplyTarget::Direct(fid),
            &[rp[0], rp[2]],
            &[f_int()],
            sp(),
        )?
        .1[0];
    b.set_region_results(br_rec, &[rec])?;
    let (br_done, dp) = b.create_region(RegionKind::GammaBranch, &br_ps)?;
    b.set_region_results(br_done, &[dp[1]])?;
    let gout = b
        .emit_gamma(
            body,
            eq,
            &[params[0], params[1], p],
            &[br_rec, br_done],
            &[f_int()],
            sp(),
        )?
        .1[0];
    b.set_region_results(body, &[gout])?;
    Ok(())
}

fn add_loop_until_walk(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    name: &str,
    up_fid: FuncId,
) -> Result<(), Box<dyn Error>> {
    let ps = [ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())];
    let (_, body, params) = b.begin_function(interner.intern(name), &ps, true, sp())?;
    let init_gs = b
        .emit_prim(body, PrimOp::ArrayMake, &[params[1]], f_arr_int(), sp())?
        .1;
    let (tbody, tp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_arr_int())])?;
    let z0 = emit_i64(b, tbody, 0)?;
    let old_v = b
        .emit_prim(tbody, PrimOp::ArrayGet, &[tp[0], z0], f_int(), sp())?
        .1;
    let next_v = b
        .emit_apply(
            tbody,
            ApplyTarget::Direct(up_fid),
            &[params[0], old_v],
            &[f_int()],
            sp(),
        )?
        .1[0];
    let z1 = emit_i64(b, tbody, 0)?;
    let next_gs = b
        .emit_prim(
            tbody,
            PrimOp::ArraySet,
            &[tp[0], z1, next_v],
            f_arr_int(),
            sp(),
        )?
        .1;
    let eq = b
        .emit_prim(tbody, PrimOp::Eq, &[next_v, old_v], f_bool(), sp())?
        .1;
    let cont = b.emit_prim(tbody, PrimOp::Not, &[eq], f_bool(), sp())?.1;
    b.set_region_results(tbody, &[cont, next_gs])?;
    let tout = b
        .emit_theta(body, tbody, &[init_gs], &[f_arr_int()], sp())?
        .1[0];
    let z2 = emit_i64(b, body, 0)?;
    let ans = b
        .emit_prim(body, PrimOp::ArrayGet, &[tout, z2], f_int(), sp())?
        .1;
    b.set_region_results(body, &[ans])?;
    Ok(())
}

fn build_scaling_module(pairs: usize) -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let oob_sym = interner.intern("outOfBounds");
    let mut b = ModuleBuilder::new();
    let up_fid = build_parent_step_helper(&mut b, &mut interner, oob_sym)?;
    for i in 0..pairs {
        add_tail_rec_walk(&mut b, &mut interner, &format!("rec_{i}"), up_fid)?;
        add_loop_until_walk(&mut b, &mut interner, &format!("fix_{i}"), up_fid)?;
    }
    Ok((b.finish(), interner))
}

fn assert_report_ok(rep: &ScalingReport, expect_bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[converge_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(expect_bytes)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{}: work_ratio {:.2}x exceeded {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if expect_bytes == BytesExpectation::MustAllocate {
        let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
        assert!(
            br <= PREFERRED_RATIO,
            "{}: bytes_ratio {:.2}x exceeded {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

#[test]
fn converge_module_and_cert_verify_pmu_1x_to_8x_scaling() -> TestRes {
    let cfg = ConvergeConfig::release();
    let r_conv = check_scaling(
        "converge_module_mixed_32_to_256_pairs",
        32,
        3,
        |n| build_scaling_module(n).expect("build scaling module"),
        |(module, interner)| {
            let res = converge_module(module, interner, &cfg).expect("converge_module");
            black_box(res.stats.converged_funcs)
        },
    )?;
    assert_report_ok(&r_conv, BytesExpectation::MustAllocate)?;

    let r_ver = check_scaling(
        "verify_converge_cert_32_to_256_pairs",
        32,
        3,
        |n| {
            let (before, interner) = build_scaling_module(n).expect("build scaling module");
            let res = converge_module(&before, &interner, &cfg).expect("converge");
            (before, res.module, res.cert, interner)
        },
        |(before, after, cert, interner)| {
            verify_converge_cert(before, after, cert, interner).expect("verify_converge_cert");
            black_box(cert.steps.len())
        },
    )?;
    assert_report_ok(&r_ver, BytesExpectation::MustAllocate)?;

    // Quadratic negative control MUST fail `WorkLimitExceeded`.
    let neg_quad = check_scaling(
        "converge_quadratic_neg_control",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i.wrapping_mul(j)) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // `ExpectZero` negative control MUST reject allocation.
    let neg_alloc = check_scaling(
        "converge_expect_zero_neg_control",
        64,
        3,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
