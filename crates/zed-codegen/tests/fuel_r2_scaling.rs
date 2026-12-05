//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `R4-R2-T3b` (`FuelLimits` `O(1)` insert/lookup and zero-allocation native
//! mutual-recursion SCC stack fuel countdown, `0` `unsafe`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_codegen::{AtomTable, FuelLimits, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::RtContext;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestResult = Result<(), Box<dyn Error>>;

fn assert_report_ok(rep: &ScalingReport, bytes: BytesExpectation) -> TestResult {
    eprintln!(
        "{}: metric={:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(bytes)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{}: work_ratio {:.2}x exceeded preferred {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if bytes == BytesExpectation::MustAllocate {
        let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
        assert!(
            br <= PREFERRED_RATIO,
            "{}: bytes_ratio {:.2}x exceeded preferred {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

/// Builds a mutually recursive `ping <-> pong` SCC (`FuncId(0)` and `FuncId(1)`)
/// driven by `main()` (`FuncId(2)`) calling `ping(hops)` under a shared
/// zero-alloc native stack fuel counter.
fn build_mutual_scc_module(
    hops: i64,
) -> Result<(ZirModule, AtomTable, FuelLimits), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let ping_sym = interner.intern("ping");
    let pong_sym = interner.intern("pong");
    let main_sym = interner.intern("main");
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let mut b = ModuleBuilder::new();
    let (ping_fid, ping_body, ping_ps) =
        b.begin_function(ping_sym, &[ParamSpec::new(int_f.clone())], true, span)?;
    let (pong_fid, pong_body, pong_ps) =
        b.begin_function(pong_sym, &[ParamSpec::new(int_f.clone())], true, span)?;

    for &(body, p_n, peer_fid) in &[
        (ping_body, ping_ps[0], pong_fid),
        (pong_body, pong_ps[0], ping_fid),
    ] {
        let zero = b
            .emit_const(body, ConstVal::Int(Int::from(0)), int_f.clone(), span)?
            .1;
        let is_done = b
            .emit_prim(body, PrimOp::Le, &[p_n, zero], bool_f.clone(), span)?
            .1;
        let (br_rec, br_rec_ps) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let one = b
            .emit_const(br_rec, ConstVal::Int(Int::from(1)), int_f.clone(), span)?
            .1;
        let next_n = b
            .emit_prim(
                br_rec,
                PrimOp::Sub,
                &[br_rec_ps[0], one],
                int_f.clone(),
                span,
            )?
            .1;
        let rec_out = b
            .emit_apply(
                br_rec,
                ApplyTarget::Direct(peer_fid),
                &[next_n],
                std::slice::from_ref(&int_f),
                span,
            )?
            .1[0];
        b.set_region_results(br_rec, &[rec_out])?;

        let (br_done, _) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let ret0 = b
            .emit_const(br_done, ConstVal::Int(Int::from(0)), int_f.clone(), span)?
            .1;
        b.set_region_results(br_done, &[ret0])?;

        let g_out = b
            .emit_gamma(
                body,
                is_done,
                &[p_n],
                &[br_rec, br_done],
                std::slice::from_ref(&int_f),
                span,
            )?
            .1[0];
        b.set_region_results(body, &[g_out])?;
    }

    let (main_fid, main_body, _) = b.begin_function(main_sym, &[], true, span)?;
    let n_val = b
        .emit_const(
            main_body,
            ConstVal::Int(Int::from(hops)),
            int_f.clone(),
            span,
        )?
        .1;
    let m_out = b
        .emit_apply(
            main_body,
            ApplyTarget::Direct(ping_fid),
            &[n_val],
            &[int_f],
            span,
        )?
        .1[0];
    b.set_region_results(main_body, &[m_out])?;
    b.set_entry(main_fid);

    let fuel = FuelLimits::new().with_limit(ping_fid, 100_000);
    Ok((b.finish(), atoms, fuel))
}

#[test]
fn fuel_r2_pmu_1x_to_8x_scaling_and_negative_controls() -> TestResult {
    // 1. `FuelLimits` `1_024 -> 8_192` `O(1)` insert (`MustAllocate`).
    let r_ins = check_scaling(
        "fuel_limits_insert_1024_to_8192",
        1_024,
        3,
        |n| (0..n as u32).map(FuncId).collect::<Vec<_>>(),
        |fids| {
            let mut limits = FuelLimits::new();
            for (i, &fid) in fids.iter().enumerate() {
                limits.insert(fid, (i as u64).saturating_add(1));
            }
            black_box(limits.len())
        },
    )?;
    assert_report_ok(&r_ins, BytesExpectation::MustAllocate)?;

    // 2. `FuelLimits` `1_024 -> 8_192` `O(1)` lookup (`ExpectZero`).
    let r_get = check_scaling(
        "fuel_limits_lookup_zero_alloc_1024_to_8192",
        1_024,
        3,
        |n| {
            let mut limits = FuelLimits::new();
            let fids: Vec<FuncId> = (0..n as u32).map(FuncId).collect();
            for (i, &fid) in fids.iter().enumerate() {
                limits.insert(fid, (i as u64).saturating_add(1));
            }
            (limits, fids)
        },
        |(limits, fids)| {
            let mut acc = 0u64;
            for &fid in fids {
                acc = acc.wrapping_add(limits.limit_of(fid).unwrap_or(0));
            }
            black_box(acc)
        },
    )?;
    assert_report_ok(&r_get, BytesExpectation::ExpectZero)?;

    // 3. Mutual-recursion SCC stack fuel countdown (`1_024 -> 8_192`, `ExpectZero`).
    let r_scc = check_scaling(
        "jit_mutual_scc_fuel_countdown_zero_alloc_1024_to_8192",
        1_024,
        3,
        |n| {
            let (zir, atoms, fuel) = build_mutual_scc_module(n as i64).expect("build scc module");
            let rc = plan_module_rc(&zir).expect("rc plan");
            let cfg = JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms,
            };
            let jit = JitModule::compile_with_fuel(&zir, &rc, cfg, &fuel).expect("jit compile");
            (jit, RefCell::new(RtContext::new(20_000)))
        },
        |(jit, ctx_cell)| {
            let mut ctx = ctx_cell.borrow_mut();
            let w = jit.call_entry_owned(&mut ctx).expect("jit exec");
            let v = w
                .as_ref(&ctx.heap)
                .expect("word ref")
                .as_int()
                .unwrap_or(-1);
            ctx.heap.release(w).expect("release");
            black_box(v)
        },
    )?;
    assert_report_ok(&r_scc, BytesExpectation::ExpectZero)?;

    // 4. Quadratic negative control -> MUST fail `WorkLimitExceeded`.
    let neg_quad = check_scaling(
        "fuel_r2_quadratic_neg_control",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i.wrapping_mul(j)) ^ 7);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // 5. `ExpectZero` negative control -> MUST fail `UnexpectedAllocation`.
    let neg_alloc = check_scaling(
        "fuel_r2_expect_zero_neg_control",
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
