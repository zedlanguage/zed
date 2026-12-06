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
use zed_rt::{FuelScopeStack, OwnedWord, RtContext};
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
    run_fuel_sites_per_function_1x_to_8x()?;
    run_post_trip_early_exit_o1_benchmark()?;
    run_fuel_scope_stack_overflow_scaling()
}

/// Builds a single fueled function containing `site_count` sequential intra-SCC
/// recursive call sites inside an `else` branch (`R4-R3-U4` `#1077` benchmark).
fn build_many_fueled_sites_module(
    site_count: usize,
) -> Result<(ZirModule, zed_zir::ModuleRcPlan, AtomTable, FuelLimits), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(
        interner.intern("many_sites"),
        &[ParamSpec::new(int_f.clone())],
        true,
        span,
    )?;
    let (_, z0) = b.emit_const(body, ConstVal::Int(Int::zero()), int_f.clone(), span)?;
    let (_, done) = b.emit_prim(body, PrimOp::Le, &[ps[0], z0], bool_f, span)?;
    let (br_done, _) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, z_ret) = b.emit_const(br_done, ConstVal::Int(Int::zero()), int_f.clone(), span)?;
    b.set_region_results(br_done, &[z_ret])?;

    let (br_rec, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, arg0) = b.emit_const(br_rec, ConstVal::Int(Int::zero()), int_f.clone(), span)?;
    let mut acc = arg0;
    for _ in 0..site_count {
        let (_, call_out) = b.emit_apply(
            br_rec,
            ApplyTarget::Direct(fid),
            &[arg0],
            std::slice::from_ref(&unk_f),
            span,
        )?;
        let (_, next_acc) = b.emit_prim(
            br_rec,
            PrimOp::Add,
            &[acc, call_out[0]],
            unk_f.clone(),
            span,
        )?;
        acc = next_acc;
    }
    b.set_region_results(br_rec, &[acc])?;
    let (_, gout) = b.emit_gamma(
        body,
        done,
        &[ps[0]],
        &[br_rec, br_done],
        std::slice::from_ref(&unk_f),
        span,
    )?;
    b.set_region_results(body, &gout)?;
    b.set_entry(fid);
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    let fuel = FuelLimits::new().with_limit(fid, 100);
    Ok((zir, rc, atoms, fuel))
}

/// Builds a single fueled function containing `site_count` fueled intra-SCC call
/// sites distributed across `branch_count` sibling `Gamma` branches (`R4-R3-U4`
/// `400 -> 3,200` scaling workload keeping Cranelift dominator depth bounded).
fn build_branched_fueled_sites_module(
    site_count: usize,
    branch_count: usize,
) -> Result<(ZirModule, zed_zir::ModuleRcPlan, AtomTable, FuelLimits), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(
        interner.intern("many_sites_branched"),
        &[ParamSpec::new(int_f.clone())],
        true,
        span,
    )?;
    let per_br = (site_count / branch_count).max(1);
    let mut branches = Vec::with_capacity(branch_count + 1);
    let (br_done, _) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, z_ret) = b.emit_const(br_done, ConstVal::Int(Int::zero()), int_f.clone(), span)?;
    b.set_region_results(br_done, &[z_ret])?;
    branches.push(br_done);
    for _ in 0..branch_count {
        let (br, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let (_, arg0) = b.emit_const(br, ConstVal::Int(Int::zero()), int_f.clone(), span)?;
        let mut acc = arg0;
        for _ in 0..per_br {
            let (_, call_out) = b.emit_apply(
                br,
                ApplyTarget::Direct(fid),
                &[arg0],
                std::slice::from_ref(&unk_f),
                span,
            )?;
            let (_, next_acc) =
                b.emit_prim(br, PrimOp::Add, &[acc, call_out[0]], unk_f.clone(), span)?;
            acc = next_acc;
        }
        b.set_region_results(br, &[acc])?;
        branches.push(br);
    }
    let (_, gout) = b.emit_gamma(
        body,
        ps[0],
        &[ps[0]],
        &branches,
        std::slice::from_ref(&unk_f),
        span,
    )?;
    b.set_region_results(body, &gout)?;
    b.set_entry(fid);
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    let fuel = FuelLimits::new().with_limit(fid, 100);
    Ok((zir, rc, atoms, fuel))
}

fn run_fuel_sites_per_function_1x_to_8x() -> TestResult {
    let (z0, rc0, a0, f0) = build_many_fueled_sites_module(8)?;
    let cfg0 = JitConfig {
        opt_level: OptLevel::Fast,
        enable_proof_opts: false,
        atoms: a0,
    };
    let _ = JitModule::compile_with_fuel(&z0, &rc0, cfg0, &f0)?;

    // 1. Exact `400 -> 3,200` fueled sites in ONE single function (`16` Gamma arms):
    //    reverting `FuelRcLedger` to root-to-site replay blows up `> 40x` (scanning all
    //    preceding branches on every site), while incremental ledger stays linear `<= 9.0x`.
    let rep_400 = check_scaling(
        "fuel_sites_per_function_400_to_3200",
        400,
        3,
        |n| build_branched_fueled_sites_module(n, 16).ok(),
        |slot| {
            let Some((zir, rc, atoms, fuel)) = slot else {
                return 0usize;
            };
            let cfg = JitConfig {
                opt_level: OptLevel::Fast,
                enable_proof_opts: false,
                atoms: *atoms,
            };
            match JitModule::compile_with_fuel(zir, rc, cfg, fuel) {
                Ok(jit) => black_box(jit.frame_callables_lowered() + 1),
                Err(_) => 0usize,
            }
        },
    )?;
    assert_report_ok(&rep_400, BytesExpectation::MustAllocate)?;

    // 2. Single flat sequential region (`64 -> 512`, 8x) keeping dominator depth below
    //    Cranelift's `regalloc2::CFGInfo::dominates` pathology while killing root replay.
    let rep_flat = check_scaling(
        "fuel_sites_per_function_flat_64_to_512",
        64,
        3,
        |n| build_many_fueled_sites_module(n).ok(),
        |slot| {
            let Some((zir, rc, atoms, fuel)) = slot else {
                return 0usize;
            };
            let cfg = JitConfig {
                opt_level: OptLevel::Fast,
                enable_proof_opts: false,
                atoms: *atoms,
            };
            match JitModule::compile_with_fuel(zir, rc, cfg, fuel) {
                Ok(jit) => black_box(jit.frame_callables_lowered() + 1),
                Err(_) => 0usize,
            }
        },
    )?;
    assert_report_ok(&rep_flat, BytesExpectation::MustAllocate)?;
    Ok(())
}

struct PostTripModule {
    zir: ZirModule,
    atoms: AtomTable,
    fuel: FuelLimits,
    make_cb_fid: FuncId,
    g_fid: FuncId,
}

/// Builds a ZIR module (`R4-R7-U4`, `#1077`) where `@fuel(2) g(cb, n, iters)`
/// re-enters via an unfueled external helper `ap(cb, n - 1, iters)` and then
/// calls an unfueled `Theta` loop `burn(iters)` AFTER `ap` returns.
///
/// With `emit_post_non_scc_fuel_check` active, `g` aborts immediately after `ap`
/// trips fuel without executing `burn(iters)` (`~1.00x <= 1.5x`, `0 -> 0 B`).
/// Disabling `emit_post_non_scc_fuel_check` executes `burn(iters)` on every
/// active frame (`~8.0x >> 1.5x`), deterministically killing the revert.
fn build_post_trip_early_exit_module() -> Result<PostTripModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::typed(ZirType::Unknown);

    let mut b = ModuleBuilder::new();

    // 1. Unfueled `burn(iters: int) -> int`: counts `iters` down to 0 in a Theta loop.
    let (burn_fid, burn_body, burn_ps) = b.begin_function(
        interner.intern("burn"),
        &[ParamSpec::new(int_f.clone())],
        true,
        span,
    )?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, one_t) = b.emit_const(tb, ConstVal::Int(Int::from(1)), int_f.clone(), span)?;
    let (_, z_t) = b.emit_const(tb, ConstVal::Int(Int::zero()), int_f.clone(), span)?;
    let (_, next_i) = b.emit_prim(tb, PrimOp::Sub, &[tp[0], one_t], int_f.clone(), span)?;
    let (_, next_a) = b.emit_prim(tb, PrimOp::Add, &[tp[1], one_t], int_f.clone(), span)?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Gt, &[next_i, z_t], bool_f.clone(), span)?;
    b.set_region_results(tb, &[cont, next_i, next_a])?;
    let (_, z_init) = b.emit_const(burn_body, ConstVal::Int(Int::zero()), int_f.clone(), span)?;
    let (_, th_out) = b.emit_theta(
        burn_body,
        tb,
        &[burn_ps[0], z_init],
        &[int_f.clone(), int_f.clone()],
        span,
    )?;
    b.set_region_results(burn_body, &[th_out[1]])?;

    // 2. Unfueled `ap(cb, n, iters)`: indirect callback call (stays outside `g`'s SCC).
    let (ap_fid, ap_body, ap_ps) = b.begin_function(
        interner.intern("ap"),
        &[
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        span,
    )?;
    let (_, ap_out) = b.emit_apply(
        ap_body,
        ApplyTarget::Indirect,
        &[ap_ps[0], ap_ps[0], ap_ps[1], ap_ps[2]],
        std::slice::from_ref(&unk_f),
        span,
    )?;
    b.set_region_results(ap_body, &ap_out)?;

    // 3. Fueled `@fuel(2) g(cb, n, iters)`: calls `ap(cb, n - 1, iters)` then `burn(iters)`.
    let (g_fid, g_body, g_ps) = b.begin_function(
        interner.intern("g"),
        &[
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        span,
    )?;
    let (_, z_g) = b.emit_const(g_body, ConstVal::Int(Int::zero()), int_f.clone(), span)?;
    let (_, is_done) = b.emit_prim(g_body, PrimOp::Le, &[g_ps[1], z_g], bool_f, span)?;
    let br_params = [
        ParamSpec::new(unk_f.clone()),
        ParamSpec::new(int_f.clone()),
        ParamSpec::new(int_f.clone()),
    ];
    let (br_rec, rp) = b.create_region(RegionKind::GammaBranch, &br_params)?;
    let (_, one_r) = b.emit_const(br_rec, ConstVal::Int(Int::from(1)), int_f.clone(), span)?;
    let (_, n_m1) = b.emit_prim(br_rec, PrimOp::Sub, &[rp[1], one_r], int_f.clone(), span)?;
    let (_, r1) = b.emit_apply(
        br_rec,
        ApplyTarget::Direct(ap_fid),
        &[rp[0], n_m1, rp[2]],
        std::slice::from_ref(&unk_f),
        span,
    )?;
    let (_, r2) = b.emit_apply(
        br_rec,
        ApplyTarget::Direct(burn_fid),
        &[rp[2]],
        std::slice::from_ref(&int_f),
        span,
    )?;
    let (_, sum) = b.emit_prim(br_rec, PrimOp::Add, &[r1[0], r2[0]], unk_f.clone(), span)?;
    b.set_region_results(br_rec, &[sum])?;

    let (br_done, _) = b.create_region(RegionKind::GammaBranch, &br_params)?;
    let (_, z_done) = b.emit_const(br_done, ConstVal::Int(Int::zero()), int_f.clone(), span)?;
    b.set_region_results(br_done, &[z_done])?;

    let (_, g_out) = b.emit_gamma(
        g_body,
        is_done,
        &[g_ps[0], g_ps[1], g_ps[2]],
        &[br_rec, br_done],
        std::slice::from_ref(&unk_f),
        span,
    )?;
    b.set_region_results(g_body, &g_out)?;

    // 4. Unfueled `make_cb()`: constructs a zero-capture closure forwarding directly to `g`.
    let (make_cb_fid, mc_body, _) =
        b.begin_function(interner.intern("make_cb"), &[], true, span)?;
    let (lam_reg, lp) = b.create_region(RegionKind::Lambda, &br_params)?;
    let (_, l_out) = b.emit_apply(
        lam_reg,
        ApplyTarget::Direct(g_fid),
        &[lp[0], lp[1], lp[2]],
        std::slice::from_ref(&unk_f),
        span,
    )?;
    b.set_region_results(lam_reg, &l_out)?;
    let (_, clo) = b.emit_lambda(mc_body, lam_reg, 3, 1, &[], unk_f, span)?;
    b.set_region_results(mc_body, &[clo])?;

    b.set_entry(make_cb_fid);
    let fuel = FuelLimits::new().with_limit(g_fid, 2);
    Ok(PostTripModule {
        zir: b.finish(),
        atoms,
        fuel,
        make_cb_fid,
        g_fid,
    })
}

fn run_post_trip_early_exit_o1_benchmark() -> TestResult {
    let m = build_post_trip_early_exit_module()?;
    let rc = plan_module_rc(&m.zir)?;
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: m.atoms,
    };
    let jit = JitModule::compile_with_fuel(&m.zir, &rc, cfg, &m.fuel)?;
    let rep = check_scaling(
        "jit_post_trip_early_exit_o1_zero_alloc_50000_to_400000",
        50_000,
        3,
        |n| {
            let mut ctx = RtContext::new(20_000);
            let cb = jit.call_func_owned(m.make_cb_fid, &mut ctx, &[]).ok()?;
            let depth = OwnedWord::int(6);
            let iters = OwnedWord::int(n as i64);
            Some((RefCell::new(ctx), cb, depth, iters))
        },
        |slot| {
            let Some((ctx_cell, cb, depth, iters)) = slot else {
                return u32::MAX;
            };
            let mut ctx = ctx_cell.borrow_mut();
            let atom = match jit.call_func_owned(m.g_fid, &mut ctx, &[cb, depth, iters]) {
                Ok(w) => {
                    let a = w
                        .as_ref(&ctx.heap)
                        .ok()
                        .and_then(|r| r.as_atom())
                        .unwrap_or(u32::MAX);
                    let _ = ctx.heap.release(w);
                    a
                }
                Err(_) => u32::MAX,
            };
            assert_eq!(atom, m.atoms.fuel_exhausted);
            black_box(atom)
        },
    )?;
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
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

/// Verifies `FuelScopeStack` deep nesting beyond `INLINE_FUEL_DEPTH` (`1,024 -> 8,192`
/// distinct SCCs) scales linearly in `O(D)` (`<= 9.0x` work & bytes) via the open-addressed
/// `OverflowIndex`, catching any revert to `O(D^2)` linear overflow scanning (`~64x >> 10.5x`, `R4-R7-U2`).
fn run_fuel_scope_stack_overflow_scaling() -> TestResult {
    let rep = check_scaling(
        "fuel_scope_stack_overflow_1024_to_8192",
        1_024,
        3,
        |n| (0..n as u32).collect::<Vec<u32>>(),
        |sccs| {
            let mut st = FuelScopeStack::new();
            let mut acc = 0usize;
            for &scc in sccs {
                let slot = 0x10_0000 + (scc as usize) * 16;
                acc = acc.wrapping_add(st.enter(scc, slot));
            }
            for &scc in sccs {
                let probe = 0x90_0000 + (scc as usize) * 16;
                acc = acc.wrapping_add(st.enter(scc, probe));
            }
            for &scc in sccs.iter().rev() {
                st.exit(scc);
            }
            black_box((st, acc))
        },
    )?;
    assert_report_ok(&rep, BytesExpectation::MustAllocate)?;
    Ok(())
}
