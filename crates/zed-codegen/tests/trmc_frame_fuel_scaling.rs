//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`)
//! for Pillars 2 & 3:
//! 1. Single-pass Value-Hole TRMC native JIT execution (`n = 512 -> 4_096`,
//!    `<= 9.0x` RetiredInstructions & heap bytes, `MustAllocate`, `live_objects() == 0`).
//! 2. Native stack `FrameCallable` invocation loop (`n = 1_024 -> 8_192`,
//!    `<= 9.0x` RetiredInstructions, **`0 -> 0` B `ExpectZero`**).
//! 3. Native `@fuel(n)` countdown loop (`n = 1_024 -> 8_192`,
//!    `<= 9.0x` RetiredInstructions, **`0 -> 0` B `ExpectZero`**).
//! 4. Quadratic work negative control AND `ExpectZero` allocation negative control.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_codegen::{AtomTable, FuelLimits, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirType, lower_trmc_module, plan_module_rc,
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
fn f_unit() -> EdgeFact {
    EdgeFact::typed(ZirType::Unit)
}
fn f_unk() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}
fn f_tup2() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Unknown]))
}
fn f_fn1() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    })
}

fn emit_i64(b: &mut ModuleBuilder, r: RegionId, v: i64) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_const(r, ConstVal::Int(Int::from(v)), f_int(), sp())?
        .1)
}

fn assert_report_ok(rep: &ScalingReport, expect_bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[trmc_frame_fuel_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
        "{}: work_ratio {:.2}x exceeded {:.1}x ({} -> {})",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO,
        rep.work_small,
        rep.work_large
    );
    if expect_bytes == BytesExpectation::MustAllocate {
        let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
        assert!(
            br <= PREFERRED_RATIO,
            "{}: bytes_ratio {:.2}x exceeded {:.1}x ({} -> {})",
            rep.name,
            br,
            PREFERRED_RATIO,
            rep.bytes_small,
            rep.bytes_large
        );
    }
    Ok(())
}

fn build_trmc_list_jit(atoms: AtomTable) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(
        interner.intern("trmc_bench"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let n = ps[0];
    let c0 = emit_i64(&mut b, body, 0)?;
    let le0 = b.emit_prim(body, PrimOp::Le, &[n, c0], f_bool(), sp())?.1;
    let (base_r, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let u = b.emit_const(base_r, ConstVal::Unit, f_unit(), sp())?.1;
    b.set_region_results(base_r, &[u])?;
    let (step_r, sps) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let sn = sps[0];
    let one = emit_i64(&mut b, step_r, 1)?;
    let dec = b
        .emit_prim(step_r, PrimOp::Sub, &[sn, one], f_int(), sp())?
        .1;
    let (_, rec) = b.emit_apply(step_r, ApplyTarget::Direct(fid), &[dec], &[f_unk()], sp())?;
    let pair = b
        .emit_prim(step_r, PrimOp::TupleMake, &[sn, rec[0]], f_tup2(), sp())?
        .1;
    b.set_region_results(step_r, &[pair])?;
    let (_, gout) = b.emit_gamma(body, le0, &[n], &[step_r, base_r], &[f_unk()], sp())?;
    b.set_region_results(body, &[gout[0]])?;
    b.set_entry(fid);
    let (after, _) = lower_trmc_module(&b.finish())?;
    let rc = plan_module_rc(&after)?;
    let jit = JitModule::compile(
        &after,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    Ok((jit, fid))
}

fn build_frame_callable_jit(atoms: AtomTable) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, fbody, fps) = b.begin_function(
        interner.intern("frame_bench"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let z0 = emit_i64(&mut b, fbody, 0)?;
    let (tbody, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (k, acc) = (tp[0], tp[1]);
    let (lbody, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let s = b
        .emit_prim(lbody, PrimOp::Add, &[lp[0], lp[1]], f_int(), sp())?
        .1;
    b.set_region_results(lbody, &[s])?;
    let lam = b.emit_lambda(tbody, lbody, 1, 1, &[k], f_fn1(), sp())?.1;
    let (_, called) = b.emit_apply(tbody, ApplyTarget::Indirect, &[lam, acc], &[f_int()], sp())?;
    let one = emit_i64(&mut b, tbody, 1)?;
    let next_k = b.emit_prim(tbody, PrimOp::Sub, &[k, one], f_int(), sp())?.1;
    let zero = emit_i64(&mut b, tbody, 0)?;
    let cont = b
        .emit_prim(tbody, PrimOp::Gt, &[next_k, zero], f_bool(), sp())?
        .1;
    b.set_region_results(tbody, &[cont, next_k, called[0]])?;
    let (_, tout) = b.emit_theta(fbody, tbody, &[fps[0], z0], &[f_int(), f_int()], sp())?;
    b.set_region_results(fbody, &[tout[1]])?;
    b.set_entry(fid);
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    assert_eq!(jit.frame_callables_lowered(), 1);
    Ok((jit, fid))
}

fn build_fuel_countdown_jit(atoms: AtomTable) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(
        interner.intern("fuel_bench"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let n = ps[0];
    let c0 = emit_i64(&mut b, body, 0)?;
    let le0 = b.emit_prim(body, PrimOp::Le, &[n, c0], f_bool(), sp())?.1;
    let (br_done, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let c1 = emit_i64(&mut b, br_done, 1)?;
    b.set_region_results(br_done, &[c1])?;
    let (br_rec, rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let one = emit_i64(&mut b, br_rec, 1)?;
    let dec = b
        .emit_prim(br_rec, PrimOp::Sub, &[rp[0], one], f_int(), sp())?
        .1;
    let (_, tc) = b.emit_apply(br_rec, ApplyTarget::Direct(fid), &[dec], &[f_int()], sp())?;
    b.set_region_results(br_rec, &[tc[0]])?;
    let (_, gout) = b.emit_gamma(body, le0, &[n], &[br_rec, br_done], &[f_int()], sp())?;
    b.set_region_results(body, &[gout[0]])?;
    b.set_entry(fid);
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let fuel = FuelLimits::new().with_limit(fid, 100_000);
    let jit = JitModule::compile_with_fuel(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
        &fuel,
    )?;
    Ok((jit, fid))
}

fn build_frame_callable_65_cap_jit(
    atoms: AtomTable,
) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, fbody, fps) = b.begin_function(
        interner.intern("frame_bench_65cap"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let z0 = emit_i64(&mut b, fbody, 0)?;
    let mut caps = Vec::with_capacity(65);
    for i in 1..=65i64 {
        caps.push(emit_i64(&mut b, fbody, i)?);
    }
    let (tbody, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (k, acc) = (tp[0], tp[1]);
    let mut lspecs = Vec::with_capacity(66);
    for _ in 0..66 {
        lspecs.push(ParamSpec::new(f_int()));
    }
    let (lbody, lp) = b.create_region(RegionKind::Lambda, &lspecs)?;
    let s1 = b
        .emit_prim(lbody, PrimOp::Add, &[lp[0], lp[64]], f_int(), sp())?
        .1;
    let s2 = b
        .emit_prim(lbody, PrimOp::Add, &[s1, lp[65]], f_int(), sp())?
        .1;
    b.set_region_results(lbody, &[s2])?;
    let lam = b.emit_lambda(tbody, lbody, 1, 1, &caps, f_fn1(), sp())?.1;
    let (_, called) = b.emit_apply(tbody, ApplyTarget::Indirect, &[lam, acc], &[f_int()], sp())?;
    let one = emit_i64(&mut b, tbody, 1)?;
    let next_k = b.emit_prim(tbody, PrimOp::Sub, &[k, one], f_int(), sp())?.1;
    let zero = emit_i64(&mut b, tbody, 0)?;
    let cont = b
        .emit_prim(tbody, PrimOp::Gt, &[next_k, zero], f_bool(), sp())?
        .1;
    b.set_region_results(tbody, &[cont, next_k, called[0]])?;
    let (_, tout) = b.emit_theta(fbody, tbody, &[fps[0], z0], &[f_int(), f_int()], sp())?;
    b.set_region_results(fbody, &[tout[1]])?;
    b.set_entry(fid);
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    assert_eq!(jit.frame_callables_lowered(), 1);
    Ok((jit, fid))
}

#[test]
fn trmc_frame_callable_and_fuel_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let (trmc_jit, trmc_fid) = build_trmc_list_jit(atoms)?;
    let (frame_jit, frame_fid) = build_frame_callable_jit(atoms)?;
    let (frame65_jit, frame65_fid) = build_frame_callable_65_cap_jit(atoms)?;
    let (fuel_jit, fuel_fid) = build_fuel_countdown_jit(atoms)?;

    // 1. Single-pass Value-Hole TRMC native JIT (`512 -> 4_096`, `MustAllocate`, 0 leaks).
    // Uses a fresh `RtContext` per iteration so Wave O3-A's `Tuple2Slab` reuse across warmup
    // does not mask the true `O(n)` TRMC allocation; returns `ctx` to keep Drop outside PMU.
    let r_trmc = check_scaling_fresh(
        "jit_value_hole_trmc_single_pass_512_to_4096",
        512,
        3,
        |n| (OwnedWord::int(n as i64), RtContext::default()),
        |(arg, mut ctx)| {
            let out = trmc_jit
                .call_func_owned(trmc_fid, &mut ctx, &[&arg])
                .expect("TRMC JIT call must succeed");
            ctx.heap.release(out).expect("release TRMC output");
            assert_eq!(ctx.heap.live_objects(), 0);
            (black_box(arg.as_int().unwrap_or(0)), ctx)
        },
    )?;
    assert_report_ok(&r_trmc, BytesExpectation::MustAllocate)?;

    // 2. Stack `FrameCallable` invocation loop (`1_024 -> 8_192`, `0 -> 0` B `ExpectZero`!).
    let frame_ctx = RefCell::new(RtContext::default());
    let r_frame = check_scaling(
        "jit_frame_callable_zero_alloc_1024_to_8192",
        1_024,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut ctx = frame_ctx.borrow_mut();
            let out = frame_jit
                .call_func_owned(frame_fid, &mut ctx, &[arg])
                .expect("FrameCallable JIT call must succeed");
            let v = out.as_int().expect("FrameCallable must return int");
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    assert_report_ok(&r_frame, BytesExpectation::ExpectZero)?;

    // 2b. Unbounded 65-capture stack `FrameCallable` loop (`1_024 -> 8_192`, `0 -> 0` B `ExpectZero`!).
    let frame65_ctx = RefCell::new(RtContext::default());
    let r_frame65 = check_scaling(
        "jit_frame_callable_65cap_zero_alloc_1024_to_8192",
        1_024,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut ctx = frame65_ctx.borrow_mut();
            let out = frame65_jit
                .call_func_owned(frame65_fid, &mut ctx, &[arg])
                .expect("65-capture FrameCallable JIT call must succeed");
            let v = out
                .as_int()
                .expect("65-capture FrameCallable must return int");
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    assert_report_ok(&r_frame65, BytesExpectation::ExpectZero)?;

    // 3. Runtime `@fuel(n)` countdown loop (`1_024 -> 8_192`, `0 -> 0` B `ExpectZero`!).
    let fuel_ctx = RefCell::new(RtContext::default());
    let r_fuel = check_scaling(
        "jit_runtime_fuel_countdown_zero_alloc_1024_to_8192",
        1_024,
        3,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut ctx = fuel_ctx.borrow_mut();
            let out = fuel_jit
                .call_func_owned(fuel_fid, &mut ctx, &[arg])
                .expect("fuel JIT call must succeed");
            assert_eq!(out.as_int(), Some(1));
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(1i64)
        },
    )?;
    assert_report_ok(&r_fuel, BytesExpectation::ExpectZero)?;

    // 4. Quadratic work negative control -> MUST fail `WorkLimitExceeded`.
    let neg_quad = check_scaling(
        "trmc_frame_fuel_quadratic_neg_control",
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

    // 5. `ExpectZero` negative control -> MUST reject heap allocation (`UnexpectedAllocation`).
    let neg_alloc_rep = check_scaling(
        "frame_fuel_expect_zero_neg_control",
        64,
        3,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 6. `R4-R4-U1` (`O-B3`): `trmc_validate` on shifted carried-parameter chain `P = 32 -> 256`
    //    must scale linearly (`<= 9.0x` work & bytes, zero Cranelift noise via static reject).
    let r_trmc_shift = check_scaling(
        "trmc_validate_shifted_carried_params_32_to_256",
        32,
        3,
        |p_count| {
            build_trmc_shifted_params_module(p_count)
                .expect("shifted carried-param ZIR fixture must build")
        },
        |(m, rc)| {
            let err = JitModule::compile(
                m,
                rc,
                JitConfig {
                    opt_level: OptLevel::Fast,
                    enable_proof_opts: false,
                    atoms,
                },
            );
            assert!(err.is_err());
            black_box(err.is_err())
        },
    )?;
    assert_report_ok(&r_trmc_shift, BytesExpectation::MustAllocate)?;
    Ok(())
}

fn build_trmc_shifted_params_module(
    p_count: usize,
) -> Result<(zed_zir::ZirModule, zed_zir::ModuleRcPlan), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, _) = b.begin_function(interner.intern("trmc_shift"), &[], true, sp())?;
    let mut inits = Vec::with_capacity(p_count);
    let mut specs = Vec::with_capacity(p_count);
    let mut out_facts = Vec::with_capacity(p_count);
    inits.push(b.emit_const(body, ConstVal::Unit, f_unit(), sp())?.1);
    specs.push(ParamSpec::new(f_unk()));
    out_facts.push(f_unk());
    for _ in 1..p_count {
        inits.push(emit_i64(&mut b, body, 0)?);
        specs.push(ParamSpec::new(f_unk()));
        out_facts.push(f_unk());
    }
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &specs)?;
    let t0 = emit_i64(&mut b, tb, 0)?;
    let h1 = emit_i64(&mut b, tb, 1)?;
    let ub = b.emit_const(tb, ConstVal::Unit, f_unit(), sp())?.1;
    let stop = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?.1;
    // Non-hole slot 0 reads the tail of the `P`-hop shift chain (`tp[p_count - 1]`).
    let c = b
        .emit_prim(
            tb,
            PrimOp::BoxAllocZeroed,
            &[t0, tp[p_count - 1], ub],
            f_unk(),
            sp(),
        )?
        .1;
    let _ = b.emit_prim(tb, PrimOp::IsAnyAtom, &[c], f_bool(), sp())?;
    let _ = b.emit_prim(tb, PrimOp::WriteHoleSlot, &[tp[0], h1, c], f_unk(), sp())?;
    let mut res = Vec::with_capacity(p_count + 1);
    res.push(stop);
    res.push(c);
    res.push(c);
    for &p in &tp[1..p_count - 1] {
        res.push(p);
    }
    b.set_region_results(tb, &res)?;
    let (_, to) = b.emit_theta(body, tb, &inits, &out_facts, sp())?;
    b.set_region_results(body, &[to[0]])?;
    b.set_entry(fid);
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc))
}
