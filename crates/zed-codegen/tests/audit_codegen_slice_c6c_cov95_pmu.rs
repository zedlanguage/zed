//! Soundness regressions, `live_objects() == 0` checks, and Core-0 Hardware-PMU
//! `1x -> 8x` scaling + fail-closed negative controls for `crates/zed-codegen`
//! Slice C6C (`ssa_ctrl/gamma/lower/restitute/theta/ump`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_allocating,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, ModuleRcPlan, ParBoolOp,
    ParamSpec, PrimOp, RegionKind, ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn int_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn bounded_i64(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn compile_jit(
    zir: &ZirModule,
    atoms: AtomTable,
    opt_level: OptLevel,
) -> Result<JitModule, Box<dyn Error>> {
    let rc = plan_module_rc(zir)?;
    let cfg = JitConfig {
        opt_level,
        enable_proof_opts: true,
        atoms,
    };
    Ok(JitModule::compile(zir, &rc, cfg)?)
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[slice-c6c-pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

/// Builds a `Theta` loop computing `sum_{i=0..n} ((i * 3 + 7) % 97)` with zero heap allocs.
fn build_theta_arith_module() -> Result<(ZirModule, AtomTable, FuncId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let n_f = bounded_i64(0, 1_000_000);
    let i_f = bounded_i64(0, 1_000_001);
    let acc_f = bounded_i64(0, 1_000_000_000);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let sym = interner.intern("theta_arith_c6c");
    let (fid, reg, ps) = b.begin_function(sym, &[ParamSpec::new(n_f.clone())], true, sp)?;
    b.set_entry(fid);
    let (_, z0) = b.emit_const(reg, ConstVal::Int(Int::from(0)), i_f.clone(), sp)?;
    let (_, a0) = b.emit_const(reg, ConstVal::Int(Int::from(0)), acc_f.clone(), sp)?;

    let (body, bp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(i_f.clone()),
            ParamSpec::new(acc_f.clone()),
            ParamSpec::new(n_f.clone()),
        ],
    )?;
    let (iv, acc, lim) = (bp[0], bp[1], bp[2]);
    let (_, c1) = b.emit_const(body, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
    let (_, c3) = b.emit_const(body, ConstVal::Int(Int::from(3)), bounded_i64(3, 3), sp)?;
    let (_, c7) = b.emit_const(body, ConstVal::Int(Int::from(7)), bounded_i64(7, 7), sp)?;
    let (_, c97) = b.emit_const(body, ConstVal::Int(Int::from(97)), bounded_i64(97, 97), sp)?;
    let (_, prod) = b.emit_prim(body, PrimOp::Mul, &[iv, c3], bounded_i64(0, 3_000_003), sp)?;
    let (_, shifted) = b.emit_prim(
        body,
        PrimOp::Add,
        &[prod, c7],
        bounded_i64(7, 3_000_010),
        sp,
    )?;
    let (_, rem) = b.emit_prim(body, PrimOp::Mod, &[shifted, c97], bounded_i64(0, 96), sp)?;
    let (_, acc_next) = b.emit_prim(body, PrimOp::Add, &[acc, rem], acc_f.clone(), sp)?;
    let (_, iv_next) = b.emit_prim(body, PrimOp::Add, &[iv, c1], i_f.clone(), sp)?;
    let (_, cont) = b.emit_prim(body, PrimOp::Lt, &[iv_next, lim], bool_f, sp)?;
    b.set_region_results(body, &[cont, iv_next, acc_next, lim])?;

    let (_, touts) = b.emit_theta(reg, body, &[z0, a0, ps[0]], &[i_f, acc_f, n_f], sp)?;
    b.set_region_results(reg, &[touts[1]])?;
    Ok((b.finish(), atoms, fid))
}

/// Builds two consecutive identical-predicate Gammas exercising `ssa_gamma_fuse`.
fn build_fused_gamma_module() -> Result<(ZirModule, AtomTable, FuncId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let int_f = bounded_i64(-1_000_000, 1_000_000);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let sym = interner.intern("gamma_fuse_c6c");
    let (fid, reg, ps) = b.begin_function(sym, &[ParamSpec::new(int_f.clone())], true, sp)?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(reg, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
    let (_, pred) = b.emit_prim(reg, PrimOp::Gt, &[ps[0], c0], bool_f, sp)?;

    let (g1_f, p1f) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, k10) = b.emit_const(g1_f, ConstVal::Int(Int::from(10)), bounded_i64(10, 10), sp)?;
    let (_, s1f) = b.emit_prim(g1_f, PrimOp::Add, &[p1f[0], k10], int_f.clone(), sp)?;
    b.set_region_results(g1_f, &[s1f])?;

    let (g1_t, p1t) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, k20) = b.emit_const(g1_t, ConstVal::Int(Int::from(20)), bounded_i64(20, 20), sp)?;
    let (_, s1t) = b.emit_prim(g1_t, PrimOp::Add, &[p1t[0], k20], int_f.clone(), sp)?;
    b.set_region_results(g1_t, &[s1t])?;

    let (_, g1_out) = b.emit_gamma(
        reg,
        pred,
        &[ps[0]],
        &[g1_f, g1_t],
        std::slice::from_ref(&int_f),
        sp,
    )?;

    let (g2_f, p2f) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, k3) = b.emit_const(g2_f, ConstVal::Int(Int::from(3)), bounded_i64(3, 3), sp)?;
    let (_, s2f) = b.emit_prim(g2_f, PrimOp::Mul, &[p2f[0], k3], int_f.clone(), sp)?;
    b.set_region_results(g2_f, &[s2f])?;

    let (g2_t, p2t) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, k5) = b.emit_const(g2_t, ConstVal::Int(Int::from(5)), bounded_i64(5, 5), sp)?;
    let (_, s2t) = b.emit_prim(g2_t, PrimOp::Mul, &[p2t[0], k5], int_f.clone(), sp)?;
    b.set_region_results(g2_t, &[s2t])?;

    let (_, g2_out) = b.emit_gamma(
        reg,
        pred,
        &[g1_out[0]],
        &[g2_f, g2_t],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(reg, &[g2_out[0]])?;
    Ok((b.finish(), atoms, fid))
}

/// Builds a `NodeKind::ParBool` (All / Any) module exercising `ssa_lower_par_bool`.
fn build_par_bool_module(op: ParBoolOp) -> Result<(ZirModule, AtomTable, FuncId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let int_f = bounded_i64(-1000, 1000);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let sym = interner.intern("par_bool_c6c");
    let (fid, reg, ps) = b.begin_function(
        sym,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(reg, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;

    let (br0, p0) = b.create_region(
        RegionKind::ParBoolBranch,
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
    )?;
    let (_, gt0) = b.emit_prim(br0, PrimOp::Gt, &[p0[0], p0[2]], bool_f.clone(), sp)?;
    b.set_region_results(br0, &[gt0])?;

    let (br1, p1) = b.create_region(
        RegionKind::ParBoolBranch,
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
    )?;
    let (_, gt1) = b.emit_prim(br1, PrimOp::Gt, &[p1[1], p1[2]], bool_f.clone(), sp)?;
    b.set_region_results(br1, &[gt1])?;

    let (_, out) = b.emit_par_bool(reg, op, false, &[ps[0], ps[1], c0], &[br0, br1], bool_f, sp)?;
    b.set_region_results(reg, &[out])?;
    Ok((b.finish(), atoms, fid))
}

/// Builds a module with `TupleNew` + `TupleGet` returning an extracted heap element
/// from the region, testing the `ssa_ump_arena` `reg_results` escape guard.
fn build_tuple_escape_module() -> Result<(ZirModule, AtomTable, FuncId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let int_f = int_fact();
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Int,
    ]));

    let sym = interner.intern("tuple_escape_c6c");
    let (fid, reg, ps) = b.begin_function(sym, &[ParamSpec::new(int_f.clone())], true, sp)?;
    b.set_entry(fid);
    let (_, arr) = b.emit_prim(reg, PrimOp::ArrayMake, &[ps[0]], arr_f.clone(), sp)?;
    let (_, tup) = b.emit_prim(reg, PrimOp::TupleMake, &[arr, ps[0]], tup_f, sp)?;
    let (_, got) = b.emit_prim(reg, PrimOp::TupleGet(0), &[tup], arr_f, sp)?;
    let (_, len) = b.emit_prim(reg, PrimOp::ArrayLen, &[got], int_f, sp)?;
    b.set_region_results(reg, &[len])?;
    Ok((b.finish(), atoms, fid))
}

/// Builds a multi-function ZIR module of `n_funcs` functions for SSA lowering scaling.
fn build_multi_func_module(
    n_funcs: usize,
) -> Result<(ZirModule, ModuleRcPlan, AtomTable), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let int_f = bounded_i64(0, 1_000_000);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    for i in 0..n_funcs {
        let sym = interner.intern(&format!("c6c_f_{i}"));
        let (fid, reg, ps) = b.begin_function(
            sym,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
            i == 0,
            sp,
        )?;
        if i == 0 {
            b.set_entry(fid);
        }
        let (_, k) = b.emit_const(
            reg,
            ConstVal::Int(Int::from((i as i64) + 5)),
            int_f.clone(),
            sp,
        )?;
        let (_, sum) = b.emit_prim(reg, PrimOp::Add, &[ps[0], ps[1]], int_f.clone(), sp)?;
        let (_, cmp) = b.emit_prim(reg, PrimOp::Lt, &[sum, k], bool_f.clone(), sp)?;
        let (br_f, pf_v) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let (br_t, pt_v) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let (_, one) = b.emit_const(br_t, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
        let (_, inc) = b.emit_prim(br_t, PrimOp::Add, &[pt_v[0], one], int_f.clone(), sp)?;
        b.set_region_results(br_f, &[pf_v[0]])?;
        b.set_region_results(br_t, &[inc])?;
        let (_, g_outs) = b.emit_gamma(
            reg,
            cmp,
            &[sum],
            &[br_f, br_t],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(reg, &[g_outs[0]])?;
    }
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc, atoms))
}

#[test]
fn slice_c6c_soundness_tuple_escape_and_zero_leaks() -> Result<(), Box<dyn Error>> {
    let (zir, atoms, fid) = build_tuple_escape_module()?;
    let jit_fast = compile_jit(&zir, atoms, OptLevel::Fast)?;
    let jit_speed = compile_jit(&zir, atoms, OptLevel::Speed)?;
    let mut ctx = RtContext::new(4096);
    for x in [0_i64, 1, 7, 42] {
        let a = jit_fast.call_func_owned(fid, &mut ctx, &[&OwnedWord::int(x)])?;
        let b = jit_speed.call_func_owned(fid, &mut ctx, &[&OwnedWord::int(x)])?;
        assert_eq!(a.as_raw_word(), Word::int(1));
        assert_eq!(b.as_raw_word(), Word::int(1));
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}

#[test]
fn slice_c6c_soundness_gamma_fuse_and_par_bool_parity() -> Result<(), Box<dyn Error>> {
    let (gzir, gatoms, gfid) = build_fused_gamma_module()?;
    let g_fast = compile_jit(&gzir, gatoms, OptLevel::Fast)?;
    let g_speed = compile_jit(&gzir, gatoms, OptLevel::Speed)?;
    let mut ctx = RtContext::new(4096);
    for x in [-10_i64, -1, 0, 1, 15] {
        let a = g_fast.call_func_owned(gfid, &mut ctx, &[&OwnedWord::int(x)])?;
        let b = g_speed.call_func_owned(gfid, &mut ctx, &[&OwnedWord::int(x)])?;
        let expected = if x > 0 { (x + 20) * 5 } else { (x + 10) * 3 };
        assert_eq!(a.as_raw_word(), Word::int(expected));
        assert_eq!(b.as_raw_word(), Word::int(expected));
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    for op in [ParBoolOp::And, ParBoolOp::Or] {
        let (pzir, patoms, pfid) = build_par_bool_module(op)?;
        let p_fast = compile_jit(&pzir, patoms, OptLevel::Fast)?;
        let p_speed = compile_jit(&pzir, patoms, OptLevel::Speed)?;
        for (x, y) in [(-1_i64, -1), (-1, 2), (2, -1), (2, 3)] {
            let a = p_fast.call_func_owned(
                pfid,
                &mut ctx,
                &[&OwnedWord::int(x), &OwnedWord::int(y)],
            )?;
            let b = p_speed.call_func_owned(
                pfid,
                &mut ctx,
                &[&OwnedWord::int(x), &OwnedWord::int(y)],
            )?;
            let expected = match op {
                ParBoolOp::And => x > 0 && y > 0,
                ParBoolOp::Or => x > 0 || y > 0,
            };
            assert_eq!(a.as_raw_word(), Word::bool(expected));
            assert_eq!(b.as_raw_word(), Word::bool(expected));
            assert_eq!(ctx.heap.live_objects(), 0);
        }
    }
    Ok(())
}

#[test]
fn slice_c6c_pmu_theta_linear_1x_to_8x() -> Result<(), Box<dyn Error>> {
    let (tzir, tatoms, tfid) = build_theta_arith_module()?;
    let jit = compile_jit(&tzir, tatoms, OptLevel::Speed)?;
    let mut ctx = RtContext::new(4096);
    let rep = check_scaling(
        "c6c_theta_arith_4096_to_32768",
        4096,
        5,
        |n| n,
        |&n| {
            let out = jit
                .call_func_owned(tfid, &mut ctx, &[&OwnedWord::int(n as i64)])
                .expect("theta exec");
            let w = out.as_raw_word();
            black_box(w)
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "theta work_ratio {:.2}x > {:.1}x",
        rep.work_ratio,
        PREFERRED_RATIO
    );
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn slice_c6c_pmu_gamma_fuse_o1_1x_to_8x() -> Result<(), Box<dyn Error>> {
    let (gzir, gatoms, gfid) = build_fused_gamma_module()?;
    let jit = compile_jit(&gzir, gatoms, OptLevel::Speed)?;
    let mut ctx = RtContext::new(4096);
    let rep = check_scaling(
        "c6c_gamma_fuse_o1_64_to_512",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0_i64;
            for k in 0..2048_i64 {
                let out = jit
                    .call_func_owned(gfid, &mut ctx, &[&OwnedWord::int((n as i64) + k)])
                    .expect("gamma exec");
                acc = acc.wrapping_add(out.as_raw_word().as_int().unwrap_or(0));
            }
            black_box(acc)
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn slice_c6c_pmu_ssa_lower_compile_linear_1x_to_8x() -> Result<(), Box<dyn Error>> {
    let rep = check_scaling_allocating(
        "c6c_ssa_lower_compile_32_to_256",
        32,
        3,
        |n| build_multi_func_module(n).expect("build multi-func"),
        |(m, rc, at)| {
            let cfg = JitConfig {
                opt_level: OptLevel::Fast,
                enable_proof_opts: true,
                atoms: *at,
            };
            black_box(JitModule::compile(m, rc, cfg).expect("compile"))
        },
    )?;
    log_report(&rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= HARD_LIMIT_RATIO,
        "compile work_ratio {:.2}x > {:.1}x",
        rep.work_ratio,
        HARD_LIMIT_RATIO
    );
    Ok(())
}

#[test]
fn slice_c6c_pmu_negative_controls_fail_closed() -> Result<(), Box<dyn Error>> {
    let err = check_scaling(
        "c6c_neg_ctrl_quadratic",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    )
    .expect_err("quadratic workload must fail linear bound");
    eprintln!("[slice-c6c-pmu] neg-ctrl quadratic -> {err:?}");
    assert!(
        matches!(err, BenchError::WorkLimitExceeded { .. }),
        "expected WorkLimitExceeded, got {err:?}"
    );

    let alloc_rep = check_scaling(
        "c6c_neg_ctrl_unexpected_alloc",
        256,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    log_report(&alloc_rep);
    let err = alloc_rep
        .assert_bytes(BytesExpectation::ExpectZero)
        .expect_err("allocating workload must fail ExpectZero");
    assert!(
        matches!(err, BenchError::UnexpectedAllocation { .. }),
        "expected UnexpectedAllocation, got {err:?}"
    );
    Ok(())
}
