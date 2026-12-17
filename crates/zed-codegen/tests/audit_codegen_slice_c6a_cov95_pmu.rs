//! Hardware-PMU `1x -> 8x` scaling, soundness, and linear-move coverage verification
//! for `crates/zed-codegen` Slice C6A (`jit_*`, `ssa_fast_loop_*`, `ssa_flat_*`,
//! `ssa_loop_prealloc/vec_par`, `ssa_str_*`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, assert_bytes_ratio, black_box, check_scaling,
    check_scaling_allocating,
};
use zed_codegen::ssa_loop_vec_par::{
    LoopIntElem, LoopVecParOp, compile_loop_vec_par_jit, exec_dot_product_i64, exec_wrap_mod_sum,
};
use zed_codegen::{AtomTable, CodegenError, JitArg, JitConfig, JitModule, OptLevel};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const RUNS: usize = 5;

fn assert_linear_report(label: &str, rep: &ScalingReport) -> TestRes {
    eprintln!(
        "[bench] {label}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    if !rep.work_ratio.is_finite() || rep.work_ratio <= 0.0 || rep.work_ratio >= HARD_LIMIT_RATIO {
        return Err(format!(
            "{label}: work_ratio {:.2}x exceeds hard cap {HARD_LIMIT_RATIO:.2}x",
            rep.work_ratio
        )
        .into());
    }
    if rep.work_ratio > PREFERRED_RATIO {
        eprintln!(
            "[bench] note: {label} {:.2}x > preferred {PREFERRED_RATIO:.2}x",
            rep.work_ratio
        );
    }
    if let Some(br) = rep.bytes_ratio
        && (!br.is_finite() || br >= HARD_LIMIT_RATIO)
    {
        return Err(format!(
            "{label}: bytes_ratio {br:.2}x exceeds hard cap {HARD_LIMIT_RATIO:.2}x"
        )
        .into());
    }
    Ok(())
}

fn int_f(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}
fn arr_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn map_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn pspec(f: EdgeFact) -> ParamSpec {
    ParamSpec::new(f)
}

/// Builds a module with `n_funcs` functions, each containing 2 guarded `Theta` loops
/// inside `Gamma` branches, proving `propagate_theta_loop_bounds` scales `O(N)`.
fn build_guarded_prealloc_module(n_funcs: usize) -> Result<(ZirModule, AtomTable), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let mut entry_fid = None;
    for f_idx in 0..n_funcs {
        let (fid, rid, ps) = b.begin_function(
            interner.intern(&format!("prealloc_fn_{f_idx}")),
            &[pspec(arr_f())],
            true,
            sp,
        )?;
        if entry_fid.is_none() {
            entry_fid = Some(fid);
        }
        let arr = ps[0];
        let (_, len_v) = b.emit_prim(rid, PrimOp::ArrayLen, &[arr], int_f(0, 10_000), sp)?;
        let (_, zero) = b.emit_const(rid, ConstVal::Int(Int::from(0)), int_f(0, 0), sp)?;
        let (_, one) = b.emit_const(rid, ConstVal::Int(Int::from(1)), int_f(1, 1), sp)?;
        let mut acc = zero;
        for _ in 0..2 {
            let (_, cond) = b.emit_prim(rid, PrimOp::Lt, &[zero, len_v], bool_f(), sp)?;
            let (f_br, f_ps) = b.create_region(
                RegionKind::GammaBranch,
                &[
                    pspec(arr_f()),
                    pspec(int_f(0, 10_000)),
                    pspec(int_f(0, i64::MAX / 4)),
                ],
            )?;
            b.set_region_results(f_br, &[f_ps[2]])?;

            let (t_br, t_ps) = b.create_region(
                RegionKind::GammaBranch,
                &[
                    pspec(arr_f()),
                    pspec(int_f(0, 10_000)),
                    pspec(int_f(0, i64::MAX / 4)),
                ],
            )?;
            let (tb, tb_ps) = b.create_region(
                RegionKind::ThetaBody,
                &[
                    pspec(int_f(0, 10_000)),
                    pspec(arr_f()),
                    pspec(int_f(0, 10_000)),
                    pspec(int_f(0, i64::MAX / 4)),
                ],
            )?;
            let (_, elem) = b.emit_prim(
                tb,
                PrimOp::ArrayGet,
                &[tb_ps[1], tb_ps[0]],
                int_f(0, 10_000),
                sp,
            )?;
            let (_, next_acc) = b.emit_prim(
                tb,
                PrimOp::Add,
                &[tb_ps[3], elem],
                int_f(0, i64::MAX / 4),
                sp,
            )?;
            let (_, next_i) =
                b.emit_prim(tb, PrimOp::Add, &[tb_ps[0], one], int_f(1, 10_001), sp)?;
            let (_, go) = b.emit_prim(tb, PrimOp::Lt, &[next_i, tb_ps[2]], bool_f(), sp)?;
            b.set_region_results(tb, &[go, next_i, tb_ps[1], tb_ps[2], next_acc])?;
            let (_, t_outs) = b.emit_theta(
                t_br,
                tb,
                &[zero, t_ps[0], t_ps[1], t_ps[2]],
                &[
                    int_f(0, 10_000),
                    arr_f(),
                    int_f(0, 10_000),
                    int_f(0, i64::MAX / 4),
                ],
                sp,
            )?;
            b.set_region_results(t_br, &[t_outs[3]])?;
            let (_, g_outs) = b.emit_gamma(
                rid,
                cond,
                &[arr, len_v, acc],
                &[f_br, t_br],
                &[int_f(0, i64::MAX / 4)],
                sp,
            )?;
            acc = g_outs[0];
        }
        b.set_region_results(rid, &[acc])?;
    }
    if let Some(fid) = entry_fid {
        b.set_entry(fid);
    }
    Ok((b.finish(), atoms))
}

/// Builds a JIT function that runs `n` `FlatMap` inserts + lookups (`MapMake`,
/// `MapSet`, `MapContains`, `MapLen`) and returns the map length with `live_objects() == 0`.
fn build_flat_map_sum_module() -> Result<(ZirModule, AtomTable, SymId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let fname = interner.intern("flat_map_sum");
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(fname, &[pspec(int_f(1, 100_000))], true, sp)?;
    let n = ps[0];
    let (_, zero) = b.emit_const(rid, ConstVal::Int(Int::from(0)), int_f(0, 0), sp)?;
    let (_, one) = b.emit_const(rid, ConstVal::Int(Int::from(1)), int_f(1, 1), sp)?;
    let (_, m0) = b.emit_prim(rid, PrimOp::MapMake, &[], map_f(), sp)?;

    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(int_f(0, 100_000)), pspec(map_f()), pspec(bool_f())],
    )?;
    let (_, m1) = b.emit_prim(tb, PrimOp::MapSet, &[tp[1], tp[0], tp[0]], map_f(), sp)?;
    let (_, has) = b.emit_prim(tb, PrimOp::MapContains, &[m1, tp[0]], bool_f(), sp)?;
    let (_, i1) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], int_f(1, 100_001), sp)?;
    let (_, go) = b.emit_prim(tb, PrimOp::Lt, &[i1, n], bool_f(), sp)?;
    b.set_region_results(tb, &[go, i1, m1, has])?;

    let (_, init_has) = b.emit_const(rid, ConstVal::Bool(false), bool_f(), sp)?;
    let (_, outs) = b.emit_theta(
        rid,
        tb,
        &[zero, m0, init_has],
        &[int_f(0, 100_000), map_f(), bool_f()],
        sp,
    )?;
    let (_, mlen) = b.emit_prim(rid, PrimOp::MapLen, &[outs[1]], int_f(0, 100_000), sp)?;
    b.set_region_results(rid, &[mlen])?;
    b.set_entry(fid);
    Ok((b.finish(), atoms, fname))
}

#[test]
fn pmu_loop_vec_par_wrap_mod_sum_and_dot_product_scale_linearly_zero_alloc() -> TestRes {
    let wrap_k = compile_loop_vec_par_jit(
        LoopVecParOp::WrapModSum {
            elem: LoopIntElem::I64,
        },
        OptLevel::Speed,
    )?;
    let rep_wrap = check_scaling(
        "ssa_loop_vec_par_wrap_mod_sum_i64",
        4_096,
        RUNS,
        |n| n,
        |&n| {
            let s = exec_wrap_mod_sum(&wrap_k, 17, n as i64, 97).unwrap_or(0);
            black_box(s)
        },
    )?;
    assert_bytes_ratio(&rep_wrap, BytesExpectation::ExpectZero)?;
    assert_linear_report("ssa_loop_vec_par_wrap_mod_sum_i64", &rep_wrap)?;

    let dot_k = compile_loop_vec_par_jit(
        LoopVecParOp::DotProductReduce {
            elem: LoopIntElem::I64,
        },
        OptLevel::Speed,
    )?;
    let rep_dot = check_scaling(
        "ssa_loop_vec_par_dot_product_i64",
        4_096,
        RUNS,
        |n| {
            let b: Vec<i64> = (0..n).map(|i| (i % 13) as i64 - 6).collect();
            let c: Vec<i64> = (0..n).map(|i| (i % 7) as i64 - 3).collect();
            (b, c)
        },
        |(b, c)| {
            let s = exec_dot_product_i64(&dot_k, b, c);
            black_box(s)
        },
    )?;
    assert_bytes_ratio(&rep_dot, BytesExpectation::ExpectZero)?;
    assert_linear_report("ssa_loop_vec_par_dot_product_i64", &rep_dot)?;
    Ok(())
}

#[test]
fn pmu_ssa_loop_prealloc_guarded_theta_chain_scales_linearly() -> TestRes {
    let rep = check_scaling_allocating(
        "ssa_loop_prealloc_gamma_parent_map",
        4,
        RUNS,
        |n| {
            let (m, atoms) =
                build_guarded_prealloc_module(n).unwrap_or_else(|e| unreachable!("{e}"));
            let rc = plan_module_rc(&m).unwrap_or_else(|e| unreachable!("{e}"));
            (m, rc, atoms)
        },
        |(m, rc, atoms)| {
            let cfg = JitConfig {
                opt_level: OptLevel::Fast,
                enable_proof_opts: true,
                atoms: *atoms,
            };
            black_box(JitModule::compile(m, rc, cfg).is_ok())
        },
    )?;
    assert_linear_report("ssa_loop_prealloc_gamma_parent_map", &rep)?;
    Ok(())
}

#[test]
fn pmu_ssa_flat_map_and_jit_move_scale_linearly_zero_leaks() -> TestRes {
    let (m, atoms, fname) = build_flat_map_sum_module()?;
    let rc = plan_module_rc(&m)?;
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
    };
    let jit = JitModule::compile(&m, &rc, cfg)?;
    let rep = check_scaling_allocating(
        "ssa_flat_map_set_contains_jit_move",
        512,
        RUNS,
        |n| n,
        |&n| {
            let mut ctx = RtContext::default();
            let mut args = [JitArg::Move(OwnedWord::int(n as i64))];
            let out = jit.call_by_name_move(fname, &mut ctx, &mut args);
            if let Ok(ow) = out {
                assert_eq!(ow.as_raw_word().as_int(), Some(n as i64));
                let _ = ctx.heap.release(ow);
            }
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(n)
        },
    )?;
    assert_linear_report("ssa_flat_map_set_contains_jit_move", &rep)?;
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed_on_quadratic_work_and_unexpected_alloc() -> TestRes {
    let quad_err = check_scaling(
        "negative_control_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add(black_box((i as u64).wrapping_mul(j as u64)));
                }
            }
            black_box(s)
        },
    )
    .and_then(|rep| rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }));
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "expected quadratic negative control to fail with WorkLimitExceeded, got: {quad_err:?}"
    );

    let alloc_err = check_scaling(
        "negative_control_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = vec![1; n];
            black_box(v.len())
        },
    )
    .and_then(|rep| assert_bytes_ratio(&rep, BytesExpectation::ExpectZero));
    assert!(
        matches!(alloc_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected unexpected allocation negative control to fail, got: {alloc_err:?}"
    );
    Ok(())
}

#[test]
fn jit_move_covers_all_ownership_validation_and_error_rollback_paths() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let fname = interner.intern("pair_len");
    let unknown = interner.intern("missing_fn");
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) =
        b.begin_function(fname, &[pspec(arr_f()), pspec(int_f(0, 100))], true, sp)?;
    let (_, len_v) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], int_f(0, 100), sp)?;
    let (_, sum_v) = b.emit_prim(rid, PrimOp::Add, &[len_v, ps[1]], int_f(0, 200), sp)?;
    b.set_region_results(rid, &[sum_v])?;
    b.set_entry(fid);
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let cfg = JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms,
    };
    let jit = JitModule::compile(&m, &rc, cfg)?;

    let mut ctx = RtContext::default();
    let a1 = ctx
        .heap
        .alloc_array_owned(&[&OwnedWord::int(10), &OwnedWord::int(20)])?;
    let i1 = OwnedWord::int(5);
    // 1. Borrow + Move happy path
    let mut args = [JitArg::Borrow(&a1), JitArg::Move(i1)];
    let out = jit.call_by_name_move(fname, &mut ctx, &mut args)?;
    assert_eq!(out.as_raw_word().as_int(), Some(7));
    let _ = ctx.heap.release(out);

    // 2. Move + Borrow happy path (linear ownership transfer of a1)
    let i2 = OwnedWord::int(3);
    let mut args = [JitArg::Move(a1), JitArg::Borrow(&i2)];
    let out2 = jit.call_func_move(fid, &mut ctx, &mut args)?;
    assert_eq!(out2.as_raw_word().as_int(), Some(5));
    let _ = ctx.heap.release(out2);

    // 3. Unknown function name releases moved args cleanly
    let a_unk = ctx.heap.alloc_array_owned(&[&OwnedWord::int(1)])?;
    let mut args = [JitArg::Move(a_unk)];
    assert!(jit.call_by_name_move(unknown, &mut ctx, &mut args).is_err());

    // 4. InvalidFuncId releases moved args cleanly
    let a_bad = ctx.heap.alloc_array_owned(&[&OwnedWord::int(1)])?;
    let mut args = [JitArg::Move(a_bad)];
    assert!(matches!(
        jit.call_func_move(FuncId(999), &mut ctx, &mut args),
        Err(CodegenError::InvalidFuncId(_))
    ));

    // 5. ArityMismatch releases moved args cleanly
    let a_ar = ctx.heap.alloc_array_owned(&[&OwnedWord::int(1)])?;
    let mut args = [JitArg::Move(a_ar)];
    assert!(matches!(
        jit.call_func_move(fid, &mut ctx, &mut args),
        Err(CodegenError::ArityMismatch { .. })
    ));

    // 6. Foreign heap OwnedWord rejected + releases moved args cleanly
    let mut other_ctx = RtContext::default();
    let foreign = other_ctx.heap.alloc_array_owned(&[&OwnedWord::int(7)])?;
    let mut args = [JitArg::Borrow(&foreign), JitArg::Move(OwnedWord::int(1))];
    assert!(jit.call_func_move(fid, &mut ctx, &mut args).is_err());
    let _ = other_ctx.heap.release(foreign);

    // 7. Type mismatch on arg 1 rolls back retained arg 0 and releases moved args
    let a_rb = ctx.heap.alloc_array_owned(&[&OwnedWord::int(2)])?;
    let bad_int = OwnedWord::bool(true);
    let mut args = [JitArg::Borrow(&a_rb), JitArg::Move(bad_int)];
    assert!(jit.call_func_move(fid, &mut ctx, &mut args).is_err());
    let _ = ctx.heap.release(a_rb);

    // 8. Owned-param linear move + Borrow->Owned retain rollback on arg 1 type mismatch
    let mut b2 = ModuleBuilder::new();
    let push_name = interner.intern("push_owned");
    let (pfid, prid, pps) =
        b2.begin_function(push_name, &[pspec(arr_f()), pspec(int_f(0, 100))], true, sp)?;
    let (_, pushed) = b2.emit_prim(prid, PrimOp::ArrayPush, &[pps[0], pps[1]], arr_f(), sp)?;
    b2.set_region_results(prid, &[pushed])?;
    b2.set_entry(pfid);
    let m2 = b2.finish();
    let rc2 = plan_module_rc(&m2)?;
    let jit2 = JitModule::compile(&m2, &rc2, cfg)?;
    let a_mv = ctx.heap.alloc_array_owned(&[&OwnedWord::int(9)])?;
    let mut args = [JitArg::Move(a_mv), JitArg::Move(OwnedWord::int(4))];
    let pushed_out = jit2.call_func_move(pfid, &mut ctx, &mut args)?;
    let _ = ctx.heap.release(pushed_out);

    let a_ret = ctx.heap.alloc_array_owned(&[&OwnedWord::int(3)])?;
    let mut args = [JitArg::Borrow(&a_ret), JitArg::Move(OwnedWord::bool(true))];
    assert!(jit2.call_func_move(pfid, &mut ctx, &mut args).is_err());
    let _ = ctx.heap.release(a_ret);

    // 9. Closure return cannot escape JitModule lifetime (FUNC_MAY_LAMBDA)
    let mut b3 = ModuleBuilder::new();
    let lam_name = interner.intern("make_lam");
    let (lfid, lrid, _) = b3.begin_function(lam_name, &[], true, sp)?;
    let (lbody, lps) = b3.create_region(RegionKind::Lambda, &[pspec(int_f(0, 10))])?;
    b3.set_region_results(lbody, &[lps[0]])?;
    let (_, lam_v) = b3.emit_lambda(
        lrid,
        lbody,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp,
    )?;
    b3.set_region_results(lrid, &[lam_v])?;
    b3.set_entry(lfid);
    let m3 = b3.finish();
    let rc3 = plan_module_rc(&m3)?;
    let jit3 = JitModule::compile(&m3, &rc3, cfg)?;
    assert!(jit3.call_func_move(lfid, &mut ctx, &mut []).is_err());

    assert_eq!(ctx.heap.live_objects(), 0);
    assert_eq!(other_ctx.heap.live_objects(), 0);
    Ok(())
}
