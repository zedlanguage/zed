//! Hardware-PMU `1x -> 8x` scaling benchmarks for `zed-zir::reuse_loop`
//! (`ZED_BENCH_REQUIRE_PMU=1`):
//! 1. Whole-loop `Theta` static-unique Perceus reuse planning + verification (`O(V + E)`).
//! 2. Single-region growing reuse-site count (`32 -> 256` sites inside ONE `Theta` body,
//!    proving `verify_reuse_loop_plan` stays strictly `O(V + E)` without per-site scans).
//! 3. Interprocedural 64-parameter `FrameCallable` escape fixpoint (`O(V + E)`).
//! 4. Value-Hole TRMC detection, lowering, verification, and binary codec (`O(V + E)`).
//! 5. Steady-state Value-Hole TRMC + unique Perceus in-place reuse execution proving
//!    **zero heap allocations** (`BytesExpectation::ExpectZero`, `0 -> 0` bytes) and `O(n)` work.
//! 6. Quadratic and `ExpectZero` negative controls proving the PMU scaling checks fail on violations.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ValueHoleNode,
    ValueHoleOp, ValueHoleProgram, ZirModule, ZirType, decode_reuse_loop_plan,
    encode_reuse_loop_plan, eval_trmc_value_hole_in_place, lower_trmc_module, plan_reuse_loop,
    plan_reuse_loop_with_trmc, verify_reuse_loop_plan,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unk() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}
fn f_tup2() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]))
}
fn f_fn_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    })
}

fn assert_linear(report: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    eprintln!(
        "[scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.small_n,
        report.large_n,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.metric
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

struct ModuleFixture {
    module: ZirModule,
    interner: Interner,
    count: usize,
}

fn build_theta_reuse_chain(n: usize) -> Result<ModuleFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    for i in 0..n {
        let fname = interner.intern(&format!("theta_reuse_{i}"));
        let (fid, rid, ps) = b.begin_function(fname, &[ParamSpec::new(f_int())], i == 0, sp())?;
        if i == 0 {
            b.set_entry(fid);
        }
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, init_t) = b.emit_prim(rid, PrimOp::TupleMake, &[z, ps[0]], f_tup2(), sp())?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_tup2())],
        )?;
        let (_, a) = b.emit_prim(tb, PrimOp::TupleGet(0), &[tp[1]], f_int(), sp())?;
        let (_, bv) = b.emit_prim(tb, PrimOp::TupleGet(1), &[tp[1]], f_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, na) = b.emit_prim(tb, PrimOp::Add, &[a, one], f_int(), sp())?;
        let (_, nt) = b.emit_prim(tb, PrimOp::TupleMake, &[na, bv], f_tup2(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, ps[0]], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, nt])?;
        let (_, to) = b.emit_theta(rid, tb, &[z, init_t], &[f_int(), f_tup2()], sp())?;
        b.set_region_results(rid, &[to[1]])?;
    }
    Ok(ModuleFixture {
        module: b.finish(),
        interner,
        count: n,
    })
}

/// Builds a single `ThetaBody` region containing `n` sequential destructure-reconstruct
/// unique reuse sites (`k = n` reuse sites inside ONE region of size `O(n)`).
fn build_single_region_many_reuse_sites(n: usize) -> Result<ModuleFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let fname = interner.intern("single_region_sites");
    let (fid, rid, ps) = b.begin_function(fname, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(fid);
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, init_t) = b.emit_prim(rid, PrimOp::TupleMake, &[z, ps[0]], f_tup2(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_tup2())],
    )?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let mut cur_t = tp[1];
    for _ in 0..n {
        let (_, a) = b.emit_prim(tb, PrimOp::TupleGet(0), &[cur_t], f_int(), sp())?;
        let (_, bv) = b.emit_prim(tb, PrimOp::TupleGet(1), &[cur_t], f_int(), sp())?;
        let (_, na) = b.emit_prim(tb, PrimOp::Add, &[a, one], f_int(), sp())?;
        cur_t = b
            .emit_prim(tb, PrimOp::TupleMake, &[na, bv], f_tup2(), sp())?
            .1;
    }
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, ps[0]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, cur_t])?;
    let (_, to) = b.emit_theta(rid, tb, &[z, init_t], &[f_int(), f_tup2()], sp())?;
    b.set_region_results(rid, &[to[1]])?;
    Ok(ModuleFixture {
        module: b.finish(),
        interner,
        count: n,
    })
}

fn build_escape_64param_graph(n: usize) -> Result<ModuleFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let mut fids = Vec::with_capacity(n);
    let mut specs = Vec::with_capacity(64);
    specs.push(ParamSpec::new(f_int()));
    for _ in 1..64 {
        specs.push(ParamSpec::new(f_fn_int()));
    }
    for i in 0..n {
        let fname = interner.intern(&format!("esc_fn_{i}"));
        let (fid, rid, ps) = b.begin_function(fname, &specs, i == 0, sp())?;
        if i == 0 {
            b.set_entry(fid);
        }
        let (_, res) = b.emit_apply(
            rid,
            ApplyTarget::Indirect,
            &[ps[63], ps[0]],
            &[f_int()],
            sp(),
        )?;
        b.set_region_results(rid, &[res[0]])?;
        fids.push(fid);
    }
    for (i, &callee) in fids.iter().enumerate() {
        let cname = interner.intern(&format!("caller_{i}"));
        let (_, rid, ps) = b.begin_function(cname, &[ParamSpec::new(f_int())], false, sp())?;
        let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, one) = b.emit_const(lr, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, sum) = b.emit_prim(lr, PrimOp::Add, &[lp[0], one], f_int(), sp())?;
        b.set_region_results(lr, &[sum])?;
        let (_, lv) = b.emit_lambda(rid, lr, 1, 1, &[], f_fn_int(), sp())?;
        let mut args = Vec::with_capacity(64);
        args.push(ps[0]);
        for _ in 1..64 {
            args.push(lv);
        }
        let (_, out) = b.emit_apply(rid, ApplyTarget::Direct(callee), &args, &[f_int()], sp())?;
        b.set_region_results(rid, &[out[0]])?;
    }
    Ok(ModuleFixture {
        module: b.finish(),
        interner,
        count: n,
    })
}

fn build_trmc_batch(n: usize) -> Result<ModuleFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let mut b = ModuleBuilder::new();
    for i in 0..n {
        let fname = interner.intern(&format!("map_trmc_{i}"));
        let (fid, rid, ps) = b.begin_function(fname, &[ParamSpec::new(f_unk())], i == 0, sp())?;
        if i == 0 {
            b.set_entry(fid);
        }
        let (_, is_nil) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?;
        let (br_rec, rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, hd) = b.emit_prim(br_rec, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
        let (_, tl) = b.emit_prim(br_rec, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
        let (_, one) = b.emit_const(br_rec, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, hd1) = b.emit_prim(br_rec, PrimOp::Add, &[hd, one], f_int(), sp())?;
        let (_, rec) = b.emit_apply(br_rec, ApplyTarget::Direct(fid), &[tl], &[f_unk()], sp())?;
        let (_, cons) = b.emit_prim(br_rec, PrimOp::TupleMake, &[hd1, rec[0]], f_unk(), sp())?;
        b.set_region_results(br_rec, &[cons])?;

        let (br_base, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, nil_v) = b.emit_const(br_base, ConstVal::Atom(nil), f_unk(), sp())?;
        b.set_region_results(br_base, &[nil_v])?;

        let (_, g) = b.emit_gamma(rid, is_nil, &[ps[0]], &[br_rec, br_base], &[f_unk()], sp())?;
        b.set_region_results(rid, &[g[0]])?;
    }
    Ok(ModuleFixture {
        module: b.finish(),
        interner,
        count: n,
    })
}

fn build_unique_value_hole_cells(n: usize) -> Vec<ValueHoleNode> {
    (0..n)
        .map(|i| ValueHoleNode {
            head: i as i64,
            tail: if i + 1 < n { Some(i + 1) } else { None },
            rc: 1,
        })
        .collect()
}

#[test]
fn reuse_loop_scaling_suite() -> BenchRes {
    reuse_loop_plan_and_verify_theta_chain()?;
    reuse_loop_single_region_many_sites()?;
    reuse_loop_escape_call_graph_64params()?;
    reuse_loop_trmc_lower_and_codec()?;
    reuse_loop_value_hole_unique_zero_alloc()?;
    reuse_loop_quadratic_negative_control()?;
    reuse_loop_expect_zero_negative_control()?;
    Ok(())
}

fn reuse_loop_plan_and_verify_theta_chain() -> BenchRes {
    let report = check_scaling(
        "reuse_loop_plan_and_verify_theta_chain",
        32,
        5,
        |n| build_theta_reuse_chain(n).ok(),
        |fx_opt| {
            assert!(fx_opt.is_some(), "theta chain fixture build failed");
            let fx = fx_opt.as_ref()?;
            let pr = plan_reuse_loop(&fx.module, &fx.interner);
            assert!(pr.is_ok(), "plan_reuse_loop failed: {pr:?}");
            let (plan, rc) = pr.ok()?;
            let vr = verify_reuse_loop_plan(&fx.module, &rc, &plan, &fx.interner);
            assert!(vr.is_ok(), "verify_reuse_loop_plan failed: {vr:?}");
            assert_eq!(plan.stats.static_unique_reuses, fx.count);
            // Return owned outputs so `Drop` runs outside the PMU measurement window.
            Some(black_box((plan, rc)))
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;
    Ok(())
}

fn reuse_loop_single_region_many_sites() -> BenchRes {
    let report = check_scaling(
        "reuse_loop_single_region_many_sites",
        32,
        5,
        |n| build_single_region_many_reuse_sites(n).ok(),
        |fx_opt| {
            assert!(fx_opt.is_some(), "single-region fixture build failed");
            let fx = fx_opt.as_ref()?;
            let pr = plan_reuse_loop(&fx.module, &fx.interner);
            assert!(pr.is_ok(), "plan_reuse_loop failed: {pr:?}");
            let (plan, rc) = pr.ok()?;
            let vr = verify_reuse_loop_plan(&fx.module, &rc, &plan, &fx.interner);
            assert!(vr.is_ok(), "verify_reuse_loop_plan failed: {vr:?}");
            assert_eq!(plan.reuse_sites.len(), fx.count);
            assert_eq!(plan.stats.static_unique_reuses, fx.count);
            Some(black_box((plan, rc)))
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;
    Ok(())
}

fn reuse_loop_escape_call_graph_64params() -> BenchRes {
    let report = check_scaling(
        "reuse_loop_escape_call_graph_64params",
        16,
        5,
        |n| build_escape_64param_graph(n).ok(),
        |fx_opt| {
            assert!(fx_opt.is_some(), "escape graph fixture build failed");
            let fx = fx_opt.as_ref()?;
            let pr = plan_reuse_loop(&fx.module, &fx.interner);
            assert!(pr.is_ok(), "plan_reuse_loop failed: {pr:?}");
            let (plan, rc) = pr.ok()?;
            let vr = verify_reuse_loop_plan(&fx.module, &rc, &plan, &fx.interner);
            assert!(vr.is_ok(), "verify_reuse_loop_plan failed: {vr:?}");
            assert_eq!(plan.stats.frame_callable_closures, fx.count);
            Some(black_box((plan, rc)))
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;
    Ok(())
}

fn reuse_loop_trmc_lower_and_codec() -> BenchRes {
    let report = check_scaling(
        "reuse_loop_trmc_lower_and_codec",
        16,
        5,
        |n| build_trmc_batch(n).ok(),
        |fx_opt| {
            assert!(fx_opt.is_some(), "trmc batch fixture build failed");
            let fx = fx_opt.as_ref()?;
            let lr = lower_trmc_module(&fx.module);
            assert!(lr.is_ok(), "lower_trmc_module failed: {lr:?}");
            let (lowered, tfs) = lr.ok()?;
            let pr = plan_reuse_loop_with_trmc(&lowered, tfs, &fx.interner);
            assert!(pr.is_ok(), "plan_reuse_loop_with_trmc failed: {pr:?}");
            let (plan, rc) = pr.ok()?;
            let vr = verify_reuse_loop_plan(&lowered, &rc, &plan, &fx.interner);
            assert!(vr.is_ok(), "verify_reuse_loop_plan failed: {vr:?}");
            let bytes = encode_reuse_loop_plan(&plan);
            let dr = decode_reuse_loop_plan(&bytes);
            assert!(dr.is_ok(), "decode_reuse_loop_plan failed: {dr:?}");
            let decoded = dr.ok()?;
            assert_eq!(decoded.digest, plan.digest);
            assert_eq!(decoded.stats.trmc_lowered_funcs, fx.count);
            Some(black_box((lowered, plan, rc, bytes, decoded)))
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;
    Ok(())
}

fn reuse_loop_value_hole_unique_zero_alloc() -> BenchRes {
    let prog = ValueHoleProgram {
        op: ValueHoleOp::MapAffine { scale: 3, bias: 1 },
        input_unique: true,
        frame_callable_step: true,
    };
    let report = check_scaling_fresh(
        "reuse_loop_value_hole_unique_zero_alloc",
        512,
        5,
        build_unique_value_hole_cells,
        |mut cells| {
            let n = cells.len();
            let res = eval_trmc_value_hole_in_place(&mut cells, Some(0), prog);
            assert!(res.is_ok(), "eval_trmc_value_hole_in_place failed: {res:?}");
            if let Ok((_, stats)) = res {
                assert_eq!(stats.heap_cell_allocs, 0);
                assert_eq!(stats.closure_heap_allocs, 0);
                assert_eq!(stats.in_place_reuses, n);
                assert_eq!(stats.max_stack_depth, 1);
                assert!(stats.frame_sentinel_verified);
            }
            black_box((res, cells))
        },
    )?;
    assert_linear(&report, BytesExpectation::ExpectZero)?;
    assert_eq!(report.bytes_small, 0);
    assert_eq!(report.bytes_large, 0);
    Ok(())
}

fn reuse_loop_quadratic_negative_control() -> BenchRes {
    let res = check_scaling(
        "reuse_loop_quadratic_negative_control",
        64,
        5,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0i64;
            for &a in xs.iter() {
                for &b in xs.iter() {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail PMU hard limit (got {res:?})"
    );
    Ok(())
}

fn reuse_loop_expect_zero_negative_control() -> BenchRes {
    let report = check_scaling(
        "reuse_loop_expect_zero_negative_control",
        128,
        5,
        |n| (0..n as i64).collect::<Vec<_>>(),
        |xs| {
            let mut out = Vec::with_capacity(xs.len());
            out.extend_from_slice(xs);
            black_box(out)
        },
    )?;
    let err = report.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(err, Err(BenchError::UnexpectedAllocation { .. })),
        "ExpectZero negative control must reject heap allocation (got {err:?})"
    );
    Ok(())
}
