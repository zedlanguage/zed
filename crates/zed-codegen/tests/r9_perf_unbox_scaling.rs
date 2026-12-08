//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks for the `proof_taint`
//! unboxing refinements (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test
//! --all-features -- --test-threads=1`):
//! 1. `perf_unbox_taint_analysis_32_to_256`: `O(V + E)` scaling of
//!    `analyze_module_opts` over `N = 32 -> 256` chained exhaustive `ElseHandle`
//!    and pure short-circuit `ParBool` stages (`<= 9.0x` work & bytes,
//!    `BytesExpectation::MustAllocate`).
//! 2. `perf_unbox_zir_hot_loop_zero_alloc_1024_to_8192`: compiled Cranelift JIT
//!    `Theta` loop combining an exhaustive arm-only `ElseHandle` (`#outOfBounds`)
//!    and pure short-circuit `ParBool` (`<= 9.0x` work,
//!    **`BytesExpectation::ExpectZero` `0 -> 0 B`**).
//! 3. Three negative controls proving every scaling check can fail: quadratic
//!    work (`WorkLimitExceeded`), linear JIT loop under a `2.0x` sublinear cap,
//!    and heap-allocating closure under `ExpectZero` (`UnexpectedAllocation`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, ValRepr, analyze_module_opts};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, FuncId, IntInterval, ModuleBuilder,
    ModuleRcPlan, ParBoolOp, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirModule, ZirType,
    plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SMALL_ITERS: usize = 1_024;
const LARGE_ITERS: usize = 8_192;

fn bi(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn bf() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn oob_union(oob: SymId) -> EdgeFact {
    EdgeFact::typed(ZirType::Union(vec![ZirType::Atom(Some(oob)), ZirType::Int]))
}

/// Emits an unguarded `get(i) -> int[0..=255] | #outOfBounds` returning `#oob`
/// when `i == 3` and `i` otherwise.
fn emit_get(
    b: &mut ModuleBuilder,
    names: &mut Interner,
    oob: SymId,
) -> Result<FuncId, Box<dyn Error>> {
    let sp = Span::synthetic();
    let u = oob_union(oob);
    let (fid, root, ps) = b.begin_function(
        names.intern("get"),
        &[ParamSpec::new(bi(0, 100_000))],
        false,
        sp,
    )?;
    let (_, c3) = b.emit_const(root, ConstVal::Int(Int::from(3)), bi(3, 3), sp)?;
    let (_, is3) = b.emit_prim(root, PrimOp::Eq, &[ps[0], c3], bf(), sp)?;
    let (r_e, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c255) = b.emit_const(r_e, ConstVal::Int(Int::from(255)), bi(255, 255), sp)?;
    let (_, masked) = b.emit_prim(r_e, PrimOp::BitAnd, &[ps[0], c255], bi(0, 255), sp)?;
    b.set_region_results(r_e, &[masked])?;
    let (r_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, at) = b.emit_const(
        r_t,
        ConstVal::Atom(oob),
        EdgeFact::typed(ZirType::Atom(Some(oob))),
        sp,
    )?;
    b.set_region_results(r_t, &[at])?;
    let (_, g) = b.emit_gamma(root, is3, &[], &[r_e, r_t], &[u], sp)?;
    b.set_region_results(root, &g)?;
    Ok(fid)
}

/// Emits `ev = get(arg) else #outOfBounds -> 0` and `hit = (lo < ev) &&& (ev < 200)`.
fn emit_else_and_par_step(
    b: &mut ModuleBuilder,
    reg: RegionId,
    (get, oob): (FuncId, SymId),
    arg: ValueId,
    lo_val: i64,
    sp: Span,
) -> Result<(ValueId, ValueId), Box<dyn Error>> {
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, raw) = b.emit_apply(eb, ApplyTarget::Direct(get), &[arg], &[oob_union(oob)], sp)?;
    b.set_region_results(eb, &raw)?;
    let (eh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    let (_, z) = b.emit_const(eh, ConstVal::Int(Int::from(0)), bi(0, 0), sp)?;
    b.set_region_results(eh, &[z])?;
    let (_, ev) = b.emit_else_handle(
        reg,
        eb,
        &[ElseArm {
            atom: oob,
            handler: eh,
        }],
        None,
        &[],
        &[bi(0, 255)],
        sp,
    )?;
    let (p0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, lo) = b.emit_const(p0, ConstVal::Int(Int::from(lo_val)), bi(lo_val, lo_val), sp)?;
    let (_, gt) = b.emit_prim(p0, PrimOp::Lt, &[lo, ev[0]], bf(), sp)?;
    b.set_region_results(p0, &[gt])?;
    let (p1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, hi) = b.emit_const(p1, ConstVal::Int(Int::from(200)), bi(200, 200), sp)?;
    let (_, lt) = b.emit_prim(p1, PrimOp::Lt, &[ev[0], hi], bf(), sp)?;
    b.set_region_results(p1, &[lt])?;
    let (_, hit) = b.emit_par_bool(reg, ParBoolOp::And, false, &[], &[p0, p1], bf(), sp)?;
    Ok((ev[0], hit))
}

/// Builds a ZIR module with `stages` chained `ElseHandle` + `ParBool` steps.
fn build_analysis_chain(stages: usize) -> Result<(ZirModule, ModuleRcPlan), Box<dyn Error>> {
    let (mut names, mut b, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
    let oob = names.intern("outOfBounds");
    let get = emit_get(&mut b, &mut names, oob)?;
    let (fid, root, ps) = b.begin_function(
        names.intern("chain"),
        &[ParamSpec::new(bi(0, 100_000))],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let mut cur = ps[0];
    for _ in 0..stages {
        let (ev, cond) = emit_else_and_par_step(&mut b, root, (get, oob), cur, 2, sp)?;
        let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(g0, &[ev])?;
        let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, one) = b.emit_const(g1, ConstVal::Int(Int::from(1)), bi(1, 1), sp)?;
        let (_, inc) = b.emit_prim(g1, PrimOp::Add, &[ev, one], bi(0, 256), sp)?;
        b.set_region_results(g1, &[inc])?;
        cur = b
            .emit_gamma(root, cond, &[], &[g0, g1], &[bi(0, 256)], sp)?
            .1[0];
    }
    b.set_region_results(root, &[cur])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc))
}

/// Builds a compiled `Theta` hot loop combining exhaustive arm-only `ElseHandle`
/// and pure short-circuit `ParBool` over `iters` iterations (`0 B` heap).
fn build_hot_loop_jit(iters: usize) -> Result<(JitModule, FuncId, i64), Box<dyn Error>> {
    let (mut names, mut b, sp) = (Interner::new(), ModuleBuilder::new(), Span::synthetic());
    let atoms = AtomTable::from_interner(&mut names);
    let oob = names.intern("outOfBounds");
    let get = emit_get(&mut b, &mut names, oob)?;
    let (fid, root, _) = b.begin_function(names.intern("hot"), &[], true, sp)?;
    b.set_entry(fid);
    let (_, i0) = b.emit_const(root, ConstVal::Int(Int::from(0)), bi(0, 100_000), sp)?;
    let (_, a0) = b.emit_const(root, ConstVal::Int(Int::from(0)), bi(0, 1_000_000_000), sp)?;
    let (tb, tps) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(bi(0, 100_000)),
            ParamSpec::new(bi(0, 1_000_000_000)),
        ],
    )?;
    let (i, acc) = (tps[0], tps[1]);
    let (ev, hit) = emit_else_and_par_step(&mut b, tb, (get, oob), i, 3, sp)?;
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g0, &[acc])?;
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, sum) = b.emit_prim(g1, PrimOp::Add, &[acc, ev], bi(0, 1_000_000_000), sp)?;
    b.set_region_results(g1, &[sum])?;
    let (_, next_acc) = b.emit_gamma(tb, hit, &[], &[g0, g1], &[bi(0, 1_000_000_000)], sp)?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::from(1)), bi(1, 1), sp)?;
    let (_, next_i) = b.emit_prim(tb, PrimOp::Add, &[i, one], bi(0, 100_000), sp)?;
    let (_, lim) = b.emit_const(
        tb,
        ConstVal::Int(Int::from(iters as i64)),
        bi(0, 100_000),
        sp,
    )?;
    let (_, keep) = b.emit_prim(tb, PrimOp::Lt, &[next_i, lim], bf(), sp)?;
    b.set_region_results(tb, &[keep, next_i, next_acc[0]])?;
    let (_, outs) = b.emit_theta(
        root,
        tb,
        &[i0, a0],
        &[bi(0, 100_000), bi(0, 1_000_000_000)],
        sp,
    )?;
    // Route `outs[1]` through a trivial `+ 0` so `hot`'s stack-guard result
    // boxing only applies to the function return, keeping the loop accumulator
    // (`tps[1]` and `outs[1]`) 100% unboxed i64 inside the Theta loop.
    let (_, ret) = b.emit_prim(root, PrimOp::Add, &[outs[1], a0], bi(0, 1_000_000_000), sp)?;
    b.set_region_results(root, &[ret])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let plan = analyze_module_opts(&m, &rc, true);
    assert_eq!(plan.repr(ev), ValRepr::UnboxedI64);
    assert_eq!(plan.repr(hit), ValRepr::UnboxedBool);
    assert_eq!(plan.repr(outs[1]), ValRepr::UnboxedI64);
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    let want: i64 = (0..iters as i64)
        .map(|k| if k == 3 { 0 } else { k & 255 })
        .filter(|&v| v > 3 && v < 200)
        .sum();
    Ok((jit, fid, want))
}

fn log_report(rep: &ScalingReport) {
    println!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        rep.name,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
        rep.metric,
    );
}

fn assert_linear(rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    log_report(rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    rep.assert_bytes(bytes)?;
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    assert!(!rep.above_preferred, "{} above preferred", rep.name);
    Ok(())
}

fn assert_negative_controls(loop_rep: &ScalingReport) -> TestRes {
    assert!(
        loop_rep
            .assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })
            .is_err()
    );
    let quad = check_scaling(
        "perf_unbox_cg_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let alloc = check_scaling(
        "perf_unbox_cg_neg_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

#[test]
fn perf_unbox_codegen_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. O(V + E) taint-analysis scaling over 32 -> 256 chained stages (MustAllocate).
    let analysis_rep = check_scaling_allocating(
        "perf_unbox_taint_analysis_32_to_256",
        32,
        5,
        |n| {
            let built = build_analysis_chain(n);
            assert!(built.is_ok(), "chain build failed: {:?}", built.err());
            built.unwrap_or_else(|_| (ZirModule::new(), ModuleRcPlan::default()))
        },
        |(m, rc)| {
            let plan = analyze_module_opts(m, rc, true);
            black_box(plan.stats.unboxed_scalars)
        },
    )?;
    assert_linear(&analysis_rep, BytesExpectation::MustAllocate)?;

    // 2. Compiled JIT hot loop with exhaustive ElseHandle + pure ParBool (ExpectZero 0 -> 0 B).
    let (jit_s, fid_s, want_s) = build_hot_loop_jit(SMALL_ITERS)?;
    let (jit_l, fid_l, want_l) = build_hot_loop_jit(LARGE_ITERS)?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let check_val = |jit: &JitModule, fid: FuncId, want: i64, rt: &mut RtContext| -> TestRes {
        let out: OwnedWord = jit.call_func_owned(fid, rt, &[])?;
        assert_eq!(out.as_int(), Some(want));
        assert_eq!(rt.heap.live_objects(), 0);
        Ok(())
    };
    check_val(&jit_s, fid_s, want_s, &mut rt)?;
    check_val(&jit_l, fid_l, want_l, &mut rt)?;
    let loop_rep = check_scaling(
        "perf_unbox_zir_hot_loop_zero_alloc_1024_to_8192",
        SMALL_ITERS,
        5,
        |n| if n == SMALL_ITERS { &jit_s } else { &jit_l },
        |jit| {
            let w = jit.call_entry(&mut rt);
            assert!(w.is_ok(), "JIT call failed: {:?}", w.err());
            black_box(w)
        },
    )?;
    assert_eq!(rt.heap.live_objects(), 0);
    assert_linear(&loop_rep, BytesExpectation::ExpectZero)?;
    assert_negative_controls(&loop_rep)
}
