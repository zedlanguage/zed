//! Core-0 Hardware-PMU linear scaling & fail-closed negative-control suite
//! for UMP-3B-WIRE (`RegionArena` Cranelift lowering + `O(1)` bulk teardown).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, dump_module_clif};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(1_000_000),
    )))
}

fn arr_i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn tup_arr_i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Int,
    ]))
}

fn build_arena_loop_module(iters: usize) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let f_main = it.intern("main");
    let mut mb = ModuleBuilder::new();
    let (mf, mr, _) = mb.begin_function(f_main, &[], true, sp)?;
    mb.set_entry(mf);
    let (_, k0) = mb.emit_const(mr, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let (_, kn) = mb.emit_const(mr, ConstVal::Int(Int::from(iters as i64)), i64_f(), sp)?;

    let (body_r, b_params) = mb.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec {
                name: None,
                fact: i64_f(),
            },
            ParamSpec {
                name: None,
                fact: i64_f(),
            },
        ],
    )?;
    let (bi, bacc) = (b_params[0], b_params[1]);
    let (_, b1) = mb.emit_const(body_r, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, bi1) = mb.emit_prim(body_r, PrimOp::Add, &[bi, b1], i64_f(), sp)?;
    let (_, arr) = mb.emit_prim(body_r, PrimOp::ArrayMake, &[bi, bi1], arr_i64_f(), sp)?;
    let (_, tup) = mb.emit_prim(body_r, PrimOp::TupleMake, &[arr, bi1], tup_arr_i64_f(), sp)?;
    let (_, av) = mb.emit_prim(body_r, PrimOp::TupleGet(0), &[tup], arr_i64_f(), sp)?;
    let (_, tv) = mb.emit_prim(body_r, PrimOp::TupleGet(1), &[tup], i64_f(), sp)?;
    let (_, alen) = mb.emit_prim(body_r, PrimOp::ArrayLen, &[av], i64_f(), sp)?;
    let (_, s1) = mb.emit_prim(body_r, PrimOp::Add, &[alen, tv], i64_f(), sp)?;
    let (_, nacc) = mb.emit_prim(body_r, PrimOp::Add, &[bacc, s1], i64_f(), sp)?;
    let (_, cond) = mb.emit_prim(
        body_r,
        PrimOp::Lt,
        &[bi1, kn],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    mb.set_region_results(body_r, &[cond, bi1, nacc])?;
    let (_, touts) = mb.emit_theta(mr, body_r, &[k0, k0], &[i64_f(), i64_f()], sp)?;
    mb.set_region_results(mr, &[touts[1]])?;
    Ok(mb.finish())
}

fn build_arena_codegen_module(n_funcs: usize) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let mut mb = ModuleBuilder::new();
    let mut first_f = None;
    for i in 0..n_funcs {
        let name = it.intern(&format!("arena_fn_{i}"));
        let (fid, rid, _) = mb.begin_function(name, &[], true, sp)?;
        if first_f.is_none() {
            first_f = Some(fid);
        }
        let (_, kv) = mb.emit_const(rid, ConstVal::Int(Int::from(i as i64 + 1)), i64_f(), sp)?;
        let (_, arr) = mb.emit_prim(rid, PrimOp::ArrayMake, &[kv, kv], arr_i64_f(), sp)?;
        let (_, tup) = mb.emit_prim(rid, PrimOp::TupleMake, &[arr, kv], tup_arr_i64_f(), sp)?;
        let (_, av) = mb.emit_prim(rid, PrimOp::TupleGet(0), &[tup], arr_i64_f(), sp)?;
        let (_, l) = mb.emit_prim(rid, PrimOp::ArrayLen, &[av], i64_f(), sp)?;
        mb.set_region_results(rid, &[l])?;
    }
    if let Some(f0) = first_f {
        mb.set_entry(f0);
    }
    Ok(mb.finish())
}

#[test]
fn pmu_arena_jit_loop_scales_linearly_1k_to_8k_zero_heap_alloc() -> TestRes {
    struct ArenaHarness {
        jit: JitModule,
        ctx: RefCell<RtContext>,
    }
    let rep = check_scaling(
        "ump3b_wire_jit_arena_loop_1k_to_8k",
        1_000,
        RUNS,
        |n| {
            let m = build_arena_loop_module(n).ok()?;
            let rc = plan_module_rc(&m).ok()?;
            let jit = JitModule::compile(&m, &rc, JitConfig::default()).ok()?;
            if jit.ump_stats().arena_allocs_lowered < 2 {
                return None;
            }
            let mut ctx = RtContext::new(256);
            // Warm up the RegionArena's first slab once outside the timed closure
            if let Ok(w) = jit.call_entry_owned(&mut ctx) {
                let _ = ctx.heap.release(w);
            }
            Some(ArenaHarness {
                jit,
                ctx: RefCell::new(ctx),
            })
        },
        |h| {
            if let Some(h) = h
                && let Ok(mut ctx) = h.ctx.try_borrow_mut()
                && let Ok(w) = h.jit.call_entry_owned(&mut ctx)
            {
                let raw: Word = w.as_raw_word();
                black_box(raw.as_int());
                let _ = ctx.heap.release(w);
            }
        },
    )?;
    eprintln!(
        "[ump3b_wire_pmu] {}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "work ratio {:.2}x > {:.1}x",
        rep.work_ratio,
        PREFERRED_RATIO
    );
    Ok(())
}

#[test]
fn pmu_arena_codegen_lowering_scales_linearly_8_to_64() -> TestRes {
    let rep = check_scaling(
        "ump3b_wire_codegen_clif_8_to_64",
        8,
        RUNS,
        |n| {
            let m = build_arena_codegen_module(n).ok()?;
            let rc = plan_module_rc(&m).ok()?;
            Some((m, rc))
        },
        |pair| {
            if let Some((m, rc)) = pair
                && let Ok(clif) =
                    dump_module_clif(m, rc, AtomTable::default(), OptLevel::Speed, true)
            {
                black_box(clif.len());
            }
        },
    )?;
    eprintln!(
        "[ump3b_wire_pmu] {}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        rep.work_ratio <= HARD_LIMIT_RATIO,
        "work ratio {:.2}x > {:.1}x",
        rep.work_ratio,
        HARD_LIMIT_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "bytes ratio {br:.2}x > {PREFERRED_RATIO:.1}x"
        );
    }
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed_on_quadratic_and_unexpected_alloc() -> TestRes {
    let quad = check_scaling(
        "ump3b_wire_neg_quadratic",
        64,
        RUNS,
        |n| n,
        |n| {
            let mut acc = 0_u64;
            for i in 0..*n {
                for j in 0..*n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected quadratic negative control to fail closed, got {quad:?}"
    );

    let alloc_neg = check_scaling(
        "ump3b_wire_neg_unexpected_alloc",
        64,
        RUNS,
        |n| n,
        |n| {
            let v: Vec<u64> = (0..*n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(
        matches!(
            alloc_neg.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected unexpected-alloc negative control to fail closed"
    );
    Ok(())
}
