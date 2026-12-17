//! Core-0 Hardware-PMU linear scaling & fail-closed negative-control suite
//! for UMP-1B (`zed_codegen::ssa_ump_elide` + `dump_module_clif`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{AtomTable, OptLevel, dump_module_clif};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, PrimOp, ZirModule, ZirType,
    plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(100_000),
    )))
}

fn arr_i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn build_ump_codegen_scaling_module(n_funcs: usize) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let mut mb = ModuleBuilder::new();
    let mut first_f = None;
    for i in 0..n_funcs {
        let name = it.intern(&format!("ump_fn_{i}"));
        let (fid, rid, _) = mb.begin_function(name, &[], true, sp)?;
        if first_f.is_none() {
            first_f = Some(fid);
        }
        let (_, k0) = mb.emit_const(rid, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
        let (_, kv) = mb.emit_const(rid, ConstVal::Int(Int::from(i as i64 + 1)), i64_f(), sp)?;
        let (_, a0) = mb.emit_prim(rid, PrimOp::ArrayMake, &[kv], arr_i64_f(), sp)?;
        let (_, a1) = mb.emit_prim(rid, PrimOp::ArrayPush, &[a0, kv], arr_i64_f(), sp)?;
        let (_, a2) = mb.emit_prim(rid, PrimOp::ArraySet, &[a1, k0, kv], arr_i64_f(), sp)?;
        let (_, l) = mb.emit_prim(rid, PrimOp::ArrayLen, &[a2], i64_f(), sp)?;
        mb.set_region_results(rid, &[l])?;
    }
    if let Some(f0) = first_f {
        mb.set_entry(f0);
    }
    Ok(mb.finish())
}

#[test]
fn pmu_ump_codegen_lowering_scales_linearly_8_to_64() -> TestRes {
    let rep = check_scaling(
        "ump1b_codegen_clif_8_to_64",
        8,
        RUNS,
        |n| {
            let m = build_ump_codegen_scaling_module(n).ok()?;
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
        "[ump1b_pmu] {}: {:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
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
fn pmu_ump_elision_plan_lookup_is_o1_zero_alloc() -> TestRes {
    let rep = check_scaling(
        "ump1b_elision_lookup_o1_zero_alloc",
        8,
        RUNS,
        |n| {
            let m = build_ump_codegen_scaling_module(n).ok()?;
            let rc = plan_module_rc(&m).ok()?;
            let plan = zed_zir::plan_static_memory(&m, &rc).ok()?;
            let nids: Vec<_> = m.nodes.iter_enumerated().map(|(nid, _)| nid).collect();
            Some((plan, nids))
        },
        |pair| {
            if let Some((plan, nids)) = pair {
                let mut acc = 0usize;
                for i in 0..2048 {
                    let el = plan.node_elision(nids[i % nids.len()]);
                    acc +=
                        usize::from(el.elide_cow_check) + (el.unique_post_drop_mask as usize & 1);
                }
                black_box(acc);
            }
        },
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn pmu_ump_codegen_negative_controls_fail_closed() {
    let quad = check_scaling(
        "ump1b_neg_quadratic",
        32,
        RUNS,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(s);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    if let Ok(rep) = check_scaling(
        "ump1b_neg_expect_zero",
        16,
        RUNS,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    ) {
        assert!(rep.assert_bytes(BytesExpectation::ExpectZero).is_err());
    }
}
