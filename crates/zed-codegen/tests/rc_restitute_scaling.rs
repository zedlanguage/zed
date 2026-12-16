//! `ZED_BENCH_REQUIRE_PMU=1` `1x -> 8x` scaling benchmarks proving `O(1)` (`1.00x`)
//! heap-byte allocation on:
//! 1. `PVec` `else #outOfBounds -> xs` tail loop (§2.4.1 built-in restitution),
//! 2. `PMap` user `update_checked(m, k, v) else #notFound -> m` tail loop (§2.4.1 user fn),
//! 3. Record-nested `state with { xs = ... }` Version 1 & Version 2 tail loops (§2.4.2 + §2.4.1).
//!
//! Also verifies 100% persistence on dynamically shared (`rc == 2`) inputs.

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::SymId;
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_zir::{DomainSummary, EdgeFact, FuncId, IntInterval, ModuleRcPlan, ZirModule, ZirType};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
pub(crate) type BenchModule = (ZirModule, ModuleRcPlan, AtomTable, FuncId, FuncId);
pub(crate) type RecordBenchModule = (
    ZirModule,
    ModuleRcPlan,
    AtomTable,
    FuncId,
    FuncId,
    SymId,
    SymId,
);

pub(crate) fn bounded(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn assert_o1_bytes(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: n={}..{} metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.small_n,
        rep.large_n,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} exceeded {:.1}x work ratio: {:.2}x",
        rep.name,
        PREFERRED_RATIO,
        rep.work_ratio
    );
    assert!(
        rep.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} failed MustAllocate: {rep:?}",
        rep.name
    );
    assert!(
        rep.bytes_ratio.is_some(),
        "{} must report a non-zero baseline bytes_ratio (got None): {rep:?}",
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= 1.25,
            "{} allocated O(N) heap bytes instead of O(1): bytes_ratio={:.2}x ({}->{})",
            rep.name,
            br,
            rep.bytes_small,
            rep.bytes_large
        );
    }
}

#[path = "rc_restitute_scaling/builders.rs"]
mod builders;
use builders::{build_pmap_checked_loop, build_pvec_restitute_loop, build_record_nested_loop};

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn rc_restitute_and_dismantle_o1_heap_bytes_and_shared_persistence() -> TestRes {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        // 1. PVec else #outOfBounds -> xs loop: O(1) heap bytes + shared persistence.
        let (mv, rcv, av, fid_vrun, fid_v) = build_pvec_restitute_loop()?;
        let jit_v = JitModule::compile(
            &mv,
            &rcv,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: av,
                enable_proof_opts: true,
            },
        )?;
        assert_eq!(jit_v.opt_stats().tail_calls_lowered, 1);
        let rep_v = check_scaling(
            "pvec_else_restitute_o1_bytes",
            4_000,
            5,
            |n| n as i64,
            |&steps| {
                let mut rt = RtContext::new(32);
                let res = jit_v
                    .call_func(fid_vrun, &mut rt, &[Word::int(steps)])
                    .expect("PVec restitute call must succeed");
                let allocs = rt.heap.stats().total_allocs;
                assert!(allocs <= 4, "PVec restitute loop allocated O(N): {allocs}");
                let is_flat = rt.heap.header(res).is_ok_and(|h| {
                    matches!(h.tag, zed_rt::ObjTag::FlatI64 | zed_rt::ObjTag::FlatF64)
                });
                assert!(
                    is_flat || rt.heap.stats().total_reuses >= (steps as u64) / 4,
                    "expected in-place reuse or inline FlatI64 mutation"
                );
                assert_eq!(rt.heap.pvec_get(res, 1).expect("pvec_get"), Word::int(1));
                rt.heap.dec_rc(res).expect("dec_rc");
                assert_eq!(rt.heap.live_objects(), 0);
                black_box(allocs);
            },
        )?;
        assert_o1_bytes(&rep_v);

        // Shared (rc == 2) PVec persistence check.
        let mut rt_sv = RtContext::new(32);
        let pv_orig = rt_sv.heap.alloc_pvec(&[
            Word::int(10),
            Word::int(20),
            Word::int(30),
            Word::int(40),
            Word::int(50),
            Word::int(60),
            Word::int(70),
            Word::int(80),
        ])?;
        let pv_upd = jit_v.call_func(fid_v, &mut rt_sv, &[Word::int(32), pv_orig])?;
        assert_eq!(rt_sv.heap.pvec_get(pv_orig, 1)?, Word::int(20));
        assert_eq!(rt_sv.heap.pvec_get(pv_upd, 1)?, Word::int(1));
        rt_sv.heap.dec_rc(pv_upd)?;
        rt_sv.heap.dec_rc(pv_orig)?;
        assert_eq!(rt_sv.heap.live_objects(), 0);

        // 2. PMap user update_checked(m, k, v) else #notFound -> m loop: O(1) heap bytes + shared persistence.
        let (mm, rcm, am, fid_mrun, fid_m) = build_pmap_checked_loop()?;
        let jit_m = JitModule::compile(
            &mm,
            &rcm,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: am,
                enable_proof_opts: true,
            },
        )?;
        assert_eq!(jit_m.opt_stats().tail_calls_lowered, 1);
        let rep_m = check_scaling(
            "pmap_user_checked_restitute_o1_bytes",
            2_000,
            5,
            |n| n as i64,
            |&steps| {
                let mut rt = RtContext::new(32);
                let res = jit_m
                    .call_func(fid_mrun, &mut rt, &[Word::int(steps)])
                    .expect("PMap restitute call must succeed");
                let allocs = rt.heap.stats().total_allocs;
                assert!(
                    allocs <= 20,
                    "PMap checked restitute loop allocated O(N): {allocs}"
                );
                assert_eq!(
                    rt.heap.pmap_get(res, Word::int(1)).expect("pmap_get"),
                    Some(Word::int(1))
                );
                rt.heap.dec_rc(res).expect("dec_rc");
                assert_eq!(rt.heap.live_objects(), 0);
                black_box(allocs);
            },
        )?;
        assert_o1_bytes(&rep_m);

        // Shared (rc == 2) PMap persistence check.
        let mut rt_sm = RtContext::new(32);
        let pairs: Vec<(Word, Word)> = (0..8).map(|i| (Word::int(i), Word::int(100 + i))).collect();
        let pm_orig = rt_sm.heap.alloc_pmap(&pairs)?;
        let pm_upd = jit_m.call_func(fid_m, &mut rt_sm, &[Word::int(32), pm_orig])?;
        assert_eq!(
            rt_sm.heap.pmap_get(pm_orig, Word::int(3))?,
            Some(Word::int(103))
        );
        assert_eq!(
            rt_sm.heap.pmap_get(pm_upd, Word::int(3))?,
            Some(Word::int(3))
        );
        rt_sm.heap.dec_rc(pm_upd)?;
        rt_sm.heap.dec_rc(pm_orig)?;
        assert_eq!(rt_sm.heap.live_objects(), 0);

        // 3. Record-nested PVec + else #outOfBounds -> ... Version 1 & Version 2: O(1) heap bytes!
        for version2 in [false, true] {
            let (mr, rcr, ar, fid_rrun, fid_r, f_xs, f_cnt) = build_record_nested_loop(version2)?;
            let jit_r = JitModule::compile(
                &mr,
                &rcr,
                JitConfig {
                    opt_level: OptLevel::Speed,
                    atoms: ar,
                    enable_proof_opts: true,
                },
            )?;
            assert_eq!(jit_r.opt_stats().tail_calls_lowered, 1);
            let label = if version2 {
                "record_dismantle_else_v2_o1_bytes"
            } else {
                "record_dismantle_else_v1_o1_bytes"
            };
            let rep_r = check_scaling(
                label,
                2_000,
                5,
                |n| n as i64,
                |&steps| {
                    let mut rt = RtContext::new(32);
                    let res = jit_r
                        .call_func(fid_rrun, &mut rt, &[Word::int(steps)])
                        .expect("record restitute call must succeed");
                    let allocs = rt.heap.stats().total_allocs;
                    assert!(allocs <= 6, "{label} allocated O(N): {allocs}");
                    assert_eq!(
                        rt.heap.record_get(res, f_cnt.0).expect("record_get cnt"),
                        Word::int(steps)
                    );
                    let xs_w = rt.heap.record_get(res, f_xs.0).expect("record_get xs");
                    assert_eq!(rt.heap.pvec_get(xs_w, 1).expect("pvec_get"), Word::int(1));
                    rt.heap.dec_rc(res).expect("dec_rc");
                    assert_eq!(rt.heap.live_objects(), 0);
                    black_box(allocs);
                },
            )?;
            assert_o1_bytes(&rep_r);

            // Shared (rc == 2) Record persistence check.
            let mut rt_sr = RtContext::new(32);
            let pv = rt_sr.heap.alloc_pvec(&[
                Word::int(10),
                Word::int(20),
                Word::int(30),
                Word::int(40),
                Word::int(50),
                Word::int(60),
                Word::int(70),
                Word::int(80),
            ])?;
            let r_orig = rt_sr
                .heap
                .alloc_record(&[(f_cnt.0, Word::int(0)), (f_xs.0, pv)])?;
            rt_sr.heap.dec_rc(pv)?;
            let r_upd = jit_r.call_func(fid_r, &mut rt_sr, &[Word::int(32), r_orig])?;
            assert_eq!(rt_sr.heap.record_get(r_orig, f_cnt.0)?, Word::int(0));
            assert_eq!(
                rt_sr
                    .heap
                    .pvec_get(rt_sr.heap.record_get(r_orig, f_xs.0)?, 5)?,
                Word::int(60)
            );
            assert_eq!(rt_sr.heap.record_get(r_upd, f_cnt.0)?, Word::int(32));
            assert_eq!(
                rt_sr
                    .heap
                    .pvec_get(rt_sr.heap.record_get(r_upd, f_xs.0)?, 5)?,
                Word::int(5)
            );
            rt_sr.heap.dec_rc(r_upd)?;
            rt_sr.heap.dec_rc(r_orig)?;
            assert_eq!(rt_sr.heap.live_objects(), 0);
        }
        Ok(())
    }
}

#[test]
fn scaling_negative_controls_prove_harness_can_fail() -> Result<(), Box<dyn std::error::Error>> {
    use zed_benchkit::{BenchError, BytesExpectation, black_box, check_scaling};
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        2,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let neg_alloc = check_scaling(
        "neg_ctrl_alloc",
        64,
        2,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
