//! Hardware-PMU `1x -> 8x` scaling benchmarks for `zed-opt::rec_fuse` (`R4-02b`):
//! 1. Compiler pass `optimize_rec_fuse` + `verify_rec_fuse_cert` scaling actual fusion-site
//!    count `k = 32 -> 256` (`steps_applied == k`, `steps_verified == k`, `O((V + E) log F)`,
//!    `BytesExpectation::MustAllocate`).
//! 2. Zero-fusion lazy-clone pass scaling (`64 -> 512` worker functions, `steps_applied == 0`,
//!    `O(V + E)`, `BytesExpectation::MustAllocate`).
//! 3. Zero-allocation deforested stream fold (`eval_rec_fuse_deforest_in_place`,
//!    `0 -> 0` B `BytesExpectation::ExpectZero`).
//! 4. Zero-allocation unique in-place Value-Hole TRMC 2-stage chain
//!    (`eval_rec_fuse_trmc_in_place`, `0 -> 0` B `BytesExpectation::ExpectZero`).
//! 5. Quadratic and `ExpectZero` negative controls proving the PMU scaling checks reject violations.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{
    RecFuseConfig, RecFuseFoldOp, RecFuseStageOp, eval_rec_fuse_deforest_in_place,
    eval_rec_fuse_trmc_in_place, optimize_rec_fuse,
};
use zed_span::Span;
use zed_verify::verify_rec_fuse_cert;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ValueHoleNode, ZirModule, ZirType,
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

struct RecFuseFixture {
    module: ZirModule,
    interner: Interner,
    expected_steps: usize,
}

fn add_trmc_map(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    name: &str,
    nil: zed_intern::SymId,
    mul_k: i64,
) -> Result<FuncId, Box<dyn Error>> {
    let sym = interner.intern(name);
    let (fid, rid, ps) = b.begin_function(sym, &[ParamSpec::new(f_unk())], false, sp())?;
    let (_, is_n) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?;
    let (br_r, rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, hd) = b.emit_prim(br_r, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(br_r, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let (_, cm) = b.emit_const(br_r, ConstVal::Int(Int::from(mul_k)), f_int(), sp())?;
    let (_, mapped) = b.emit_prim(br_r, PrimOp::Mul, &[hd, cm], f_int(), sp())?;
    let (_, rec) = b.emit_apply(br_r, ApplyTarget::Direct(fid), &[tl], &[f_unk()], sp())?;
    let (_, cons) = b.emit_prim(br_r, PrimOp::TupleMake, &[mapped, rec[0]], f_unk(), sp())?;
    b.set_region_results(br_r, &[cons])?;
    let (br_b, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, nv) = b.emit_const(br_b, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(br_b, &[nv])?;
    let (_, g) = b.emit_gamma(rid, is_n, &[ps[0]], &[br_r, br_b], &[f_unk()], sp())?;
    b.set_region_results(rid, &[g[0]])?;
    Ok(fid)
}

fn add_tail_sum(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    nil: zed_intern::SymId,
) -> Result<FuncId, Box<dyn Error>> {
    let sym = interner.intern("sum_list");
    let specs = [ParamSpec::new(f_unk()), ParamSpec::new(f_int())];
    let (fid, rid, ps) = b.begin_function(sym, &specs, false, sp())?;
    let (_, is_n) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?;
    let (br_r, rp) = b.create_region(RegionKind::GammaBranch, &specs)?;
    let (_, hd) = b.emit_prim(br_r, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(br_r, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let (_, nacc) = b.emit_prim(br_r, PrimOp::Add, &[rp[1], hd], f_int(), sp())?;
    let (_, tail) = b.emit_apply(
        br_r,
        ApplyTarget::Direct(fid),
        &[tl, nacc],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(br_r, &[tail[0]])?;
    let (br_b, bp) = b.create_region(RegionKind::GammaBranch, &specs)?;
    b.set_region_results(br_b, &[bp[1]])?;
    let (_, g) = b.emit_gamma(rid, is_n, &ps, &[br_r, br_b], &[f_int()], sp())?;
    b.set_region_results(rid, &[g[0]])?;
    Ok(fid)
}

/// Builds a valid module with `k` distinct fusible caller functions (`k / 2` `RecDeforest`
/// sites + `k / 2` `TrmcStageFuse` sites) so both `optimize_rec_fuse` and
/// `verify_rec_fuse_cert` scale with actual step count `k`.
fn build_scaled_k_fusion_sites_module(k: usize) -> Result<RecFuseFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let mut b = ModuleBuilder::new();
    let map1 = add_trmc_map(&mut b, &mut interner, "map1", nil, 3)?;
    let map2 = add_trmc_map(&mut b, &mut interner, "map2", nil, 5)?;
    let sum_f = add_tail_sum(&mut b, &mut interner, nil)?;

    for i in 0..k {
        let name = interner.intern(&format!("caller_{i}"));
        let (fid, rid, ps) = b.begin_function(name, &[ParamSpec::new(f_unk())], i == 0, sp())?;
        if i == 0 {
            b.set_entry(fid);
        }
        if i % 2 == 0 {
            let (_, m1) =
                b.emit_apply(rid, ApplyTarget::Direct(map1), &[ps[0]], &[f_unk()], sp())?;
            let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, ans) = b.emit_apply(
                rid,
                ApplyTarget::Direct(sum_f),
                &[m1[0], z0],
                &[f_int()],
                sp(),
            )?;
            b.set_region_results(rid, &[ans[0]])?;
        } else {
            let (_, m1) =
                b.emit_apply(rid, ApplyTarget::Direct(map1), &[ps[0]], &[f_unk()], sp())?;
            let (_, m2) =
                b.emit_apply(rid, ApplyTarget::Direct(map2), &[m1[0]], &[f_unk()], sp())?;
            b.set_region_results(rid, &[m2[0]])?;
        }
    }
    Ok(RecFuseFixture {
        module: b.finish(),
        interner,
        expected_steps: k,
    })
}

/// Builds a non-fusible module of `n` arithmetic worker functions (exercising the zero-fusion
/// lazy-clone fast path in `O(V + E)`).
fn build_zero_fusion_workers_module(n: usize) -> Result<RecFuseFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    for i in 0..n {
        let name = interner.intern(&format!("worker_{i}"));
        let (fid, wrid, wps) = b.begin_function(name, &[ParamSpec::new(f_int())], i == 0, sp())?;
        if i == 0 {
            b.set_entry(fid);
        }
        let mut cur = wps[0];
        for c in 1..=6i64 {
            let (_, ck) = b.emit_const(wrid, ConstVal::Int(Int::from(c)), f_int(), sp())?;
            cur = b.emit_prim(wrid, PrimOp::Add, &[cur, ck], f_int(), sp())?.1;
        }
        b.set_region_results(wrid, &[cur])?;
    }
    Ok(RecFuseFixture {
        module: b.finish(),
        interner,
        expected_steps: 0,
    })
}

/// Builds ONE caller function containing `k` live independent `map1(xs) |> sum_list`
/// pairs summed together so both `optimize_rec_fuse` and `verify_rec_fuse_cert` must
/// batch all `k` sites in a single `O(|caller|)` pass (`#1077` Fix 3).
fn build_same_caller_k_pairs_module(k: usize) -> Result<RecFuseFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let mut b = ModuleBuilder::new();
    let map1 = add_trmc_map(&mut b, &mut interner, "map1", nil, 3)?;
    let sum_f = add_tail_sum(&mut b, &mut interner, nil)?;
    let sym = interner.intern("same_caller_batch");
    let (fid, rid, ps) = b.begin_function(sym, &[ParamSpec::new(f_unk())], true, sp())?;
    b.set_entry(fid);
    let mut acc: Option<zed_zir::ValueId> = None;
    for _ in 0..k {
        let (_, m1) = b.emit_apply(rid, ApplyTarget::Direct(map1), &[ps[0]], &[f_unk()], sp())?;
        let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, s) = b.emit_apply(
            rid,
            ApplyTarget::Direct(sum_f),
            &[m1[0], z0],
            &[f_int()],
            sp(),
        )?;
        acc = Some(match acc {
            None => s[0],
            Some(prev) => {
                b.emit_prim(rid, PrimOp::Add, &[prev, s[0]], f_int(), sp())?
                    .1
            }
        });
    }
    let out = acc.ok_or("k must be >= 1")?;
    b.set_region_results(rid, &[out])?;
    Ok(RecFuseFixture {
        module: b.finish(),
        interner,
        expected_steps: k,
    })
}

#[test]
fn rec_fuse_scaling_suite() -> BenchRes {
    rec_fuse_k_sites_pipeline_1x_to_8x()?;
    rec_fuse_same_caller_16_to_128_pairs_1x_to_8x()?;
    rec_fuse_zero_fusion_lazy_clone_1x_to_8x()?;
    rec_fuse_deforest_zero_alloc_stream_1x_to_8x()?;
    rec_fuse_trmc_unique_inplace_zero_alloc_1x_to_8x()?;
    rec_fuse_quadratic_negative_control()?;
    rec_fuse_expect_zero_negative_control()?;
    Ok(())
}

fn rec_fuse_same_caller_16_to_128_pairs_1x_to_8x() -> BenchRes {
    let cfg = RecFuseConfig {
        verify_after: false,
        ..RecFuseConfig::release()
    };
    let report = check_scaling(
        "rec_fuse_same_caller_16_to_128_pairs_1x_to_8x",
        16,
        5,
        |k| build_same_caller_k_pairs_module(k).ok(),
        |fx_opt| {
            assert!(fx_opt.is_some(), "same-caller k-pairs fixture build failed");
            let fx = fx_opt.as_ref()?;
            let res_r = optimize_rec_fuse(&fx.module, &fx.interner, &cfg);
            assert!(res_r.is_ok(), "optimize_rec_fuse failed: {res_r:?}");
            let res = res_r.ok()?;
            let rep_r = verify_rec_fuse_cert(&fx.module, &res.module, &res.cert, &fx.interner);
            assert!(rep_r.is_ok(), "verify_rec_fuse_cert failed: {rep_r:?}");
            let rep = rep_r.ok()?;
            assert_eq!(res.stats.steps_applied, fx.expected_steps);
            assert_eq!(rep.steps_verified, fx.expected_steps);
            Some(black_box((res, rep)))
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;
    Ok(())
}

fn rec_fuse_k_sites_pipeline_1x_to_8x() -> BenchRes {
    let cfg = RecFuseConfig {
        verify_after: false,
        ..RecFuseConfig::release()
    };
    let report = check_scaling(
        "rec_fuse_k_sites_pipeline_1x_to_8x",
        32,
        5,
        |k| build_scaled_k_fusion_sites_module(k).ok(),
        |fx_opt| {
            assert!(fx_opt.is_some(), "k-sites fixture build failed");
            let fx = fx_opt.as_ref()?;
            let res_r = optimize_rec_fuse(&fx.module, &fx.interner, &cfg);
            assert!(res_r.is_ok(), "optimize_rec_fuse failed: {res_r:?}");
            let res = res_r.ok()?;
            let rep_r = verify_rec_fuse_cert(&fx.module, &res.module, &res.cert, &fx.interner);
            assert!(rep_r.is_ok(), "verify_rec_fuse_cert failed: {rep_r:?}");
            let rep = rep_r.ok()?;
            assert_eq!(res.stats.steps_applied, fx.expected_steps);
            assert_eq!(rep.steps_verified, fx.expected_steps);
            // Return owned optimization + verification outputs so `Drop` runs outside PMU window.
            Some(black_box((res, rep)))
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;
    Ok(())
}

fn rec_fuse_zero_fusion_lazy_clone_1x_to_8x() -> BenchRes {
    let cfg = RecFuseConfig::release();
    let report = check_scaling(
        "rec_fuse_zero_fusion_lazy_clone_1x_to_8x",
        64,
        5,
        |n| build_zero_fusion_workers_module(n).ok(),
        |fx_opt| {
            assert!(fx_opt.is_some(), "zero-fusion fixture build failed");
            let fx = fx_opt.as_ref()?;
            let res_r = optimize_rec_fuse(&fx.module, &fx.interner, &cfg);
            assert!(res_r.is_ok(), "optimize_rec_fuse failed: {res_r:?}");
            let res = res_r.ok()?;
            assert_eq!(res.stats.steps_applied, 0);
            assert_eq!(res.cert.before_digest, res.cert.after_digest);
            Some(black_box(res))
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;
    Ok(())
}

fn rec_fuse_deforest_zero_alloc_stream_1x_to_8x() -> BenchRes {
    let stage1 = RecFuseStageOp::MapAffine { scale: 3, bias: 7 };
    let report = check_scaling(
        "rec_fuse_deforest_zero_alloc_stream_1x_to_8x",
        512,
        5,
        |n| (0..n as i64).collect::<Vec<i64>>(),
        |data| {
            let (out, stats) = eval_rec_fuse_deforest_in_place(data, stage1, RecFuseFoldOp::Sum, 0);
            assert_eq!(stats.intermediate_cell_allocs, 0);
            assert_eq!(stats.output_cell_allocs, 0);
            assert!(out.is_ok(), "deforest stream failed: {out:?}");
            black_box(out.unwrap_or(0))
        },
    )?;
    assert_linear(&report, BytesExpectation::ExpectZero)?;
    Ok(())
}

fn rec_fuse_trmc_unique_inplace_zero_alloc_1x_to_8x() -> BenchRes {
    let s1 = RecFuseStageOp::MapAffine { scale: 2, bias: 5 };
    let s2 = RecFuseStageOp::MapAffine { scale: 3, bias: -1 };
    let report = check_scaling_fresh(
        "rec_fuse_trmc_unique_inplace_zero_alloc_1x_to_8x",
        512,
        5,
        |n| {
            (0..n)
                .map(|i| ValueHoleNode {
                    head: i as i64,
                    tail: (i + 1 < n).then_some(i + 1),
                    rc: 1,
                })
                .collect::<Vec<ValueHoleNode>>()
        },
        |mut arena| {
            let head = (!arena.is_empty()).then_some(0);
            let (res, stats) = eval_rec_fuse_trmc_in_place(&mut arena, head, s1, s2, true);
            assert!(res.is_ok(), "trmc in-place failed: {res:?}");
            assert_eq!(stats.intermediate_cell_allocs, 0);
            assert_eq!(stats.output_cell_allocs, 0);
            // Return owned `arena` so `Vec` deallocation runs outside the measured PMU window.
            black_box((res.is_ok(), arena))
        },
    )?;
    assert_linear(&report, BytesExpectation::ExpectZero)?;
    Ok(())
}

fn rec_fuse_quadratic_negative_control() -> BenchRes {
    let res = check_scaling(
        "rec_fuse_quadratic_negative_control",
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

fn rec_fuse_expect_zero_negative_control() -> BenchRes {
    let report = check_scaling(
        "rec_fuse_expect_zero_negative_control",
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
