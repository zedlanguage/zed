//! Hardware-PMU `1x -> 8x` compile-time scaling benchmarks for `zed-opt`
//! (`ZED_BENCH_REQUIRE_PMU=1`):
//! 1. Wide independent lockstep `Theta` loops (`Law 13 FixFusion`, `O(V + E)`).
//! 2. Deeply nested horizontal fusion candidate regions (`fuse_module`, `O(V + E)`).
//! 3. Nested-`Gamma` depth `64 -> 512` purity caching in BOTH `optimize_laws`
//!    and `fuse_module` (`O(V + E)`, eliminating `O(d^2)` rescanning).
//! 4. Quadratic negative control proving the PMU gate fails on `O(n^2)`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{FuseConfig, LawConfig, apply_law, fuse_module, optimize_laws};
use zed_span::Span;
use zed_verify::{AlgebraLawId, validate_verify_cert};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirModule,
    ZirType,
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
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn assert_linear(report: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    println!(
        "{}: {:?} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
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

struct OptFixture {
    module: ZirModule,
    interner: Interner,
}

fn build_wide_theta_fixture(n: usize) -> Result<OptFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let f = interner.intern("wide_theta");
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let mut results = Vec::with_capacity(n);
    for i in 0..n {
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, lim) = b.emit_const(tb, ConstVal::Int(Int::from(6)), f_int(), sp())?;
        let (_, ci) = b.emit_const(tb, ConstVal::Int(Int::from((i as i64) + 1)), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], ci], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, lim], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, na])?;
        let (_, outs) = b.emit_theta(rid, tb, &[c0, c0], &[f_int(), f_int()], sp())?;
        results.push(outs[1]);
    }
    let mut acc = c0;
    for r in results {
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[acc, r], f_int(), sp())?;
        acc = sum;
    }
    b.set_region_results(rid, &[acc])?;
    Ok(OptFixture {
        module: b.finish(),
        interner,
    })
}

fn emit_sum_loop(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    k: i64,
) -> Result<ValueId, Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[z])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, ck) = b.emit_const(tb, ConstVal::Int(Int::from(k)), f_int(), sp())?;
    let (_, y) = b.emit_prim(tb, PrimOp::Mul, &[x, ck], f_int(), sp())?;
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], y], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, ct) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[ct, ni, na])?;
    let (_, t) = b.emit_theta(lb, tb, &[z, z], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[t[1]])?;
    let (_, g) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    Ok(g[0])
}

fn build_nested_horiz_fixture(depth: usize) -> Result<OptFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let f = interner.intern("nested_horiz");
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        f,
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let mut shells: Vec<(RegionId, RegionId, Vec<ValueId>)> = Vec::with_capacity(depth);
    for _ in 0..depth {
        let (eb, _) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(f_bool()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, c0) = b.emit_const(eb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        b.set_region_results(eb, &[c0])?;
        let (tb, tps) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(f_bool()), ParamSpec::new(f_arr_int())],
        )?;
        shells.push((eb, tb, tps));
    }
    let mut inner_res: Option<ValueId> = None;
    for level in (0..depth).rev() {
        let (_, tb, ref tps) = shells[level];
        let s1 = emit_sum_loop(&mut b, tb, tps[1], (level as i64) + 1)?;
        let s2 = emit_sum_loop(&mut b, tb, tps[1], (level as i64) + 2)?;
        let (_, pair_sum) = b.emit_prim(tb, PrimOp::Add, &[s1, s2], f_int(), sp())?;
        let out = if let Some(child_v) = inner_res {
            let (_, combined) =
                b.emit_prim(tb, PrimOp::Add, &[pair_sum, child_v], f_int(), sp())?;
            combined
        } else {
            pair_sum
        };
        b.set_region_results(tb, &[out])?;
        let (parent_rid, p_cond, p_arr) = if level == 0 {
            (root, ps[0], ps[1])
        } else {
            (
                shells[level - 1].1,
                shells[level - 1].2[0],
                shells[level - 1].2[1],
            )
        };
        let (eb_l, tb_l, _) = shells[level];
        let (_, g) = b.emit_gamma(
            parent_rid,
            p_cond,
            &[p_cond, p_arr],
            &[eb_l, tb_l],
            &[f_int()],
            sp(),
        )?;
        inner_res = Some(g[0]);
    }
    let final_v = inner_res.ok_or("empty depth")?;
    b.set_region_results(root, &[final_v])?;
    Ok(OptFixture {
        module: b.finish(),
        interner,
    })
}

fn build_nested_gamma_depth_fixture(depth: usize) -> Result<OptFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let f = interner.intern("nested_gamma_depth");
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        f,
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_arr_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    // Live horizontal fusion producer/consumer pair straddling a depth-`depth` nested
    // Gamma chain where every level's inner Gamma is unused (`DeadPruning` queries all
    // `depth` levels; `fuse_module` checks intervening purity across all `depth` levels).
    let s1 = emit_sum_loop(&mut b, root, ps[1], 3)?;
    let mut shells: Vec<(RegionId, RegionId, ValueId)> = Vec::with_capacity(depth);
    for _ in 0..depth {
        let (eb, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_bool())])?;
        let (_, c0) = b.emit_const(eb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        b.set_region_results(eb, &[c0])?;
        let (tb, tps) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_bool())])?;
        shells.push((eb, tb, tps[0]));
    }
    for level in (0..depth).rev() {
        let (eb, tb, _) = shells[level];
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        b.set_region_results(tb, &[one])?;
        let (parent_rid, p_cond) = if level == 0 {
            (root, ps[0])
        } else {
            (shells[level - 1].1, shells[level - 1].2)
        };
        let _ = b.emit_gamma(parent_rid, p_cond, &[p_cond], &[eb, tb], &[f_int()], sp())?;
    }
    let s2 = emit_sum_loop(&mut b, root, ps[1], 5)?;
    let (_, sum) = b.emit_prim(root, PrimOp::Add, &[s1, s2], f_int(), sp())?;
    b.set_region_results(root, &[sum])?;
    Ok(OptFixture {
        module: b.finish(),
        interner,
    })
}

#[test]
fn zed_opt_r3_hardware_pmu_scaling_1x_to_8x() -> BenchRes {
    // 1. Wide independent Theta loops (32 -> 256) with FixFusion.
    let theta_rep = check_scaling(
        "opt_wide_theta_fix_fusion_1x_to_8x",
        32,
        256,
        |n| build_wide_theta_fixture(n).unwrap_or_else(|_| std::process::abort()),
        |fx| {
            let r = apply_law(
                &fx.module,
                &fx.interner,
                AlgebraLawId::FixFusion,
                &LawConfig::release(),
            );
            assert!(r.as_ref().is_ok_and(|res| !res.cert.steps.is_empty()));
            black_box(r)
        },
    )?;
    assert_linear(&theta_rep, BytesExpectation::MustAllocate)?;

    // 2. Deeply nested horizontal fusion regions (16 -> 128).
    let horiz_rep = check_scaling(
        "opt_nested_horizontal_fusion_1x_to_8x",
        16,
        128,
        |n| build_nested_horiz_fixture(n).unwrap_or_else(|_| std::process::abort()),
        |fx| {
            let r = fuse_module(&fx.module, &fx.interner, &FuseConfig::default());
            assert!(r.as_ref().is_ok_and(|res| {
                !res.cert.steps.is_empty() && validate_verify_cert(&res.cert).is_ok()
            }));
            black_box(r)
        },
    )?;
    assert_linear(&horiz_rep, BytesExpectation::MustAllocate)?;

    // 3. Nested-Gamma depth 64 -> 512 in optimize_laws AND fuse_module.
    let gamma_law_rep = check_scaling(
        "opt_nested_gamma_depth_64_to_512_laws",
        64,
        512,
        |d| build_nested_gamma_depth_fixture(d).unwrap_or_else(|_| std::process::abort()),
        |fx| {
            let r = optimize_laws(&fx.module, &fx.interner, &LawConfig::release());
            assert!(r.as_ref().is_ok_and(|res| !res.cert.steps.is_empty()));
            black_box(r)
        },
    )?;
    assert_linear(&gamma_law_rep, BytesExpectation::MustAllocate)?;

    let gamma_fuse_rep = check_scaling(
        "opt_nested_gamma_depth_64_to_512_fuse",
        64,
        512,
        |d| build_nested_gamma_depth_fixture(d).unwrap_or_else(|_| std::process::abort()),
        |fx| {
            let r = fuse_module(&fx.module, &fx.interner, &FuseConfig::default());
            assert!(r.as_ref().is_ok_and(|res| !res.cert.steps.is_empty()));
            black_box(r)
        },
    )?;
    assert_linear(&gamma_fuse_rep, BytesExpectation::MustAllocate)?;

    // 4. Explicit quadratic negative control proving the PMU gate rejects O(n^2).
    let neg_res = check_scaling(
        "opt_r3_quadratic_negative_control",
        128,
        1024,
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
    assert!(
        matches!(neg_res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must be rejected by PMU scaling gate (got {neg_res:?})"
    );
    Ok(())
}
