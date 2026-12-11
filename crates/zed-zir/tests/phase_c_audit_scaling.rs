//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for Phase C
//! `zed-zir` algorithmic complexity fixes:
//! - ZIR-9: `analyze_share` over sequential `ParBool` regions capturing outer RC values
//! - ZIR-10: `plan_module_rc` + `verify_rc_balance` over Gamma tag-guard restitutions
//! - ZIR-16: `tree_shake_module` with `n` `ad_sites` edges

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, FuncId, ModuleBuilder, ParBoolOp, ParamSpec, PrimOp, RegionKind,
    ShareRoots, TreeShakeRoots, ZirAdKind, ZirAdSite, ZirError, ZirModule, ZirType, analyze_share,
    plan_module_rc, tree_shake_module, verify_rc_balance,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn assert_linear(report: &ScalingReport, allow_hard_cap: bool) -> TestRes {
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    let limit = if allow_hard_cap {
        HARD_LIMIT_RATIO
    } else {
        PREFERRED_RATIO
    };
    assert!(
        report.work_ratio <= limit,
        "{} work_ratio {:.2}x exceeded {:.1}x",
        report.name,
        report.work_ratio,
        limit,
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = report.bytes_ratio.ok_or("expected bytes ratio")?;
    assert!(
        br <= limit,
        "{} bytes_ratio {:.2}x exceeded {:.1}x",
        report.name,
        br,
        limit,
    );
    Ok(())
}

fn build_par_bool_outer_str(n: usize) -> Result<(ZirModule, ShareRoots), ZirError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("par_str_chain"),
        &[ParamSpec::typed(None, ZirType::Str)],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let mut last_bool = None;
    for _ in 0..n {
        let (b0, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
        let (_, eq0) = b.emit_prim(
            b0,
            PrimOp::Eq,
            &[ps[0], ps[0]],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        b.set_region_results(b0, &[eq0])?;

        let (b1, _) = b.create_region(RegionKind::ParBoolBranch, &[])?;
        let (_, eq1) = b.emit_prim(
            b1,
            PrimOp::Eq,
            &[ps[0], ps[0]],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        b.set_region_results(b1, &[eq1])?;

        let (_, pb) = b.emit_par_bool(
            root,
            ParBoolOp::And,
            false,
            &[],
            &[b0, b1],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        last_bool = Some(pb);
    }
    if let Some(res) = last_bool {
        b.set_region_results(root, &[res])?;
    }
    Ok((b.finish(), ShareRoots::new()))
}

#[test]
fn zir9_share_promote_par_bool_outer_capture_linear() -> TestRes {
    let report = check_scaling(
        "zir9_share_promote_par_bool",
        64,
        RUNS,
        build_par_bool_outer_str,
        |res| {
            res.as_ref()
                .ok()
                .and_then(|(m, roots)| analyze_share(black_box(m), black_box(roots)).ok())
        },
    )?;
    assert_linear(&report, true)
}

fn build_gamma_tag_guard_chain(n: usize) -> Result<ZirModule, ZirError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let miss = interner.intern("missing");
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let union_ty = ZirType::Union(vec![arr_ty.clone(), ZirType::Atom(Some(miss))]);
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("gamma_restitute_chain"),
        &[
            ParamSpec::typed(None, union_ty),
            ParamSpec::typed(None, arr_ty.clone()),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let mut acc = ps[1];
    for _ in 0..n {
        let (_, is_miss) = b.emit_prim(
            root,
            PrimOp::IsAnyAtom,
            &[ps[0]],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        let (b0, p0) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, arr_ty.clone())],
        )?;
        b.set_region_results(b0, &[p0[0]])?;

        let (b1, p1) = b.create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, arr_ty.clone())],
        )?;
        b.set_region_results(b1, &[p1[0]])?;

        let (_, g) = b.emit_gamma(
            root,
            is_miss,
            &[acc],
            &[b0, b1],
            &[EdgeFact::typed(arr_ty.clone())],
            sp,
        )?;
        acc = g[0];
    }
    b.set_region_results(root, &[acc])?;
    Ok(b.finish())
}

#[test]
fn zir10_rc_restitute_gamma_plan_and_verify_linear() -> TestRes {
    let report = check_scaling(
        "zir10_rc_restitute_gamma",
        48,
        RUNS,
        build_gamma_tag_guard_chain,
        |res| {
            let m = res.as_ref().ok()?;
            let plan = plan_module_rc(black_box(m)).ok()?;
            verify_rc_balance(black_box(m), &plan).ok()?;
            Some(plan.rc_stats())
        },
    )?;
    assert_linear(&report, true)
}

fn build_ad_sites_chain(n: usize) -> Result<ZirModule, ZirError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let mut fids: Vec<FuncId> = Vec::with_capacity(n);
    for i in 0..n {
        let (fid, rid, ps) = b.begin_function(
            interner.intern(&format!("ad_f_{i}")),
            &[ParamSpec::typed(None, ZirType::F64)],
            i == 0,
            sp,
        )?;
        let (_, _z) = b.emit_const(
            rid,
            ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?;
        b.set_region_results(rid, &[ps[0]])?;
        fids.push(fid);
    }
    b.set_entry(fids[0]);
    let mut m = b.finish();
    for i in 0..n.saturating_sub(1) {
        m.ad_sites.push(ZirAdSite {
            func: fids[i],
            primal_func: fids[i + 1],
            kind: ZirAdKind::Vjp,
            axis: 0,
            use_reals: false,
            kinks_zero: false,
            checkpoints: None,
            steps: None,
            lowered: false,
        });
    }
    Ok(m)
}

#[test]
fn zir16_tree_shake_ad_sites_linear() -> TestRes {
    let report = check_scaling(
        "zir16_tree_shake_ad_sites",
        64,
        RUNS,
        build_ad_sites_chain,
        |res| {
            let m = res.as_ref().ok()?;
            let roots = TreeShakeRoots::entry_and_exported();
            tree_shake_module(black_box(m), &roots).ok()
        },
    )?;
    assert_linear(&report, false)
}

#[test]
fn negative_control_quadratic_rejected() -> TestRes {
    let quad = check_scaling(
        "neg_zir_phase_c_quadratic",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * 31 + j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    Ok(())
}
