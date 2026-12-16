//! `O(n log n)` 1x-vs-8x hardware-PMU scaling benchmarks for `zed-zir` static
//! share analysis (`analyze_share`) and independent soundness verification
//! (`verify_share_plan`) across DAG call chains, mutually recursive Tarjan SCCs,
//! and wide parallel `Theta` fanouts.

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, assert_bytes_ratio, assert_work_expectation, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ShareRoots, ZirError, ZirModule, ZirType, analyze_share, verify_share_plan,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn f(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ty)
}

fn f_i64() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0i64),
        Int::from(10_000i64),
    )))
}

fn assert_scaling(report: &ScalingReport) -> Result<(), BenchError> {
    println!(
        "{}: {:?} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio,
    );
    assert_bytes_ratio(report, BytesExpectation::MustAllocate)?;
    assert_work_expectation(report, WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x > {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        report.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
        "{} bytes_ratio {:?} > {:.1}x",
        report.name,
        report.bytes_ratio,
        PREFERRED_RATIO
    );
    Ok(())
}

/// Builds a linear chain of `n` functions `f_0 -> f_1 -> ... -> f_{n-1}` with
/// containers, `Gamma` branches, and a parallel sink `f_{n-1}`.
fn build_dag_chain(n: usize) -> Result<(ZirModule, ShareRoots), ZirError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let arr_ty = ZirType::Array(Box::new(ZirType::Str));

    let mut fids = Vec::with_capacity(n);
    let mut regions = Vec::with_capacity(n);
    let mut params = Vec::with_capacity(n);
    for i in 0..n {
        let name = interner.intern(&format!("dag_{i}"));
        let (fid, rid, ps) = b.begin_function(
            name,
            &[ParamSpec::new(f(arr_ty.clone())), ParamSpec::new(f_i64())],
            i == 0,
            sp,
        )?;
        fids.push(fid);
        regions.push(rid);
        params.push(ps);
    }
    b.set_entry(fids[0]);

    for i in 0..n {
        let rid = regions[i];
        let p_arr = params[i][0];
        let p_idx = params[i][1];
        let (_, elem) = b.emit_prim(rid, PrimOp::ArrayGet, &[p_arr, p_idx], f(ZirType::Str), sp)?;
        let (_, next_arr) = b.emit_prim(
            rid,
            PrimOp::ArrayPush,
            &[p_arr, elem],
            f(arr_ty.clone()),
            sp,
        )?;
        let out_val = if i + 1 < n {
            let (_, outs) = b.emit_apply(
                rid,
                ApplyTarget::Direct(fids[i + 1]),
                &[next_arr, p_idx],
                &[f(arr_ty.clone())],
                sp,
            )?;
            outs[0]
        } else {
            next_arr
        };
        b.set_region_results(rid, &[out_val])?;
    }

    let roots = ShareRoots::new().with_parallel_func(fids[n - 1]);
    Ok((b.finish(), roots))
}

/// Builds a mutually recursive `n`-function call cycle (`f_0 -> f_1 -> ... -> f_{n-1} -> f_0`)
/// exercising `tarjan_scc` and monotone CSR fixpoint convergence.
fn build_scc_ring(n: usize) -> Result<(ZirModule, ShareRoots), ZirError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let arr_ty = ZirType::Array(Box::new(ZirType::Str));

    let mut fids = Vec::with_capacity(n);
    let mut regions = Vec::with_capacity(n);
    let mut params = Vec::with_capacity(n);
    for i in 0..n {
        let name = interner.intern(&format!("scc_{i}"));
        let (fid, rid, ps) =
            b.begin_function(name, &[ParamSpec::new(f(arr_ty.clone()))], i == 0, sp)?;
        fids.push(fid);
        regions.push(rid);
        params.push(ps);
    }
    b.set_entry(fids[0]);

    for i in 0..n {
        let rid = regions[i];
        let next_fid = fids[(i + 1) % n];
        let (_, s) = b.emit_const(rid, ConstVal::Str("v".to_owned()), f(ZirType::Str), sp)?;
        let (_, pushed) = b.emit_prim(
            rid,
            PrimOp::ArrayPush,
            &[params[i][0], s],
            f(arr_ty.clone()),
            sp,
        )?;
        let (_, outs) = b.emit_apply(
            rid,
            ApplyTarget::Direct(next_fid),
            &[pushed],
            &[f(arr_ty.clone())],
            sp,
        )?;
        b.set_region_results(rid, &[outs[0]])?;
    }

    let roots = ShareRoots::new().with_parallel_func(fids[0]);
    Ok((b.finish(), roots))
}

/// Builds a function with `n` parallel `Theta` regions capturing shared outer
/// containers while each loop also allocates a private scratch array.
fn build_wide_par_fanout(n: usize) -> Result<(ZirModule, ShareRoots), ZirError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let arr_ty = ZirType::Array(Box::new(ZirType::Str));

    let (fid, root, params) = b.begin_function(
        interner.intern("par_fanout"),
        &[ParamSpec::new(f(arr_ty.clone()))],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, i0) = b.emit_const(root, ConstVal::Int(Int::zero()), f_i64(), sp)?;

    let mut roots = ShareRoots::new();
    let mut last = i0;
    for _ in 0..n {
        let (tb, tbp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_i64())])?;
        let _ = b.emit_prim(
            tb,
            PrimOp::ArrayGet,
            &[params[0], tbp[0]],
            f(ZirType::Str),
            sp,
        )?;
        let (_, loc_s) = b.emit_const(tb, ConstVal::Str("tmp".to_owned()), f(ZirType::Str), sp)?;
        let (_, loc_arr) = b.emit_prim(tb, PrimOp::ArrayMake, &[loc_s], f(arr_ty.clone()), sp)?;
        let (_, loc_len) = b.emit_prim(tb, PrimOp::ArrayLen, &[loc_arr], f_i64(), sp)?;
        let (_, cont) = b.emit_const(tb, ConstVal::Bool(false), f(ZirType::Bool), sp)?;
        b.set_region_results(tb, &[cont, loc_len])?;
        let (_, outs) = b.emit_theta(root, tb, &[last], &[f_i64()], sp)?;
        roots = roots.with_parallel_region(tb);
        last = outs[0];
    }
    b.set_region_results(root, &[last])?;
    Ok((b.finish(), roots))
}

fn run_bench(
    name: &'static str,
    small_n: usize,
    build: fn(usize) -> Result<(ZirModule, ShareRoots), ZirError>,
) -> Result<(), BenchError> {
    let sanity = build(8);
    assert!(sanity.is_ok(), "{name}: sanity module build failed");
    if let Ok((module, roots)) = sanity {
        let plan_res = analyze_share(&module, &roots);
        assert!(plan_res.is_ok(), "{name}: analyze_share failed");
        if let Ok(plan) = plan_res {
            assert!(
                verify_share_plan(&module, &roots, &plan).is_ok(),
                "{name}: verify_share_plan failed"
            );
        }
    }

    let report = check_scaling(name, small_n, 3, build, |built| {
        if let Ok((module, roots)) = built
            && let Ok(plan) = analyze_share(module, roots)
        {
            let verified = verify_share_plan(module, roots, &plan).is_ok();
            return Some((verified, plan));
        }
        None
    })?;
    assert_scaling(&report)
}

/// Builds a depth-`n` nested lambda chain (`L_0 -> L_1 -> ... -> L_{n-1}`) where
/// `L_0` escapes and every level references both the root value (span `i + 1`) and
/// a mid-chain ancestor (span `i - i/2`), proving `O(V + E)` work and heap scaling.
fn build_deep_nested_lambdas(n: usize) -> Result<(ZirModule, ShareRoots), ZirError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let arr_ty = ZirType::Array(Box::new(ZirType::Str));
    let fn_ty = ZirType::Function {
        params: vec![],
        results: vec![ZirType::Int],
    };

    let (fid, root, params) = b.begin_function(
        interner.intern("deep_nested_lams"),
        &[ParamSpec::new(f(arr_ty.clone()))],
        true,
        sp,
    )?;
    b.set_entry(fid);

    let mut lam_regions = Vec::with_capacity(n);
    let mut level_vals = Vec::with_capacity(n);
    for _ in 0..n {
        let (r, _) = b.create_region(RegionKind::Lambda, &[])?;
        let (_, s) = b.emit_const(r, ConstVal::Str("x".to_owned()), f(ZirType::Str), sp)?;
        let (_, arr) = b.emit_prim(r, PrimOp::ArrayMake, &[s], f(arr_ty.clone()), sp)?;
        lam_regions.push(r);
        level_vals.push(arr);
    }

    let mut child_res: Option<zed_zir::ValueId> = None;
    let mut outer_lam_val = params[0];
    for i in (0..n).rev() {
        let r = lam_regions[i];
        let (_, len_root) = b.emit_prim(r, PrimOp::ArrayLen, &[params[0]], f_i64(), sp)?;
        let mid_val = if i > 0 { level_vals[i / 2] } else { params[0] };
        let (_, len_mid) = b.emit_prim(r, PrimOp::ArrayLen, &[mid_val], f_i64(), sp)?;
        let (_, sum) = b.emit_prim(r, PrimOp::Add, &[len_root, len_mid], f_i64(), sp)?;
        let res = if let Some(inner_lam) = child_res {
            let (_, call_out) =
                b.emit_apply(r, ApplyTarget::Indirect, &[inner_lam], &[f_i64()], sp)?;
            let (_, combined) = b.emit_prim(r, PrimOp::Add, &[sum, call_out[0]], f_i64(), sp)?;
            combined
        } else {
            sum
        };
        b.set_region_results(r, &[res])?;
        let parent_r = if i == 0 { root } else { lam_regions[i - 1] };
        let (_, lam_val) = b.emit_lambda(parent_r, r, 0, 1, &[], f(fn_ty.clone()), sp)?;
        if i == 0 {
            outer_lam_val = lam_val;
        }
        child_res = Some(lam_val);
    }
    b.set_region_results(root, &[outer_lam_val])?;
    let roots = ShareRoots::new().with_shared_value(outer_lam_val);
    Ok((b.finish(), roots))
}

/// Builds a deep-plus-wide lambda forest combining a depth-`n` nested lambda
/// chain with `4 * n` flat sibling lambdas (`L = 5 * n`), catching any
/// `O(L log max_depth)` table allocation (`> 10.5x`) and proving strict `O(V + E)`
/// work and heap bytes (`<= 9.0x`).
fn build_deep_plus_wide_lambda_forest(n: usize) -> Result<(ZirModule, ShareRoots), ZirError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let arr_ty = ZirType::Array(Box::new(ZirType::Str));
    let fn_ty = ZirType::Function {
        params: vec![],
        results: vec![ZirType::Int],
    };

    let (fid, root, params) = b.begin_function(
        interner.intern("deep_plus_wide_lams"),
        &[ParamSpec::new(f(arr_ty.clone()))],
        true,
        sp,
    )?;
    b.set_entry(fid);

    // 1. Deep chain of depth `n`.
    let mut lam_regions = Vec::with_capacity(n);
    for _ in 0..n {
        let (r, _) = b.create_region(RegionKind::Lambda, &[])?;
        lam_regions.push(r);
    }
    let mut child_lam: Option<zed_zir::ValueId> = None;
    let mut outer_lam_val = params[0];
    for i in (0..n).rev() {
        let r = lam_regions[i];
        let (_, len_root) = b.emit_prim(r, PrimOp::ArrayLen, &[params[0]], f_i64(), sp)?;
        let res = if let Some(inner) = child_lam {
            let (_, call_out) = b.emit_apply(r, ApplyTarget::Indirect, &[inner], &[f_i64()], sp)?;
            let (_, sum) = b.emit_prim(r, PrimOp::Add, &[len_root, call_out[0]], f_i64(), sp)?;
            sum
        } else {
            len_root
        };
        b.set_region_results(r, &[res])?;
        let parent_r = if i == 0 { root } else { lam_regions[i - 1] };
        let (_, lv) = b.emit_lambda(parent_r, r, 0, 1, &[], f(fn_ty.clone()), sp)?;
        if i == 0 {
            outer_lam_val = lv;
        }
        child_lam = Some(lv);
    }

    // 2. Wide forest of `4 * n` flat sibling depth-1 lambdas.
    let mut acc = {
        let (_, c) = b.emit_apply(
            root,
            ApplyTarget::Indirect,
            &[outer_lam_val],
            &[f_i64()],
            sp,
        )?;
        c[0]
    };
    for _ in 0..(4 * n) {
        let (rs, _) = b.create_region(RegionKind::Lambda, &[])?;
        let (_, one) = b.emit_const(rs, ConstVal::Int(Int::from(1i64)), f_i64(), sp)?;
        b.set_region_results(rs, &[one])?;
        let (_, lv) = b.emit_lambda(root, rs, 0, 1, &[], f(fn_ty.clone()), sp)?;
        let (_, call_out) = b.emit_apply(root, ApplyTarget::Indirect, &[lv], &[f_i64()], sp)?;
        let (_, next_acc) = b.emit_prim(root, PrimOp::Add, &[acc, call_out[0]], f_i64(), sp)?;
        acc = next_acc;
    }

    b.set_region_results(root, &[acc])?;
    let roots = ShareRoots::new().with_shared_value(outer_lam_val);
    Ok((b.finish(), roots))
}

#[test]
fn zed_zir_share_scaling_suite() -> Result<(), BenchError> {
    run_bench("zed_zir_share_analyze_verify_dag", 64, build_dag_chain)?;
    run_bench("zed_zir_share_analyze_verify_scc", 64, build_scc_ring)?;
    run_bench(
        "zed_zir_share_analyze_verify_wide_par_fanout",
        64,
        build_wide_par_fanout,
    )?;
    run_bench(
        "zed_zir_share_analyze_verify_deep_nested_lambdas",
        64,
        build_deep_nested_lambdas,
    )?;
    run_bench(
        "zed_zir_share_analyze_verify_deep_plus_wide_lambda_forest",
        64,
        build_deep_plus_wide_lambda_forest,
    )?;
    Ok(())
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
