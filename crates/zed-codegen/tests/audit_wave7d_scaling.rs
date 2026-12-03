//! Hardware-PMU 1x-vs-8x scaling proofs (`<= 9.0x` work and heap bytes) for
//! compile-time complexity fixes in `zed-codegen`:
//! 1. `A6-28 / S6-23`: Call-free deep nested `Gamma` direct `analyze_module_opts` (`512 -> 4096`),
//! 2. `A6-15`: Exponential shared `Or`-DAG direct `match_plan` (`64 -> 512`),
//! 3. `C6-09`: Peeled `else`-chain `K`-way `Pat::Or` direct `match_plan` (`256 -> 2048`),
//! 4. `A6-03 / S6-01 / C6-03 / R2-A08`: Wide direct-call proof-taint (`512 -> 4096`),
//! 5. Many small functions compiled with reusable `FuncValMap` (`128 -> 1024`).
//!
//! Also includes a quadratic negative control proving `zed-benchkit` rejects `O(n^2)` regressions.

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_allocating,
};
use zed_codegen::{
    AtomTable, JitConfig, JitModule, ModuleOptPlan, OptLevel, SwitchPlanSummary,
    analyze_module_opts, analyze_module_switch_plans,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ModuleRcPlan,
    ParamSpec, PrimOp, RegionKind, ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn bounded_i64(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn assert_linear(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} failed Linear work expectation: {rep:?}",
        rep.name
    );
    assert!(
        rep.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} failed MustAllocate: {rep:?}",
        rep.name
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
}

/// `A6-28 / S6-23`: Completely call-free deep nested `Gamma` chain (`depth = 512 -> 4096`).
/// Reverting `compute_region_has_calls` to recursive unmemoized `region_has_calls` visits
/// every descendant region at every level without short-circuiting (`Theta(depth^2)` ~64x).
fn build_call_free_deep_nested_gamma(
    depth: usize,
) -> Result<(ZirModule, ModuleRcPlan, usize), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let (fid, root, ps) = b.begin_function(
        interner.intern("call_free_deep_gamma"),
        &[ParamSpec::new(bounded_i64(0, 10_000))],
        true,
        sp,
    )?;
    b.set_entry(fid);

    let mut cur = root;
    let mut stack = Vec::with_capacity(depth);
    for i in 0..depth as i64 {
        let (_, ci) = b.emit_const(cur, ConstVal::Int(Int::from(i)), bounded_i64(i, i), sp)?;
        let (_, cond) = b.emit_prim(cur, PrimOp::Gt, &[ps[0], ci], bool_f.clone(), sp)?;
        let (br_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(br_f, &[ci])?;
        let (br_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        stack.push((cur, cond, br_f, br_t));
        cur = br_t;
    }
    b.set_region_results(cur, &[ps[0]])?;
    let mut cur_res = ps[0];
    while let Some((owner, cond, br_f, br_t)) = stack.pop() {
        b.set_region_results(br_t, &[cur_res])?;
        cur_res = b
            .emit_gamma(
                owner,
                cond,
                &[],
                &[br_f, br_t],
                &[bounded_i64(0, 10_000)],
                sp,
            )?
            .1[0];
    }
    b.set_region_results(root, &[cur_res])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc, depth))
}

/// `A6-15`: 2-arm switch chain whose root arm has a shared exponential `Or`-DAG
/// `p_i = Or(p_{i-1}, p_{i-1})` (`depth = 64 -> 512`). Removing `visited_vals` in
/// `match_plan::analyze_switch_pred` visits `2^depth` paths instead of `O(depth)`.
fn build_shared_or_dag_switch(
    depth: usize,
) -> Result<(ZirModule, ModuleRcPlan, ModuleOptPlan), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (fid, root, ps) = b.begin_function(
        interner.intern("or_dag_sw"),
        &[ParamSpec::new(bounded_i64(0, 10_000))],
        true,
        sp,
    )?;
    b.set_entry(fid);

    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
    let (_, mut pred) = b.emit_prim(root, PrimOp::Eq, &[ps[0], c0], bool_f.clone(), sp)?;
    for _ in 0..depth {
        pred = b
            .emit_prim(root, PrimOp::Or, &[pred, pred], bool_f.clone(), sp)?
            .1;
    }
    let (then0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, r0) = b.emit_const(then0, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
    b.set_region_results(then0, &[r0])?;

    let (else0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = b.emit_const(else0, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
    let (_, p1) = b.emit_prim(else0, PrimOp::Eq, &[ps[0], c1], bool_f, sp)?;
    let (br_def, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, rd) = b.emit_const(br_def, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
    b.set_region_results(br_def, &[rd])?;
    let (br_1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, r1) = b.emit_const(br_1, ConstVal::Int(Int::from(2)), bounded_i64(2, 2), sp)?;
    b.set_region_results(br_1, &[r1])?;
    let (_, g1) = b.emit_gamma(else0, p1, &[], &[br_def, br_1], &[bounded_i64(0, 2)], sp)?;
    b.set_region_results(else0, &[g1[0]])?;

    let (_, g0) = b.emit_gamma(root, pred, &[], &[else0, then0], &[bounded_i64(0, 2)], sp)?;
    b.set_region_results(root, &[g0[0]])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let opt = analyze_module_opts(&m, &rc, true);
    Ok((m, rc, opt))
}

/// `C6-09`: 2-arm switch chain where the peeled `else0` region contains a `K`-way
/// `Pat::Or` chain (`(x == 1) || ... || (x == K)`), directly exercising
/// `try_peel_else_region`'s `pred_slice.iter().all(|n| pm.pred_nodes.contains(n))`
/// without Cranelift dilution (`K = 256 -> 2048`).
fn build_peeled_else_or_chain_switch(
    key_count: usize,
) -> Result<(ZirModule, ModuleRcPlan, ModuleOptPlan, usize), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (fid, root, ps) = b.begin_function(
        interner.intern("peeled_or_sw"),
        &[ParamSpec::new(bounded_i64(0, 10_000))],
        true,
        sp,
    )?;
    b.set_entry(fid);

    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
    let (_, p0) = b.emit_prim(root, PrimOp::Eq, &[ps[0], c0], bool_f.clone(), sp)?;
    let (then0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, r0) = b.emit_const(then0, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
    b.set_region_results(then0, &[r0])?;

    let (else0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = b.emit_const(else0, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
    let (_, mut pred) = b.emit_prim(else0, PrimOp::Eq, &[ps[0], c1], bool_f.clone(), sp)?;
    for k in 2..=(key_count as i64) {
        let (_, ck) = b.emit_const(else0, ConstVal::Int(Int::from(k)), bounded_i64(k, k), sp)?;
        let (_, eqk) = b.emit_prim(else0, PrimOp::Eq, &[ps[0], ck], bool_f.clone(), sp)?;
        pred = b
            .emit_prim(else0, PrimOp::Or, &[pred, eqk], bool_f.clone(), sp)?
            .1;
    }
    let (br_def, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, rd) = b.emit_const(br_def, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
    b.set_region_results(br_def, &[rd])?;
    let (br_or, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ror) = b.emit_const(br_or, ConstVal::Int(Int::from(2)), bounded_i64(2, 2), sp)?;
    b.set_region_results(br_or, &[ror])?;
    let (_, g1) = b.emit_gamma(else0, pred, &[], &[br_def, br_or], &[bounded_i64(0, 2)], sp)?;
    b.set_region_results(else0, &[g1[0]])?;

    let (_, g0) = b.emit_gamma(root, p0, &[], &[else0, then0], &[bounded_i64(0, 2)], sp)?;
    b.set_region_results(root, &[g0[0]])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let opt = analyze_module_opts(&m, &rc, true);
    Ok((m, rc, opt, key_count))
}

fn build_many_small_funcs(fn_count: usize) -> Result<(ZirModule, ModuleRcPlan), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let mut last_fid = None;
    for i in 0..fn_count {
        let name = interner.intern(&format!("f_{i}"));
        let (fid, rid, ps) =
            b.begin_function(name, &[ParamSpec::new(bounded_i64(0, 10_000))], true, sp)?;
        let (_, c) = b.emit_const(
            rid,
            ConstVal::Int(Int::from((i % 17) as i64)),
            bounded_i64(0, 17),
            sp,
        )?;
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[ps[0], c], bounded_i64(0, 10_020), sp)?;
        b.set_region_results(rid, &[sum])?;
        last_fid = Some(fid);
    }
    if let Some(fid) = last_fid {
        b.set_entry(fid);
    }
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc))
}

fn build_wide_direct_call_taint(
    arg_count: usize,
) -> Result<(ZirModule, ModuleRcPlan), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let unk = EdgeFact::unknown();
    let bounded = bounded_i64(0, 10_000);

    let callee_params = vec![ParamSpec::new(bounded.clone()); arg_count];
    let (callee_fid, callee_r, callee_ps) =
        b.begin_function(interner.intern("wide_callee"), &callee_params, true, sp)?;
    b.set_region_results(callee_r, &[callee_ps[0]])?;

    let caller_params = vec![ParamSpec::new(unk); arg_count];
    let (caller_fid, caller_r, caller_ps) =
        b.begin_function(interner.intern("wide_caller"), &caller_params, true, sp)?;
    b.set_entry(caller_fid);

    let (_, call_outs) = b.emit_apply(
        caller_r,
        ApplyTarget::Direct(callee_fid),
        &caller_ps,
        &[bounded],
        sp,
    )?;
    b.set_region_results(caller_r, &[call_outs[0]])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc))
}

#[test]
fn wave7d_compile_paths_scale_linearly_1x_to_8x() -> Result<(), Box<dyn Error>> {
    let cfg = JitConfig {
        opt_level: OptLevel::Fast,
        enable_proof_opts: true,
        atoms: AtomTable::default(),
    };

    // 1. A6-28 / S6-23: Call-free deep nested Gamma direct `analyze_module_opts` (512 -> 4096).
    let gamma_opts_rep = check_scaling_allocating(
        "zed_codegen_call_free_deep_gamma_opts_512_to_4096",
        512,
        5,
        |n| build_call_free_deep_nested_gamma(n).expect("build call-free deep gamma"),
        |(m, rc, depth)| {
            let plan = analyze_module_opts(m, rc, true);
            assert!(plan.val_reprs.len() >= *depth);
            black_box(plan)
        },
    )?;
    assert_linear(&gamma_opts_rep);

    // 2. A6-15: Shared exponential Or-DAG direct `match_plan` (64 -> 512).
    let or_dag_rep = check_scaling_allocating(
        "zed_codegen_shared_or_dag_match_plan_64_to_512",
        64,
        5,
        |n| build_shared_or_dag_switch(n).expect("build shared or-dag switch"),
        |(m, rc, opt)| {
            let plans = analyze_module_switch_plans(m, rc, opt);
            assert_eq!(
                plans,
                vec![SwitchPlanSummary {
                    arm_count: 2,
                    key_count: 2
                }]
            );
            black_box(plans)
        },
    )?;
    assert_linear(&or_dag_rep);

    // 3. C6-09: Peeled else-region K-way Pat::Or direct `match_plan` (256 -> 2048).
    let peeled_or_rep = check_scaling_allocating(
        "zed_codegen_peeled_else_or_chain_match_plan_256_to_2048",
        256,
        5,
        |n| build_peeled_else_or_chain_switch(n).expect("build peeled else or-chain"),
        |(m, rc, opt, k)| {
            let plans = analyze_module_switch_plans(m, rc, opt);
            assert_eq!(
                plans,
                vec![SwitchPlanSummary {
                    arm_count: 2,
                    key_count: *k + 1
                }]
            );
            black_box(plans)
        },
    )?;
    assert_linear(&peeled_or_rep);

    // 4. Many small functions compiled with reusable `FuncValMap` (128 -> 1024, drop outside PMU).
    let many_fn_rep = check_scaling_allocating(
        "zed_codegen_many_small_funcs_compile_128_to_1024",
        128,
        3,
        |n| build_many_small_funcs(n).expect("build many small funcs"),
        |(m, rc)| {
            let compiled = JitModule::compile(m, rc, cfg).expect("many funcs compile");
            black_box(compiled)
        },
    )?;
    assert_linear(&many_fn_rep);

    // 5. A6-03 / S6-01 / C6-03 / R2-A08: Wide direct-call proof-taint (returns `(plan, elided)`
    //    so `plan` drops outside PMU measurement!).
    let wide_taint_rep = check_scaling_allocating(
        "zed_codegen_wide_call_proof_taint_512_to_4096",
        512,
        5,
        |n| build_wide_direct_call_taint(n).expect("build wide direct call"),
        |(m, rc)| {
            let plan = analyze_module_opts(m, rc, true);
            let elided = plan
                .val_reprs
                .values()
                .filter(|r| matches!(r, zed_codegen::ValRepr::BoxedWord))
                .count();
            black_box((plan, elided))
        },
    )?;
    assert_linear(&wide_taint_rep);

    // 6. Quadratic negative control proving PMU check rejects `O(n^2)` regressions.
    let quad = check_scaling(
        "zed_codegen_wave7d_quadratic_negative_control",
        256,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                for &y in xs {
                    acc = acc.wrapping_add(black_box(x ^ y));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {quad:?}"
    );
    Ok(())
}
