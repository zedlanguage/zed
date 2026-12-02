//! Hardware-PMU 1x-vs-8x scaling proofs (`<= 9.0x` work and heap bytes) for the
//! three compile-time complexity fixes in `zed-codegen`:
//! 1. `K`-way `Pat::Or` switch compilation with shared predicates,
//! 2. Deeply nested `Gamma` region compilation with bottom-up call analysis,
//! 3. Many small top-level functions compiled with reusable `FuncValMap`.

use std::error::Error;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling_allocating,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, analyze_module_opts};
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

fn build_or_pattern_switch(key_count: usize) -> Result<(ZirModule, ModuleRcPlan), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let (fid, root, ps) = b.begin_function(
        interner.intern("or_sw"),
        &[ParamSpec::new(bounded_i64(0, 10_000))],
        true,
        sp,
    )?;
    b.set_entry(fid);

    // Build K-way Or chain: (((x == 0) || (x == 1)) || ... || (x == K-1))
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
    let (_, mut pred) = b.emit_prim(root, PrimOp::Eq, &[ps[0], c0], bool_f.clone(), sp)?;
    for k in 1..key_count as i64 {
        let (_, ck) = b.emit_const(root, ConstVal::Int(Int::from(k)), bounded_i64(k, k), sp)?;
        let (_, eqk) = b.emit_prim(root, PrimOp::Eq, &[ps[0], ck], bool_f.clone(), sp)?;
        pred = b
            .emit_prim(root, PrimOp::Or, &[pred, eqk], bool_f.clone(), sp)?
            .1;
    }
    let (br_else, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, r0) = b.emit_const(br_else, ConstVal::Int(Int::from(0)), bounded_i64(0, 0), sp)?;
    b.set_region_results(br_else, &[r0])?;
    let (br_then, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, r1) = b.emit_const(br_then, ConstVal::Int(Int::from(1)), bounded_i64(1, 1), sp)?;
    b.set_region_results(br_then, &[r1])?;
    let (_, g) = b.emit_gamma(
        root,
        pred,
        &[],
        &[br_else, br_then],
        &[bounded_i64(0, 1)],
        sp,
    )?;
    b.set_region_results(root, &[g[0]])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    Ok((m, rc))
}

fn build_deep_nested_gamma(depth: usize) -> Result<(ZirModule, ModuleRcPlan), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let (leaf_fid, leaf_r, leaf_p) = b.begin_function(
        interner.intern("leaf"),
        &[ParamSpec::new(bounded_i64(0, 10_000))],
        true,
        sp,
    )?;
    b.set_region_results(leaf_r, &[leaf_p[0]])?;

    let (fid, root, ps) = b.begin_function(
        interner.intern("deep_gamma"),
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
        let (_, lf) = b.emit_apply(
            br_f,
            ApplyTarget::Direct(leaf_fid),
            &[ci],
            &[bounded_i64(0, 10_000)],
            sp,
        )?;
        b.set_region_results(br_f, &[lf[0]])?;
        let (br_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        stack.push((cur, cond, br_f, br_t));
        cur = br_t;
    }
    let (_, base) = b.emit_apply(
        cur,
        ApplyTarget::Direct(leaf_fid),
        &[ps[0]],
        &[bounded_i64(0, 10_000)],
        sp,
    )?;
    b.set_region_results(cur, &[base[0]])?;
    let mut cur_res = base[0];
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
    Ok((m, rc))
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

    let or_rep = check_scaling_allocating(
        "zed_codegen_or_pattern_switch_compile",
        32,
        3,
        |n| build_or_pattern_switch(n).expect("build or switch"),
        |(m, rc)| {
            JitModule::compile(m, rc, cfg)
                .expect("or switch compile")
                .opt_stats()
                .unboxed_scalars
        },
    )?;
    assert_linear(&or_rep);

    let gamma_rep = check_scaling_allocating(
        "zed_codegen_deep_nested_gamma_compile",
        32,
        3,
        |n| build_deep_nested_gamma(n).expect("build deep gamma"),
        |(m, rc)| {
            JitModule::compile(m, rc, cfg)
                .expect("deep gamma compile")
                .opt_stats()
                .unboxed_scalars
        },
    )?;
    assert_linear(&gamma_rep);

    let many_fn_rep = check_scaling_allocating(
        "zed_codegen_many_small_funcs_compile",
        64,
        3,
        |n| build_many_small_funcs(n).expect("build many small funcs"),
        |(m, rc)| {
            JitModule::compile(m, rc, cfg)
                .expect("many funcs compile")
                .opt_stats()
                .unboxed_scalars
        },
    )?;
    assert_linear(&many_fn_rep);

    let wide_taint_rep = check_scaling_allocating(
        "zed_codegen_wide_call_proof_taint_512_to_4096",
        512,
        5,
        |n| build_wide_direct_call_taint(n).expect("build wide direct call"),
        |(m, rc)| {
            let plan = analyze_module_opts(m, rc, true);
            plan.val_reprs
                .values()
                .filter(|r| matches!(r, zed_codegen::ValRepr::BoxedWord))
                .count()
        },
    )?;
    assert_linear(&wide_taint_rep);
    Ok(())
}
