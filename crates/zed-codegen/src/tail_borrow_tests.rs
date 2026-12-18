#![forbid(unsafe_code)]

use super::*;

fn ps(f: &EdgeFact) -> ParamSpec {
    ParamSpec::new(f.clone())
}
fn ic(b: &mut ModuleBuilder, r: RegionId, n: i64, f: &EdgeFact, sp: Span) -> ValueId {
    b.emit_const(r, ConstVal::Int(Int::from(n)), f.clone(), sp)
        .expect("ok")
        .1
}
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, NodeId, ParamSpec,
    RegionId, RegionKind, TierVariantEntry, ValueId, ZirType, plan_module_rc,
};

#[test]
fn tail_borrow_unopt_repr_and_direct_indirect_edge_guards() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let small_int_fact = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
        interval: Some(IntInterval::closed(Int::from(-10_i64), Int::from(10_i64))),
        ..DomainSummary::default()
    });
    let specs = [
        ParamSpec::new(EdgeFact::typed(ZirType::Unit)),
        ParamSpec::new(EdgeFact::typed(ZirType::State(interner.intern("stdout")))),
        ParamSpec::new(EdgeFact::typed(ZirType::Bool)),
        ParamSpec::new(EdgeFact::typed(ZirType::F32)),
        ParamSpec::new(EdgeFact::typed(ZirType::F64)),
        ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(interner.intern("ok"))))),
        ParamSpec::new(small_int_fact),
        ParamSpec::new(EdgeFact::typed(ZirType::Int)),
        ParamSpec::new(EdgeFact::typed(ZirType::Str)),
        ParamSpec::new(EdgeFact::typed(ZirType::Atom(None))),
        ParamSpec::new(EdgeFact::typed(ZirType::Union(vec![
            ZirType::Bool,
            ZirType::Unit,
        ]))),
    ];
    let (f0, r0, p0) = b
        .begin_function(interner.intern("f0"), &specs, true, sp)
        .expect("ok");
    let (_, c0) = b
        .emit_const(
            r0,
            ConstVal::Int(Int::from(1_i64)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("ok");
    b.set_region_results(r0, &[c0]).expect("ok");
    b.set_entry(f0);
    let (f1, r1, _p1) = b
        .begin_function(
            interner.intern("f1"),
            &[ParamSpec::new(EdgeFact::typed(ZirType::Str))],
            true,
            sp,
        )
        .expect("ok");
    let (_, c1a) = b
        .emit_const(
            r1,
            ConstVal::Int(Int::from(1_i64)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("ok");
    let (_, c1b) = b
        .emit_const(
            r1,
            ConstVal::Int(Int::from(2_i64)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("ok");
    b.set_region_results(r1, &[c1a, c1b]).expect("ok");
    let mut zir = b.finish();
    zir.cpu_tiers
        .push(zed_zir::CpuTierSpec::baseline(zed_zir::TargetArch::host()));
    zir.tier_variants.push(TierVariantEntry {
        base_func: f0,
        tier_idx: 0,
        variant_func: f1,
    });
    let rc = plan_module_rc(&zir).expect("ok");
    let plan = TailBorrowPlan::build(&zir, &rc);
    assert_eq!(select_unopt_repr(&zir, ValueId(99_999)), ValRepr::BoxedWord);
    assert_eq!(select_unopt_repr(&zir, p0[0]), ValRepr::UnboxedUnit);
    assert_eq!(select_unopt_repr(&zir, p0[1]), ValRepr::UnboxedUnit);
    assert_eq!(select_unopt_repr(&zir, p0[2]), ValRepr::UnboxedBool);
    assert_eq!(select_unopt_repr(&zir, p0[3]), ValRepr::UnboxedF32);
    assert_eq!(select_unopt_repr(&zir, p0[4]), ValRepr::UnboxedF64);
    assert_eq!(select_unopt_repr(&zir, p0[5]), ValRepr::UnboxedAtom);
    assert_eq!(select_unopt_repr(&zir, p0[6]), ValRepr::UnboxedI64);
    assert_eq!(select_unopt_repr(&zir, p0[7]), ValRepr::BoxedWord);
    assert_eq!(select_unopt_repr(&zir, p0[8]), ValRepr::BoxedWord);
    assert_eq!(select_unopt_repr(&zir, p0[9]), ValRepr::BoxedWord);
    assert_eq!(select_unopt_repr(&zir, p0[10]), ValRepr::BoxedWord);
    let mut dummy_mask = vec![false; 4];
    mark_tail_callees_in_root(
        &zir,
        &rc,
        None,
        RegionId(99_999),
        &[true; 4],
        &mut dummy_mask,
    );
    let mut empty_zir = zir.clone();
    empty_zir.regions = Default::default();
    mark_tail_callees_in_root(&empty_zir, &rc, None, r0, &[true; 4], &mut dummy_mask);
    assert!(collect_borrowed_rc_params(&zir, &rc, RegionId(99_999)).is_empty());
    let dummy_nid = NodeId(0);
    assert!(!can_direct_tail_call(
        &zir,
        &rc,
        None,
        &plan,
        None,
        Some(f0),
        &[c0],
        dummy_nid,
        FuncId(99_999),
        &[],
        &[c0],
    ));
    assert!(!can_direct_tail_call(
        &zir,
        &rc,
        None,
        &plan,
        None,
        Some(f0),
        &[c0],
        dummy_nid,
        f1,
        &[],
        &[c1a, c1b],
    ));
    assert!(!can_direct_tail_call(
        &zir,
        &rc,
        None,
        &plan,
        None,
        None,
        &[c0],
        dummy_nid,
        f1,
        &[p0[8]],
        &[c1a, c1b],
    ));
    assert!(!can_direct_tail_call(
        &zir,
        &rc,
        None,
        &plan,
        None,
        Some(f0),
        &[c0],
        dummy_nid,
        f1,
        &[p0[8]],
        &[c1a, c1b],
    ));
    assert!(!can_indirect_tail_call(
        None,
        None,
        Some(f0),
        &[c0],
        &[],
        &[c0]
    ));
    assert!(!can_indirect_tail_call(
        None,
        None,
        Some(f0),
        &[c0],
        &[c0],
        &[c0, c1a]
    ));
    assert!(can_indirect_tail_call(None, None, None, &[], &[c0], &[c0]));
    assert!(!can_indirect_tail_call(
        None,
        None,
        Some(f0),
        &[c0, c1a],
        &[c0],
        &[c0]
    ));
    assert!(can_indirect_tail_call(
        None,
        None,
        Some(f0),
        &[c0],
        &[c0],
        &[c0]
    ));
    let opt = crate::proof_opts::analyze_module_opts(&zir, &rc, true);
    let fuel = crate::ssa_lower_fuel::FuelLimits::default();
    let scc = crate::ssa_lower_fuel::FuelSccPlan::build(&zir, &fuel);
    let mut no_frames = vec![false; zir.nodes.len()];
    disable_tail_arg_lambdas(&zir, &rc, &opt, &scc, &plan, &mut no_frames);
    let huge_inputs = vec![c0; usize::from(u16::MAX) + 2];
    assert!(!can_indirect_tail_call(
        None,
        None,
        Some(f0),
        &[c0],
        &huge_inputs,
        &[c0]
    ));
}

#[test]
fn tail_borrow_lambda_and_direct_tail_arg_closure_coverage() {
    use zed_zir::{ApplyTarget, RegionKind};
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let fn_fact = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let int_fact = EdgeFact::typed(ZirType::Int);
    let (sink, r_sink, _p_sink) = b
        .begin_function(
            interner.intern("sink"),
            &[ParamSpec::new(fn_fact.clone())],
            true,
            sp,
        )
        .expect("ok");
    let c_one = ic(&mut b, r_sink, 1_i64, &int_fact, sp);
    b.set_region_results(r_sink, &[c_one]).expect("ok");
    let (driver, r_drv, _p_drv) = b
        .begin_function(
            interner.intern("driver"),
            &[ParamSpec::new(int_fact.clone())],
            true,
            sp,
        )
        .expect("ok");
    let (lam_rid, lam_p) = b
        .create_region(RegionKind::Lambda, &[ParamSpec::new(fn_fact.clone())])
        .expect("ok");
    let (_, lam_tail_outs) = b
        .emit_apply(
            lam_rid,
            ApplyTarget::Direct(sink),
            &[lam_p[0]],
            std::slice::from_ref(&int_fact),
            sp,
        )
        .expect("ok");
    b.set_region_results(lam_rid, &lam_tail_outs).expect("ok");
    let (lam_nid, lam_vid) = b
        .emit_lambda(r_drv, lam_rid, 1, 1, &[], fn_fact, sp)
        .expect("ok");
    let (drv_tail_nid, drv_tail_outs) = b
        .emit_apply(
            r_drv,
            ApplyTarget::Direct(sink),
            &[lam_vid],
            std::slice::from_ref(&int_fact),
            sp,
        )
        .expect("ok");
    b.set_region_results(r_drv, &drv_tail_outs).expect("ok");
    b.set_entry(driver);
    let zir = b.finish();
    let rc = plan_module_rc(&zir).expect("ok");
    let plan = TailBorrowPlan::build(&zir, &rc);
    let opt = crate::proof_opts::analyze_module_opts(&zir, &rc, true);
    let mut fuel_lim = crate::ssa_lower_fuel::FuelLimits::default();
    fuel_lim.insert(driver, 10);
    let scc_fuel = crate::ssa_lower_fuel::FuelSccPlan::build(&zir, &fuel_lim);
    assert!(!can_direct_tail_call(
        &zir,
        &rc,
        Some(&opt),
        &plan,
        Some(&scc_fuel),
        Some(driver),
        &drv_tail_outs,
        drv_tail_nid,
        sink,
        &[lam_vid],
        &drv_tail_outs,
    ));
    assert!(!can_direct_tail_call(
        &zir,
        &rc,
        Some(&opt),
        &plan,
        None,
        Some(driver),
        &[],
        drv_tail_nid,
        sink,
        &[lam_vid],
        &drv_tail_outs,
    ));
    let scc_plain = crate::ssa_lower_fuel::FuelSccPlan::build(
        &zir,
        &crate::ssa_lower_fuel::FuelLimits::default(),
    );
    let mut is_frame = vec![false; zir.nodes.len()];
    is_frame[lam_nid.index()] = true;
    disable_tail_arg_lambdas(&zir, &rc, &opt, &scc_plain, &plan, &mut is_frame);
    assert!(!is_frame[lam_nid.index()]);
}

#[test]
fn tail_borrow_theta_gamma_load_param_reaching_lambda_and_tier_variants() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let fn_fact = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let int_fact = EdgeFact::typed(ZirType::Int);
    let bool_fact = EdgeFact::typed(ZirType::Bool);
    let (sink, r_sink, _p_sink) = b
        .begin_function(
            interner.intern("sink_t"),
            &[ParamSpec::new(fn_fact.clone())],
            false,
            sp,
        )
        .expect("ok");
    let c1 = ic(&mut b, r_sink, 1_i64, &int_fact, sp);
    b.set_region_results(r_sink, &[c1]).expect("ok");
    let (driver, r_drv, p_drv) = b
        .begin_function(
            interner.intern("drv_t"),
            &[ParamSpec::new(bool_fact.clone())],
            true,
            sp,
        )
        .expect("ok");
    let (lam_rid, lam_p) = b
        .create_region(RegionKind::Lambda, &[ParamSpec::new(int_fact.clone())])
        .expect("ok");
    b.set_region_results(lam_rid, &[lam_p[0]]).expect("ok");
    let (lam_nid, lam_vid) = b
        .emit_lambda(r_drv, lam_rid, 1, 1, &[], fn_fact.clone(), sp)
        .expect("ok");
    let (th_rid, th_p) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(fn_fact.clone())])
        .expect("ok");
    let (_, lp_vid) = b
        .emit_load_param(th_rid, 0, fn_fact.clone(), sp)
        .expect("ok");
    let (_, c_false) = b
        .emit_const(th_rid, ConstVal::Bool(false), bool_fact, sp)
        .expect("ok");
    b.set_region_results(th_rid, &[c_false, lp_vid])
        .expect("ok");
    let (_, th_outs) = b
        .emit_theta(
            r_drv,
            th_rid,
            &[lam_vid],
            std::slice::from_ref(&fn_fact),
            sp,
        )
        .expect("ok");
    let (g0, g0_p) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(fn_fact.clone())])
        .expect("ok");
    b.set_region_results(g0, &[g0_p[0]]).expect("ok");
    let (g1, g1_p) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(fn_fact.clone())])
        .expect("ok");
    b.set_region_results(g1, &[g1_p[0]]).expect("ok");
    let (_, g_outs) = b
        .emit_gamma(
            r_drv,
            p_drv[0],
            &[th_outs[0]],
            &[g0, g1],
            std::slice::from_ref(&fn_fact),
            sp,
        )
        .expect("ok");
    let (_, tail_outs) = b
        .emit_apply(
            r_drv,
            ApplyTarget::Direct(sink),
            &[g_outs[0]],
            std::slice::from_ref(&int_fact),
            sp,
        )
        .expect("ok");
    b.set_region_results(r_drv, &tail_outs).expect("ok");
    let _ = th_p;
    b.set_entry(driver);
    let mut zir = b.finish();
    zir.cpu_tiers
        .push(zed_zir::CpuTierSpec::baseline(zed_zir::TargetArch::host()));
    zir.tier_variants.push(zed_zir::TierVariantEntry {
        base_func: driver,
        tier_idx: 0,
        variant_func: sink,
    });
    let rc = plan_module_rc(&zir).expect("ok");
    let plan = TailBorrowPlan::build(&zir, &rc);
    let opt = crate::proof_opts::analyze_module_opts(&zir, &rc, true);
    let scc = crate::ssa_lower_fuel::FuelSccPlan::build(
        &zir,
        &crate::ssa_lower_fuel::FuelLimits::default(),
    );
    let mut zir_plain = zir.clone();
    zir_plain.tier_variants.clear();
    let plan_plain = TailBorrowPlan::build(&zir_plain, &rc);
    let mut is_frame = vec![false; zir_plain.nodes.len()];
    is_frame[lam_nid.index()] = true;
    disable_tail_arg_lambdas(&zir_plain, &rc, &opt, &scc, &plan_plain, &mut is_frame);
    assert!(!is_frame[lam_nid.index()]);
    assert_eq!(select_unopt_repr(&zir, c1), ValRepr::BoxedWord);
    assert!(!plan.has_mask(sink));
}

#[test]
fn tail_borrow_and_fueled_owned_rc_stack_guard_return_call_cov() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b0 = ModuleBuilder::new();
    let (m2, r_m2, _p_m2) = b0
        .begin_function(interner.intern("multi2"), &[ps(&int_f)], true, sp)
        .expect("ok");
    let ma = ic(&mut b0, r_m2, 1_i64, &int_f, sp);
    let mb = ic(&mut b0, r_m2, 2_i64, &int_f, sp);
    b0.set_region_results(r_m2, &[ma, mb]).expect("ok");
    b0.set_entry(m2);
    let mut zir0 = b0.finish();
    let rc0 = plan_module_rc(&zir0).expect("ok");
    let plan0 = TailBorrowPlan::build(&zir0, &rc0);
    assert!(!can_direct_tail_call(
        &zir0,
        &rc0,
        None,
        &plan0,
        None,
        None,
        &[ma],
        NodeId(0),
        m2,
        &[ma],
        &[ma, mb],
    ));
    zir0.funcs.get_mut(m2).expect("ok").body = RegionId(99_999);
    assert!(!can_direct_tail_call(
        &zir0,
        &rc0,
        None,
        &plan0,
        None,
        Some(m2),
        &[ma, mb],
        NodeId(0),
        m2,
        &[ma],
        &[ma, mb],
    ));
}
