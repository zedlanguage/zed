use super::*;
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
        .expect("f0");
    let (_, c0) = b
        .emit_const(
            r0,
            ConstVal::Int(Int::from(1_i64)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("c0");
    b.set_region_results(r0, &[c0]).expect("res");
    b.set_entry(f0);

    // Second function with 2 results for arity mismatch / multi-result guards.
    let (f1, r1, _p1) = b
        .begin_function(
            interner.intern("f1"),
            &[ParamSpec::new(EdgeFact::typed(ZirType::Str))],
            true,
            sp,
        )
        .expect("f1");
    let (_, c1a) = b
        .emit_const(
            r1,
            ConstVal::Int(Int::from(1_i64)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("c1a");
    let (_, c1b) = b
        .emit_const(
            r1,
            ConstVal::Int(Int::from(2_i64)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )
        .expect("c1b");
    b.set_region_results(r1, &[c1a, c1b]).expect("res1");

    let mut zir = b.finish();
    // Add a tier_variant entry to cover tier-exclusion branches in TailBorrowPlan::build.
    zir.cpu_tiers
        .push(zed_zir::CpuTierSpec::baseline(zed_zir::TargetArch::host()));
    zir.tier_variants.push(TierVariantEntry {
        base_func: f0,
        tier_idx: 0,
        variant_func: f1,
    });
    let rc = plan_module_rc(&zir).expect("rc");
    let plan = TailBorrowPlan::build(&zir, &rc);

    // 1. select_unopt_repr covers every ZirType variant + OOB ValueId.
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
    // Missing region / empty regions hits `mark_tail_callees_in_root` L119 & L122.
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

    // 2. Missing region / OOB FuncId / arity mismatch / lambda multi-result guards.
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
    // Input arity mismatch.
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
    // Lambda caller calling 2-result callee -> rejected.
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
    // Caller result len != callee result len -> rejected.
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

    // 3. can_indirect_tail_call edge guards.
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

    // 4. disable_tail_arg_lambdas early return when no frame lambdas exist.
    let opt = crate::proof_opts::analyze_module_opts(&zir, &rc, true);
    let fuel = crate::ssa_lower_fuel::FuelLimits::default();
    let scc = crate::ssa_lower_fuel::FuelSccPlan::build(&zir, &fuel);
    let mut no_frames = vec![false; zir.nodes.len()];
    disable_tail_arg_lambdas(&zir, &rc, &opt, &scc, &plan, &mut no_frames);

    // 5. Indirect tail call arity > u16::MAX guard (line 261).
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

    // Callee `sink(cb: Fn(int)->int) -> int = 1` (single BoxedWord result, single RC param).
    let (sink, r_sink, _p_sink) = b
        .begin_function(
            interner.intern("sink"),
            &[ParamSpec::new(fn_fact.clone())],
            true,
            sp,
        )
        .expect("sink");
    let (_, c_one) = b
        .emit_const(
            r_sink,
            ConstVal::Int(Int::from(1_i64)),
            int_fact.clone(),
            sp,
        )
        .expect("c_one");
    b.set_region_results(r_sink, &[c_one]).expect("r_sink res");

    // Caller `driver(x: int) -> int`: constructs a Lambda whose body direct-tail-calls `sink(self_lam2)`,
    // and `driver` direct-tail-calls `sink(lam)`.
    let (driver, r_drv, _p_drv) = b
        .begin_function(
            interner.intern("driver"),
            &[ParamSpec::new(int_fact.clone())],
            true,
            sp,
        )
        .expect("driver");
    let (lam_rid, lam_p) = b
        .create_region(RegionKind::Lambda, &[ParamSpec::new(fn_fact.clone())])
        .expect("lam_rid");
    let (_, lam_tail_outs) = b
        .emit_apply(
            lam_rid,
            ApplyTarget::Direct(sink),
            &[lam_p[0]],
            std::slice::from_ref(&int_fact),
            sp,
        )
        .expect("lam tail apply");
    b.set_region_results(lam_rid, &lam_tail_outs)
        .expect("lam res");
    let (lam_nid, lam_vid) = b
        .emit_lambda(r_drv, lam_rid, 1, 1, &[], fn_fact, sp)
        .expect("emit_lambda");
    let (drv_tail_nid, drv_tail_outs) = b
        .emit_apply(
            r_drv,
            ApplyTarget::Direct(sink),
            &[lam_vid],
            std::slice::from_ref(&int_fact),
            sp,
        )
        .expect("drv tail apply");
    b.set_region_results(r_drv, &drv_tail_outs)
        .expect("drv res");
    b.set_entry(driver);

    let zir = b.finish();
    let rc = plan_module_rc(&zir).expect("rc");
    let plan = TailBorrowPlan::build(&zir, &rc);
    let opt = crate::proof_opts::analyze_module_opts(&zir, &rc, true);

    // Fuel limit on `driver` outside SCC with `sink` -> can_direct_tail_call returns false (line 221).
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
    // Mismatched result arity for caller/callee (lines 226 & 231).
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

    // Without fuel limit, disable_tail_arg_lambdas marks `lam_nid` non-frame and scans lambda body!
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

    // Sink accepting `(f: int -> int) -> int`.
    let (sink, r_sink, _p_sink) = b
        .begin_function(
            interner.intern("sink_t"),
            &[ParamSpec::new(fn_fact.clone())],
            false,
            sp,
        )
        .expect("sink");
    let (_, c1) = b
        .emit_const(
            r_sink,
            ConstVal::Int(Int::from(1_i64)),
            int_fact.clone(),
            sp,
        )
        .expect("c1");
    b.set_region_results(r_sink, &[c1]).expect("sink res");

    // Function with a Lambda threaded through a Theta (RegionParam + LoadParam) and Gamma
    // before being passed to a direct tail call -> exercises lines 425..452 of `mark_reaching_lambdas`!
    let (driver, r_drv, p_drv) = b
        .begin_function(
            interner.intern("drv_t"),
            &[ParamSpec::new(bool_fact.clone())],
            true,
            sp,
        )
        .expect("drv");
    let (lam_rid, lam_p) = b
        .create_region(RegionKind::Lambda, &[ParamSpec::new(int_fact.clone())])
        .expect("lam");
    b.set_region_results(lam_rid, &[lam_p[0]]).expect("lam res");
    let (lam_nid, lam_vid) = b
        .emit_lambda(r_drv, lam_rid, 1, 1, &[], fn_fact.clone(), sp)
        .expect("emit_lambda");

    // Theta carrying `lam_vid` as loop-carried state and returning it via LoadParam(0).
    let (th_rid, th_p) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(fn_fact.clone())])
        .expect("th");
    let (_, lp_vid) = b
        .emit_load_param(th_rid, 0, fn_fact.clone(), sp)
        .expect("load_param");
    let (_, c_false) = b
        .emit_const(th_rid, ConstVal::Bool(false), bool_fact, sp)
        .expect("false");
    b.set_region_results(th_rid, &[c_false, lp_vid])
        .expect("th res");
    let (_, th_outs) = b
        .emit_theta(
            r_drv,
            th_rid,
            &[lam_vid],
            std::slice::from_ref(&fn_fact),
            sp,
        )
        .expect("theta");

    // Gamma wrapping the Theta output so `mark_reaching_lambdas` walks child regions too.
    let (g0, g0_p) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(fn_fact.clone())])
        .expect("g0");
    b.set_region_results(g0, &[g0_p[0]]).expect("g0 res");
    let (g1, g1_p) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(fn_fact.clone())])
        .expect("g1");
    b.set_region_results(g1, &[g1_p[0]]).expect("g1 res");
    let (_, g_outs) = b
        .emit_gamma(
            r_drv,
            p_drv[0],
            &[th_outs[0]],
            &[g0, g1],
            std::slice::from_ref(&fn_fact),
            sp,
        )
        .expect("gamma");

    // Tail call to `sink(g_outs[0])`.
    let (_, tail_outs) = b
        .emit_apply(
            r_drv,
            ApplyTarget::Direct(sink),
            &[g_outs[0]],
            std::slice::from_ref(&int_fact),
            sp,
        )
        .expect("tail");
    b.set_region_results(r_drv, &tail_outs).expect("drv res");
    let _ = th_p;
    b.set_entry(driver);

    let mut zir = b.finish();
    // Add a tier variant entry to exercise `is_tier` marking (lines 42-47).
    zir.cpu_tiers
        .push(zed_zir::CpuTierSpec::baseline(zed_zir::TargetArch::host()));
    zir.tier_variants.push(zed_zir::TierVariantEntry {
        base_func: driver,
        tier_idx: 0,
        variant_func: sink,
    });
    let rc = plan_module_rc(&zir).expect("rc");
    let plan = TailBorrowPlan::build(&zir, &rc);
    let opt = crate::proof_opts::analyze_module_opts(&zir, &rc, true);
    let scc = crate::ssa_lower_fuel::FuelSccPlan::build(
        &zir,
        &crate::ssa_lower_fuel::FuelLimits::default(),
    );

    // Non-tier copy to let `disable_tail_arg_lambdas` walk Gamma -> Theta -> LoadParam -> RegionParam -> Lambda.
    let mut zir_plain = zir.clone();
    zir_plain.tier_variants.clear();
    let plan_plain = TailBorrowPlan::build(&zir_plain, &rc);
    let mut is_frame = vec![false; zir_plain.nodes.len()];
    is_frame[lam_nid.index()] = true;
    disable_tail_arg_lambdas(&zir_plain, &rc, &opt, &scc, &plan_plain, &mut is_frame);
    assert!(!is_frame[lam_nid.index()]);
    // Also exercise `select_unopt_repr` fallback (`ZirType::Int` without domain -> BoxedWord).
    assert_eq!(select_unopt_repr(&zir, c1), ValRepr::BoxedWord);
    assert!(!plan.has_mask(sink));
}

#[test]
fn tail_borrow_and_fueled_owned_rc_stack_guard_return_call_cov() {
    use crate::AtomTable;
    use crate::jit::{JitConfig, JitModule};
    use crate::ssa_lower_fuel::FuelLimits;
    use zed_rt::{OwnedWord, RtContext};
    use zed_zir::{ApplyTarget, PrimOp};

    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // 1. Direct coverage of `can_direct_tail_call` L209 (missing callee body) and L226 (lambda -> 2-result non-RC callee).
    let mut b0 = ModuleBuilder::new();
    let (m2, r_m2, _p_m2) = b0
        .begin_function(
            interner.intern("multi2"),
            &[ParamSpec::new(int_f.clone())],
            true,
            sp,
        )
        .expect("m2");
    let (_, ma) = b0
        .emit_const(r_m2, ConstVal::Int(Int::from(1_i64)), int_f.clone(), sp)
        .expect("ma");
    let (_, mb) = b0
        .emit_const(r_m2, ConstVal::Int(Int::from(2_i64)), int_f.clone(), sp)
        .expect("mb");
    b0.set_region_results(r_m2, &[ma, mb]).expect("m2 res");
    b0.set_entry(m2);
    let mut zir0 = b0.finish();
    let rc0 = plan_module_rc(&zir0).expect("rc0");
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
    zir0.funcs.get_mut(m2).expect("m2").body = RegionId(99_999);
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

    // 2. Fueled mutual recursion (`ping` <-> `pong`) with an Owned RC `Str` param AND a non-tail call
    //    so `emit_fueled_direct_return_call` emits BOTH `stack_leave` (L433-437) and `emit_dec_ssa_val` (L460-462)!
    let mut b = ModuleBuilder::new();
    let (helper, r_h, p_h) = b
        .begin_function(
            interner.intern("bump"),
            &[ParamSpec::new(int_f.clone())],
            false,
            sp,
        )
        .expect("helper");
    let (_, h1) = b
        .emit_const(r_h, ConstVal::Int(Int::from(1_i64)), int_f.clone(), sp)
        .expect("h1");
    let (_, h_sub) = b
        .emit_prim(r_h, PrimOp::Sub, &[p_h[0], h1], int_f.clone(), sp)
        .expect("h_sub");
    b.set_region_results(r_h, &[h_sub]).expect("h res");

    let (ping, r_ping, p_ping) = b
        .begin_function(
            interner.intern("ping"),
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(str_f.clone())],
            true,
            sp,
        )
        .expect("ping");
    let (pong, r_pong, p_pong) = b
        .begin_function(
            interner.intern("pong"),
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(str_f.clone())],
            false,
            sp,
        )
        .expect("pong");

    // ping(n, s): if n <= 0 { StrLen(s) } else { pong(bump(n), StrConcat(s, "!")) }
    let (_, p_zero) = b
        .emit_const(r_ping, ConstVal::Int(Int::from(0_i64)), int_f.clone(), sp)
        .expect("p0");
    let (_, p_le) = b
        .emit_prim(r_ping, PrimOp::Le, &[p_ping[0], p_zero], bool_f.clone(), sp)
        .expect("ple");
    let (pb0, pb0_p) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(str_f.clone())],
        )
        .expect("pb0");
    let (_, pb0_n) = b
        .emit_apply(
            pb0,
            ApplyTarget::Direct(helper),
            &[pb0_p[0]],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("pb0_n");
    let (_, pb0_bang) = b
        .emit_const(pb0, ConstVal::Str("!".to_owned()), str_f.clone(), sp)
        .expect("bang");
    let (_, pb0_s) = b
        .emit_prim(
            pb0,
            PrimOp::SeqConcat,
            &[pb0_p[1], pb0_bang],
            str_f.clone(),
            sp,
        )
        .expect("cat");
    let (_, pb0_call) = b
        .emit_apply(
            pb0,
            ApplyTarget::Direct(pong),
            &[pb0_n[0], pb0_s],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("pb0_call");
    b.set_region_results(pb0, &pb0_call).expect("pb0 res");

    let (pb1, pb1_p) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(str_f.clone())],
        )
        .expect("pb1");
    let (_, pb1_len) = b
        .emit_prim(pb1, PrimOp::StrLen, &[pb1_p[1]], int_f.clone(), sp)
        .expect("pb1_len");
    b.set_region_results(pb1, &[pb1_len]).expect("pb1 res");
    let (_, pg_out) = b
        .emit_gamma(
            r_ping,
            p_le,
            &[p_ping[0], p_ping[1]],
            &[pb0, pb1],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("pg");
    b.set_region_results(r_ping, &pg_out).expect("ping res");

    // pong(n, s): if n <= 0 { StrLen(s) } else { ping(bump(n), StrConcat(s, "?")) }
    let (_, q_zero) = b
        .emit_const(r_pong, ConstVal::Int(Int::from(0_i64)), int_f.clone(), sp)
        .expect("q0");
    let (_, q_le) = b
        .emit_prim(r_pong, PrimOp::Le, &[p_pong[0], q_zero], bool_f, sp)
        .expect("qle");
    let (qb0, qb0_p) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(str_f.clone())],
        )
        .expect("qb0");
    let (_, qb0_n) = b
        .emit_apply(
            qb0,
            ApplyTarget::Direct(helper),
            &[qb0_p[0]],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("qb0_n");
    let (_, qb0_q) = b
        .emit_const(qb0, ConstVal::Str("?".to_owned()), str_f.clone(), sp)
        .expect("q");
    let (_, qb0_s) = b
        .emit_prim(
            qb0,
            PrimOp::SeqConcat,
            &[qb0_p[1], qb0_q],
            str_f.clone(),
            sp,
        )
        .expect("qcat");
    let (_, qb0_call) = b
        .emit_apply(
            qb0,
            ApplyTarget::Direct(ping),
            &[qb0_n[0], qb0_s],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("qb0_call");
    b.set_region_results(qb0, &qb0_call).expect("qb0 res");

    let (qb1, qb1_p) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(str_f.clone())],
        )
        .expect("qb1");
    let (_, qb1_len) = b
        .emit_prim(qb1, PrimOp::StrLen, &[qb1_p[1]], int_f.clone(), sp)
        .expect("qb1_len");
    b.set_region_results(qb1, &[qb1_len]).expect("qb1 res");
    let (_, qg_out) = b
        .emit_gamma(
            r_pong,
            q_le,
            &[p_pong[0], p_pong[1]],
            &[qb0, qb1],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("qg");
    b.set_region_results(r_pong, &qg_out).expect("pong res");
    b.set_entry(ping);

    let zir = b.finish();
    let rc = plan_module_rc(&zir).expect("rc");
    let atoms = AtomTable::from_interner(&mut interner);
    let fuel = FuelLimits::new().with_limit(ping, 3);
    let jit = JitModule::compile_with_fuel(
        &zir,
        &rc,
        JitConfig {
            opt_level: crate::OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
        &fuel,
    )
    .expect("compile_with_fuel");
    let mut rt = RtContext::new(64);
    let s_in = rt.heap.alloc_rope_str_owned("ab").expect("s");
    let n_hi = OwnedWord::int(20);
    let res = jit
        .call_func_owned(ping, &mut rt, &[&n_hi, &s_in])
        .expect("call");
    assert_eq!(
        res.as_ref(&rt.heap).expect("ref").as_atom(),
        Some(atoms.fuel_exhausted)
    );
    rt.heap.release(res).expect("rel res");
    rt.heap.release(s_in).expect("rel s");
    assert_eq!(rt.heap.live_objects(), 0);
}
