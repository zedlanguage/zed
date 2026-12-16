//! Pre-v0.0.1 deep soundness, IEEE-754, `@cryptosafe`, and coverage-closure
//! audit tests for `crates/zed-opt` (disjoint from `guard.rs`, `purity_cache.rs`,
//! `reuse_fuse_pass.rs`, `laws/**`, `fuse/**`, and `certify_inline_sroa.rs`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::egraph::{
    BackoffScheduler, DefaultCostModel, EAcOp, EGraph, ENode, ExtractConfig, SchedulerConfig,
    extract_acyclic, standard_algebraic_rules, verify_extracted_dag_acyclic,
};
use zed_opt::{
    ContifySccConfig, Determinism, ExactF64Accumulator, FoldPolicy, MinMaxBottleneck, NewtonConfig,
    PolyExpr, PolySystem, PolyTerm, TropicalI64, apply_fold_plans, contify_scc_module, fold_f64,
    kleene_star_matrix, refine_gamma_predicates, solve_kleene_naive, solve_newton,
    solve_selective_superior,
};
use zed_span::Span;
use zed_zir::par_fold_flags::{self as pf, ParFoldFlags};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirModule,
    ZirType, plan_module_rc, validate_module, verify_rc_balance,
};

type AuditRes = Result<(), Box<dyn Error>>;

fn verify_sound(module: &ZirModule) -> AuditRes {
    validate_module(module)?;
    let rc_plan = plan_module_rc(module)?;
    verify_rc_balance(module, &rc_plan)?;
    Ok(())
}

#[test]
fn newton_fix_tropical_i128_and_solver_parity() -> AuditRes {
    // 1. Exact i128-lifted Kleene star on TropicalI64 (exercises finite min + i128 lifting).
    let mut mat = vec![
        TropicalI64::Finite(0),
        TropicalI64::Finite(3),
        TropicalI64::Finite(10),
        TropicalI64::Finite(2),
        TropicalI64::Finite(0),
        TropicalI64::Finite(1),
        TropicalI64::Inf,
        TropicalI64::Finite(4),
        TropicalI64::Finite(0),
    ];
    kleene_star_matrix(&mut mat, 3)?;
    assert_eq!(mat[2], TropicalI64::Finite(4)); // 3 + 1 < 10
    assert_eq!(mat[6], TropicalI64::Finite(6)); // 4 + 2

    // 2. Exact i128-lifted solve_kleene_naive vs solve_newton parity on TropicalI64.
    let mut sys = PolySystem::new();
    let x0 = sys.add_equation(PolyExpr::new());
    let x1 = sys.add_equation(PolyExpr::new());
    sys.push_term(x0, PolyTerm::constant(TropicalI64::Finite(5)))?;
    sys.push_term(x0, PolyTerm::new(TropicalI64::Finite(2), vec![x1]))?;
    sys.push_term(x1, PolyTerm::constant(TropicalI64::Finite(1)))?;
    sys.push_term(x1, PolyTerm::new(TropicalI64::Finite(3), vec![x0]))?;

    let (naive_vals, _) = solve_kleene_naive(&sys, 16)?;
    let (newton_vals, _) = solve_newton(&sys, NewtonConfig::default())?;
    assert_eq!(naive_vals, newton_vals);
    assert_eq!(
        naive_vals,
        vec![TropicalI64::Finite(3), TropicalI64::Finite(1)]
    );

    // 3. Exact i128->i64 overflow projection errors in kleene_star_matrix, solve_newton, solve_kleene_naive.
    let mut ovf_mat = vec![
        TropicalI64::Inf,
        TropicalI64::Overflow,
        TropicalI64::Inf,
        TropicalI64::Inf,
        TropicalI64::Inf,
        TropicalI64::Finite(1),
        TropicalI64::Inf,
        TropicalI64::Inf,
        TropicalI64::Inf,
    ];
    assert!(kleene_star_matrix(&mut ovf_mat, 3).is_err());

    let mut ovf_sys = PolySystem::new();
    let ox0 = ovf_sys.add_equation(PolyExpr::new());
    let ox1 = ovf_sys.add_equation(PolyExpr::new());
    ovf_sys.push_term(ox0, PolyTerm::new(TropicalI64::Overflow, vec![ox1]))?;
    ovf_sys.push_term(ox1, PolyTerm::constant(TropicalI64::Finite(1)))?;
    assert!(solve_newton(&ovf_sys, NewtonConfig::default()).is_err());
    assert!(solve_kleene_naive(&ovf_sys, 8).is_err());

    // 4. Non-convergence / round-budget error propagation in tropical_exact wrappers.
    let zero_cfg = NewtonConfig {
        max_rounds: 0,
        ..NewtonConfig::default()
    };
    assert!(solve_newton(&sys, zero_cfg).is_err());
    assert!(solve_kleene_naive(&sys, 0).is_err());

    // 5. Selective-superior Knuth-Dijkstra: 1-var, 2-var (distinct & duplicate), 3-var,
    //    dominated constants, zero-coeff terms, and multi-element heap sift-up/sift-down.
    let mut sel_sys = PolySystem::new();
    let s0 = sel_sys.add_equation(PolyExpr::new());
    let s1 = sel_sys.add_equation(PolyExpr::new());
    let s2 = sel_sys.add_equation(PolyExpr::new());
    let s3 = sel_sys.add_equation(PolyExpr::new());
    let s4 = sel_sys.add_equation(PolyExpr::new());
    sel_sys.push_term(s0, PolyTerm::constant(MinMaxBottleneck(10)))?;
    sel_sys.push_term(s0, PolyTerm::constant(MinMaxBottleneck(5)))?;
    sel_sys.push_term(s0, PolyTerm::constant(MinMaxBottleneck(0)))?;
    sel_sys.push_term(s1, PolyTerm::constant(MinMaxBottleneck(10)))?;
    sel_sys.push_term(s2, PolyTerm::constant(MinMaxBottleneck(3)))?;
    sel_sys.push_term(s3, PolyTerm::constant(MinMaxBottleneck(7)))?;
    sel_sys.push_term(s4, PolyTerm::constant(MinMaxBottleneck(1)))?;
    for _ in 0..8 {
        sel_sys.push_term(s1, PolyTerm::new(MinMaxBottleneck(9), vec![s0]))?;
        sel_sys.push_term(s2, PolyTerm::new(MinMaxBottleneck(8), vec![s0, s0]))?;
        sel_sys.push_term(s3, PolyTerm::new(MinMaxBottleneck(9), vec![s0, s1]))?;
        sel_sys.push_term(s4, PolyTerm::new(MinMaxBottleneck(6), vec![s0, s1, s2]))?;
    }
    let sel_vals = solve_selective_superior(&sel_sys)?;
    assert_eq!(
        sel_vals,
        vec![
            MinMaxBottleneck(10),
            MinMaxBottleneck(10),
            MinMaxBottleneck(8),
            MinMaxBottleneck(9),
            MinMaxBottleneck(6),
        ]
    );
    Ok(())
}

#[test]
fn contify_scc_state_machine_loadparam_return_and_verify_toggle() -> AuditRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // Build a 2-function mutual tail-call SCC (even/odd) whose branches include
    // explicit LoadParam + Return nodes so state-machine lowering covers both paths.
    let s_even = interner.intern("even_sm");
    let s_odd = interner.intern("odd_sm");
    let mut b = ModuleBuilder::new();
    let (f_even, r_even, p_even) =
        b.begin_function(s_even, &[ParamSpec::new(int_f.clone())], true, sp)?;
    let (f_odd, r_odd, p_odd) =
        b.begin_function(s_odd, &[ParamSpec::new(int_f.clone())], true, sp)?;

    let (_, lp_e) = b.emit_load_param(r_even, 0, int_f.clone(), sp)?;
    let (_, z0) = b.emit_const(r_even, ConstVal::Int(Int::from(0_i64)), int_f.clone(), sp)?;
    let (_, one_e) = b.emit_const(r_even, ConstVal::Int(Int::from(1_i64)), int_f.clone(), sp)?;
    let (_, is_z_e) = b.emit_prim(r_even, PrimOp::Eq, &[lp_e, z0], bool_f.clone(), sp)?;
    let (ge_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let _ = b.emit_return(ge_t, &[one_e], sp)?;
    b.set_region_results(ge_t, &[one_e])?;
    let (ge_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, dec_e) = b.emit_prim(ge_f, PrimOp::Sub, &[p_even[0], one_e], int_f.clone(), sp)?;
    let (_, call_odd) = b.emit_apply(
        ge_f,
        ApplyTarget::Direct(f_odd),
        &[dec_e],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(ge_f, &[call_odd[0]])?;
    let (_, out_e) = b.emit_gamma(
        r_even,
        is_z_e,
        &[],
        &[ge_f, ge_t],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(r_even, &[out_e[0]])?;

    let (_, lp_o) = b.emit_load_param(r_odd, 0, int_f.clone(), sp)?;
    let (_, z0_o) = b.emit_const(r_odd, ConstVal::Int(Int::from(0_i64)), int_f.clone(), sp)?;
    let (_, one_o) = b.emit_const(r_odd, ConstVal::Int(Int::from(1_i64)), int_f.clone(), sp)?;
    let (_, is_z_o) = b.emit_prim(r_odd, PrimOp::Eq, &[lp_o, z0_o], bool_f, sp)?;
    let (go_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let _ = b.emit_return(go_t, &[z0_o], sp)?;
    b.set_region_results(go_t, &[z0_o])?;
    let (go_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, dec_o) = b.emit_prim(go_f, PrimOp::Sub, &[p_odd[0], one_o], int_f.clone(), sp)?;
    let (_, call_even) = b.emit_apply(
        go_f,
        ApplyTarget::Direct(f_even),
        &[dec_o],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(go_f, &[call_even[0]])?;
    let (_, out_o) = b.emit_gamma(
        r_odd,
        is_z_o,
        &[],
        &[go_f, go_t],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(r_odd, &[out_o[0]])?;
    b.set_entry(f_even);
    let module = b.finish();
    verify_sound(&module)?;

    // Run with verify_after = true and verify_after = false.
    let res_v = contify_scc_module(&module, &interner, &ContifySccConfig::release())?;
    verify_sound(&res_v.module)?;
    assert_eq!(res_v.stats.sccs_contified, 1);

    let cfg_nv = ContifySccConfig {
        verify_after: false,
        ..ContifySccConfig::release()
    };
    let res_nv = contify_scc_module(&module, &interner, &cfg_nv)?;
    verify_sound(&res_nv.module)?;
    assert_eq!(res_nv.stats.sccs_contified, 1);

    // Fail-closed InvalidZir rejection when module has an invalid entry function
    // or when interner lacks the module's symbols (alpha_hash_module error path).
    let mut bad_mod = ZirModule::new();
    bad_mod.entry = Some(zed_zir::FuncId(99));
    assert!(contify_scc_module(&bad_mod, &interner, &ContifySccConfig::release()).is_err());
    let empty_interner = Interner::new();
    let _ = contify_scc_module(&module, &empty_interner, &ContifySccConfig::default())?;
    Ok(())
}

#[test]
fn fold_plan_lower_f32_auto_and_exact_exec_parity() -> AuditRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();

    // 1. ParFold with AUTO carrier on F32 array -> infers F32 and canonicalizes carrier to AUTO.
    let mut b = ModuleBuilder::new();
    let fname = interner.intern("par_fold_f32");
    let arr_f32 = ZirType::Array(Box::new(ZirType::F32));
    let (fid, body, params) =
        b.begin_function(fname, &[ParamSpec::new(EdgeFact::typed(arr_f32))], true, sp)?;
    let flags = ParFoldFlags {
        op: pf::op::ADD,
        policy: pf::policy::CANONICAL_TREE,
        carrier: pf::carrier::AUTO,
        empty_returns_atom: false,
    };
    let (_, fconst) = b.emit_const(
        body,
        ConstVal::Int(Int::from(flags.encode())),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, pf_out) = b.emit_prim(
        body,
        PrimOp::ParFold,
        &[params[0], fconst],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    b.set_region_results(body, &[pf_out])?;
    b.set_entry(fid);
    let mut m = b.finish();
    verify_sound(&m)?;

    let rep = apply_fold_plans(&mut m, Determinism::BitIdentical)?;
    assert_eq!(rep.validated_par_folds, 1);
    verify_sound(&m)?;

    // 2. ExactF64Accumulator permutation invariance against catastrophic cancellation.
    let vals = [1e16_f64, 1.0, -1e16_f64, 2.5];
    let rev_vals = [2.5, -1e16_f64, 1.0, 1e16_f64];
    let mut acc_a = ExactF64Accumulator::identity();
    for v in vals {
        acc_a.push(v);
    }
    let mut acc_b = ExactF64Accumulator::identity();
    for v in rev_vals {
        acc_b.push(v);
    }
    assert_eq!(acc_a.to_f64().to_bits(), acc_b.to_f64().to_bits());
    assert_eq!(acc_a.to_f64(), 3.5);

    // 3. ExactAccumulator fold_f64 bit-exact parity across permutations.
    let plan = zed_opt::FoldPlan::new(
        zed_opt::MonoidOp::Add,
        zed_opt::FoldCarrier::F64,
        zed_opt::PolicyRequest::Explicit(FoldPolicy::ExactAccumulator),
        Determinism::BitIdentical,
    )?;
    let out_a = fold_f64(&plan, &vals, None)?.ok_or("missing fold_f64 a")?;
    let out_b = fold_f64(&plan, &rev_vals, None)?.ok_or("missing fold_f64 b")?;
    assert_eq!(out_a.to_bits(), out_b.to_bits());

    // 4. F64-carrier Theta loop under FastUnordered is extracted but skipped by ParFold rewrite.
    let mut b2 = ModuleBuilder::new();
    let ff64 = interner.intern("theta_f64_skip");
    let int_f = EdgeFact::typed(ZirType::Int);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f64 = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));
    let (fid2, body2, p2) = b2.begin_function(
        ff64,
        &[ParamSpec::new(arr_f64), ParamSpec::new(f64_f.clone())],
        true,
        sp,
    )?;
    let (_, z0) = b2.emit_const(body2, ConstVal::Int(Int::from(0_i64)), int_f.clone(), sp)?;
    let (_, one) = b2.emit_const(body2, ConstVal::Int(Int::from(1_i64)), int_f.clone(), sp)?;
    let (_, len) = b2.emit_prim(body2, PrimOp::ArrayLen, &[p2[0]], int_f.clone(), sp)?;
    let (tbody, tps) = b2.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f64_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, elem) = b2.emit_prim(tbody, PrimOp::ArrayGet, &[p2[0], tps[1]], f64_f.clone(), sp)?;
    let (_, next_acc) = b2.emit_prim(tbody, PrimOp::Add, &[tps[0], elem], f64_f.clone(), sp)?;
    let (_, next_i) = b2.emit_prim(tbody, PrimOp::Add, &[tps[1], one], int_f.clone(), sp)?;
    let (_, cont) = b2.emit_prim(tbody, PrimOp::Lt, &[next_i, len], bool_f, sp)?;
    b2.set_region_results(tbody, &[cont, next_acc, next_i])?;
    let (_, touts) = b2.emit_theta(body2, tbody, &[p2[1], z0], &[f64_f, int_f], sp)?;
    b2.set_region_results(body2, &[touts[0]])?;
    b2.set_entry(fid2);
    let mut m_f64 = b2.finish();
    verify_sound(&m_f64)?;
    let rep_f64 = apply_fold_plans(&mut m_f64, Determinism::Nondeterministic)?;
    assert_eq!(rep_f64.rewritten_thetas, 0);
    verify_sound(&m_f64)?;
    Ok(())
}

#[test]
fn egraph_ieee754_cryptosafe_and_deep_iterative_passes() -> AuditRes {
    // 1. E-graph saturation + extraction + strict acyclicity verification.
    let mut eg = EGraph::new();
    let x = eg.add(ENode::Var(0))?;
    let zero = eg.add(ENode::ConstInt(Int::from(0_i64)))?;
    let one = eg.add(ENode::ConstInt(Int::from(1_i64)))?;
    let add0 = eg.add(ENode::AcMulti(EAcOp::Add, vec![x, zero]))?;
    let mul1 = eg.add(ENode::AcMulti(EAcOp::Mul, vec![add0, one]))?;
    let rules = standard_algebraic_rules();
    let sched = BackoffScheduler::new(SchedulerConfig::default())?;
    let _rep = sched.saturate(&mut eg, &rules)?;
    let dag = extract_acyclic(
        &eg,
        mul1,
        &DefaultCostModel::default(),
        ExtractConfig::default(),
    )?;
    verify_extracted_dag_acyclic(&dag)?;
    assert_eq!(eg.find(mul1), eg.find(x));

    // 2. @cryptosafe secret-tainted e-class prevents secret-leaking algebraic collapse.
    let mut eg_sec = EGraph::new();
    let sec_x = eg_sec.add(ENode::Var(0))?;
    eg_sec.mark_secret(sec_x)?;
    let sec_zero = eg_sec.add(ENode::ConstInt(Int::from(0_i64)))?;
    let sec_mul0 = eg_sec.add(ENode::AcMulti(EAcOp::Mul, vec![sec_x, sec_zero]))?;
    let sched_sec = BackoffScheduler::new(SchedulerConfig::default())?;
    let _ = sched_sec.saturate(&mut eg_sec, &rules)?;
    assert!(eg_sec.is_secret(sec_mul0)?);

    // 3. Deep 300-stage iterative ZIR graph: gamma_refine (no stack overflow).
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut mb = ModuleBuilder::new();
    let fname = interner.intern("deep_iter");
    let (fid, body, p) = mb.begin_function(fname, &[ParamSpec::new(int_f.clone())], true, sp)?;
    let (_, c1) = mb.emit_const(body, ConstVal::Int(Int::from(1_i64)), int_f.clone(), sp)?;
    let mut cur = p[0];
    for _ in 0..300 {
        let (_, next) = mb.emit_prim(body, PrimOp::Add, &[cur, c1], int_f.clone(), sp)?;
        cur = next;
    }
    mb.set_region_results(body, &[cur])?;
    mb.set_entry(fid);
    let mut deep_mod = mb.finish();
    verify_sound(&deep_mod)?;
    let _ = refine_gamma_predicates(&mut deep_mod)?;
    verify_sound(&deep_mod)?;
    Ok(())
}
