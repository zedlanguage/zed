//! Audit-18 remediation regression suite for `zed_stage::reactive`:
//! - `P0-3`: transitive `Apply::Direct` to impure callee, `Apply::Indirect`, and `ZirType::State` -> `HotTransient`
//! - `P0-4`: called function params & `Lambda` params default to `WaveReactive`, never `InitOnce` (unless explicitly overridden)
//! - `P1-4`: `Theta` inside `GammaBranch` hoists loop-invariant nodes to `GammaBranch`; `GammaBranch` inside `ThetaBody` refused
//! - `P1-5`: 64-layer diamond chain downstream cost stays linear (`< 1_000_000`, never `2^64`)
//! - `NEW-P1-1`: memo knapsack honors `sum(max_entries * entry_bytes) == memo_bytes_used <= budget`

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_stage::reactive::{
    ChangeStratum, ReactiveAction, ReactiveReason, ReactivityProfile, WaveRootSpec, plan_reactivity,
};
use zed_zir::{
    ApplyTarget, ConstVal, CostHint, EdgeFact, FuncId, ModuleBuilder, NodeId, ParamSpec, PortOp,
    PrimOp, RegionKind, ValueId, ZirModule, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

fn fact_cost(cost: u64) -> EdgeFact {
    let mut f = EdgeFact::typed(ZirType::Int);
    f.cost = CostHint::Constant(cost);
    f
}

struct ImpurityFixture {
    module: ZirModule,
    wave_val: ValueId,
    impure_nodes: [NodeId; 3],
    pure_call: NodeId,
}

fn build_impurity_helpers(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    p_out: zed_intern::SymId,
    st_out: &EdgeFact,
    st_in: &EdgeFact,
    sp: Span,
) -> Result<(FuncId, FuncId, FuncId), Box<dyn Error>> {
    let (f_h, r_h, p_h) = b.begin_function(
        interner.intern("leaf_io"),
        &[ParamSpec::new(st_out.clone())],
        false,
        sp,
    )?;
    let (_, h_outs) = b.emit_port_call(
        r_h,
        p_out,
        PortOp::Read,
        &[p_h[0]],
        &[EdgeFact::typed(ZirType::Int), st_out.clone()],
        sp,
    )?;
    b.set_region_results(r_h, &[h_outs[0], h_outs[1]])?;

    let (f_g, r_g, p_g) = b.begin_function(
        interner.intern("mid_io"),
        &[ParamSpec::new(st_out.clone())],
        false,
        sp,
    )?;
    let (_, g_outs) = b.emit_apply(
        r_g,
        ApplyTarget::Direct(f_h),
        &[p_g[0]],
        &[fact_cost(500), st_out.clone()],
        sp,
    )?;
    b.set_region_results(r_g, &[g_outs[0], g_outs[1]])?;

    let (f_sp, r_sp, p_sp) = b.begin_function(
        interner.intern("state_pass"),
        &[ParamSpec::new(st_in.clone())],
        false,
        sp,
    )?;
    b.set_region_results(r_sp, &[p_sp[0]])?;

    let (f_pure, r_p, p_p) = b.begin_function(
        interner.intern("pure_h"),
        &[ParamSpec::typed(None, ZirType::Int)],
        false,
        sp,
    )?;
    let (_, c1) = b.emit_const(
        r_p,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, pv) = b.emit_prim(r_p, PrimOp::Add, &[p_p[0], c1], fact_cost(500), sp)?;
    b.set_region_results(r_p, &[pv])?;
    Ok((f_g, f_sp, f_pure))
}

fn build_impurity_fixture() -> Result<ImpurityFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let p_out = interner.intern("stdout");
    let p_in = interner.intern("stdin");
    let st_out = EdgeFact::typed(ZirType::State(p_out));
    let st_in = EdgeFact::typed(ZirType::State(p_in));
    let mut b = ModuleBuilder::new();
    let (f_g, f_sp, f_pure) =
        build_impurity_helpers(&mut b, &mut interner, p_out, &st_out, &st_in, sp)?;

    let fn_ty = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (f_main, r_m, p_m) = b.begin_function(
        interner.intern("main"),
        &[
            ParamSpec::new(st_out.clone()),
            ParamSpec::new(st_in.clone()),
            ParamSpec::typed(None, ZirType::Int),
            ParamSpec::new(fn_ty),
        ],
        true,
        sp,
    )?;
    b.set_entry(f_main);
    let (n_dir_imp, v_di) = b.emit_apply(
        r_m,
        ApplyTarget::Direct(f_g),
        &[p_m[0]],
        &[fact_cost(2_000), st_out],
        sp,
    )?;
    let (n_state, v_st) = b.emit_apply(r_m, ApplyTarget::Direct(f_sp), &[p_m[1]], &[st_in], sp)?;
    let (n_ind, v_in) = b.emit_apply(
        r_m,
        ApplyTarget::Indirect,
        &[p_m[3], p_m[2]],
        &[fact_cost(2_000)],
        sp,
    )?;
    let (n_pure, v_dp) = b.emit_apply(
        r_m,
        ApplyTarget::Direct(f_pure),
        &[p_m[2]],
        &[fact_cost(2_000)],
        sp,
    )?;
    let (_, sum1) = b.emit_prim(
        r_m,
        PrimOp::Add,
        &[v_di[0], v_in[0]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, sum2) = b.emit_prim(
        r_m,
        PrimOp::Add,
        &[sum1, v_dp[0]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(r_m, &[sum2, v_di[1], v_st[0]])?;
    Ok(ImpurityFixture {
        module: b.finish(),
        wave_val: p_m[2],
        impure_nodes: [n_dir_imp, n_ind, n_state],
        pure_call: n_pure,
    })
}

#[test]
fn p0_3_impure_direct_transitive_indirect_and_state_never_memoized() -> TestRes {
    let fx = build_impurity_fixture()?;
    let mut spec = WaveRootSpec::default();
    spec.wave_values.insert(fx.wave_val);
    let plan = plan_reactivity(&fx.module, &spec, &ReactivityProfile::balanced())?;

    for imp_n in fx.impure_nodes {
        assert_eq!(plan.stratum_of(imp_n), Some(ChangeStratum::HotTransient));
        assert_eq!(plan.action_of(imp_n), Some(ReactiveAction::InlineRecompute));
        assert_eq!(
            plan.remark_of(imp_n).map(|r| r.reason),
            Some(ReactiveReason::ImpureEffectCeiling)
        );
    }
    assert_ne!(
        plan.stratum_of(fx.pure_call),
        Some(ChangeStratum::HotTransient)
    );
    Ok(())
}

#[test]
fn p0_3_nested_gamma_port_and_orphan_region_impurity() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let p_out = interner.intern("stdout");
    let fi = EdgeFact::typed(ZirType::Int);
    let st_out = EdgeFact::typed(ZirType::State(p_out));
    let mut b = ModuleBuilder::new();

    // Helper containing a PortCall inside a nested GammaBranch (exercises map_regions_to_funcs DFS).
    let (f_io, r_io, p_io) = b.begin_function(
        interner.intern("branch_io"),
        &[
            ParamSpec::typed(None, ZirType::Bool),
            ParamSpec::new(st_out.clone()),
        ],
        false,
        sp,
    )?;
    let (rg0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, o0) = b.emit_port_call(
        rg0,
        p_out,
        PortOp::Read,
        &[p_io[1]],
        &[fi.clone(), st_out.clone()],
        sp,
    )?;
    b.set_region_results(rg0, &[o0[0], o0[1]])?;
    let (rg1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c0) = b.emit_const(rg1, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
    b.set_region_results(rg1, &[c0, p_io[1]])?;
    let (_, g_outs) = b.emit_gamma(
        r_io,
        p_io[0],
        &[],
        &[rg0, rg1],
        &[fi.clone(), st_out.clone()],
        sp,
    )?;
    b.set_region_results(r_io, &[g_outs[0], g_outs[1]])?;

    let (f_main, r_m, p_m) = b.begin_function(
        interner.intern("main"),
        &[
            ParamSpec::typed(None, ZirType::Bool),
            ParamSpec::new(st_out.clone()),
        ],
        true,
        sp,
    )?;
    b.set_entry(f_main);
    let (n_call, outs) = b.emit_apply(
        r_m,
        ApplyTarget::Direct(f_io),
        &[p_m[0], p_m[1]],
        &[fact_cost(1_000), st_out],
        sp,
    )?;
    b.set_region_results(r_m, &[outs[0], outs[1]])?;
    let plan = plan_reactivity(
        &b.finish(),
        &WaveRootSpec::default(),
        &ReactivityProfile::balanced(),
    )?;
    assert_eq!(plan.stratum_of(n_call), Some(ChangeStratum::HotTransient));
    Ok(())
}

#[test]
fn p0_3_transitive_indirect_bfs_without_state_tokens() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let fn_ty = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let mut b = ModuleBuilder::new();
    let ps = [ParamSpec::new(fn_ty), ParamSpec::typed(None, ZirType::Int)];
    let (f_leaf, r_l, p_l) = b.begin_function(interner.intern("ind_leaf"), &ps, false, sp)?;
    let (_, ol) = b.emit_apply(
        r_l,
        ApplyTarget::Indirect,
        &[p_l[0], p_l[1]],
        std::slice::from_ref(&fi),
        sp,
    )?;
    b.set_region_results(r_l, &[ol[0]])?;
    let (f_mid, r_mid, p_mid) = b.begin_function(interner.intern("ind_mid"), &ps, false, sp)?;
    let (_, om) = b.emit_apply(
        r_mid,
        ApplyTarget::Direct(f_leaf),
        &[p_mid[0], p_mid[1]],
        std::slice::from_ref(&fi),
        sp,
    )?;
    b.set_region_results(r_mid, &[om[0]])?;
    let (f_main, r_m, p_m) = b.begin_function(interner.intern("main"), &ps, true, sp)?;
    b.set_entry(f_main);
    let (n_call, omain) = b.emit_apply(
        r_m,
        ApplyTarget::Direct(f_mid),
        &[p_m[0], p_m[1]],
        &[fact_cost(2_000)],
        sp,
    )?;
    b.set_region_results(r_m, &[omain[0]])?;
    let plan = plan_reactivity(
        &b.finish(),
        &WaveRootSpec::default(),
        &ReactivityProfile::balanced(),
    )?;
    assert_eq!(plan.stratum_of(n_call), Some(ChangeStratum::HotTransient));
    Ok(())
}

struct CalleeLambdaFixture {
    module: ZirModule,
    callee_param: ValueId,
    n_entry_add: NodeId,
    n_callee_add: NodeId,
    n_lam_add: NodeId,
}

fn build_callee_lambda_fixture() -> Result<CalleeLambdaFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let pi = ParamSpec::typed(None, ZirType::Int);
    let mut b = ModuleBuilder::new();

    let (f_callee, r_c, p_c) = b.begin_function(
        interner.intern("callee"),
        std::slice::from_ref(&pi),
        false,
        sp,
    )?;
    let (_, c1) = b.emit_const(r_c, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    let (n_callee_add, v_ca) = b.emit_prim(r_c, PrimOp::Add, &[p_c[0], c1], fi.clone(), sp)?;
    b.set_region_results(r_c, &[v_ca])?;

    let (f_main, r_m, p_m) =
        b.begin_function(interner.intern("main"), std::slice::from_ref(&pi), true, sp)?;
    b.set_entry(f_main);
    let (_, m1) = b.emit_const(r_m, ConstVal::Int(Int::from(5)), fi.clone(), sp)?;
    let (n_entry_add, v_ea) = b.emit_prim(r_m, PrimOp::Add, &[p_m[0], m1], fi.clone(), sp)?;
    let (r_lam, p_lam) = b.create_region(RegionKind::Lambda, std::slice::from_ref(&pi))?;
    let (n_lam_add, v_la) = b.emit_prim(r_lam, PrimOp::Add, &[p_lam[0], m1], fi.clone(), sp)?;
    b.set_region_results(r_lam, &[v_la])?;
    let _ = b.emit_lambda(r_m, r_lam, 1, 1, &[], EdgeFact::typed(ZirType::Unknown), sp)?;
    let (_, call_outs) = b.emit_apply(r_m, ApplyTarget::Direct(f_callee), &[v_ea], &[fi], sp)?;
    b.set_region_results(r_m, &[call_outs[0]])?;
    Ok(CalleeLambdaFixture {
        module: b.finish(),
        callee_param: p_c[0],
        n_entry_add,
        n_callee_add,
        n_lam_add,
    })
}

#[test]
fn p0_4_callee_and_lambda_params_default_to_wave_reactive() -> TestRes {
    let fx = build_callee_lambda_fixture()?;
    let plan = plan_reactivity(
        &fx.module,
        &WaveRootSpec::default(),
        &ReactivityProfile::balanced(),
    )?;
    assert_eq!(
        plan.stratum_of(fx.n_entry_add),
        Some(ChangeStratum::InitOnce)
    );
    assert_eq!(
        plan.stratum_of(fx.n_callee_add),
        Some(ChangeStratum::LoopInvariant(0))
    );
    assert_ne!(
        plan.action_of(fx.n_callee_add),
        Some(ReactiveAction::HoistInitOnce)
    );
    let mut spec_wave = WaveRootSpec::default();
    spec_wave.wave_values.insert(fx.callee_param);
    let plan_wave = plan_reactivity(&fx.module, &spec_wave, &ReactivityProfile::balanced())?;
    assert_eq!(
        plan_wave.stratum_of(fx.n_callee_add),
        Some(ChangeStratum::WaveReactive(0))
    );
    assert_eq!(
        plan.stratum_of(fx.n_lam_add),
        Some(ChangeStratum::WaveReactive(0))
    );

    let mut spec_ov = WaveRootSpec::default();
    spec_ov.init_once_values.insert(fx.callee_param);
    let plan_ov = plan_reactivity(&fx.module, &spec_ov, &ReactivityProfile::balanced())?;
    assert_eq!(
        plan_ov.stratum_of(fx.n_callee_add),
        Some(ChangeStratum::InitOnce)
    );
    Ok(())
}

struct ThetaInGammaFixture {
    module: ZirModule,
    spec: WaveRootSpec,
    n_inv: NodeId,
    n_in_cond: NodeId,
    n_init_in_gamma: NodeId,
}

fn build_theta_in_gamma_fixture() -> Result<ThetaInGammaFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let pi = ParamSpec::typed(None, ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (fid, r_fn, fp) = b.begin_function(
        interner.intern("g_theta"),
        &[
            ParamSpec::typed(None, ZirType::Bool),
            pi.clone(),
            pi.clone(),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(r_fn, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
    let (_, c1) = b.emit_const(r_fn, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;

    let (rg0, gp0) = b.create_region(RegionKind::GammaBranch, &[pi.clone(), pi.clone()])?;
    let (n_init_in_gamma, v_ig) =
        b.emit_prim(rg0, PrimOp::Add, &[gp0[0], c1], fact_cost(100), sp)?;
    b.set_region_results(rg0, &[v_ig])?;

    let (rg1, gp1) = b.create_region(RegionKind::GammaBranch, &[pi.clone(), pi.clone()])?;
    let (r_th, tp) = b.create_region(RegionKind::ThetaBody, &[pi.clone(), pi])?;
    let (n_inv, v_inv) = b.emit_prim(r_th, PrimOp::Mul, &[tp[1], tp[1]], fact_cost(100), sp)?;
    let (ri0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (n_in_cond, v_ic) = b.emit_prim(ri0, PrimOp::Add, &[tp[1], c1], fact_cost(100), sp)?;
    b.set_region_results(ri0, &[v_ic])?;
    let (ri1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(ri1, &[c0])?;
    let (_, ig_out) = b.emit_gamma(r_th, fp[0], &[], &[ri0, ri1], std::slice::from_ref(&fi), sp)?;
    let (_, _) = b.emit_prim(r_th, PrimOp::Add, &[v_inv, ig_out[0]], fi.clone(), sp)?;
    let (_, v_next) = b.emit_prim(r_th, PrimOp::Sub, &[tp[0], c1], fi.clone(), sp)?;
    let (_, v_cont) = b.emit_prim(r_th, PrimOp::Gt, &[v_next, c0], fb, sp)?;
    b.set_region_results(r_th, &[v_cont, v_next, tp[1]])?;
    let (n_th, th_outs) =
        b.emit_theta(rg1, r_th, &[gp1[1], gp1[0]], &[fi.clone(), fi.clone()], sp)?;
    b.set_region_results(rg1, &[th_outs[0]])?;

    let (_, g_outs) = b.emit_gamma(r_fn, fp[0], &[fp[1], fp[2]], &[rg0, rg1], &[fi], sp)?;
    b.set_region_results(r_fn, &[g_outs[0]])?;

    let mut spec = WaveRootSpec::default();
    spec.init_once_values.insert(fp[0]);
    spec.init_once_values.insert(fp[1]);
    spec.wave_values.insert(fp[2]);
    spec.loop_min_trips.insert(n_th, 16);
    Ok(ThetaInGammaFixture {
        module: b.finish(),
        spec,
        n_inv,
        n_in_cond,
        n_init_in_gamma,
    })
}

#[test]
fn p1_4_theta_in_gamma_hoisted_and_gamma_in_theta_refused() -> TestRes {
    let fx = build_theta_in_gamma_fixture()?;
    let plan = plan_reactivity(&fx.module, &fx.spec, &ReactivityProfile::balanced())?;
    assert!(matches!(
        plan.action_of(fx.n_inv),
        Some(ReactiveAction::HoistLoopInvariant {
            target_depth: 0,
            ..
        })
    ));
    assert_ne!(
        plan.action_of(fx.n_in_cond),
        Some(ReactiveAction::HoistLoopInvariant {
            target_depth: 0,
            lazy_guarded: false
        })
    );
    assert_ne!(
        plan.action_of(fx.n_init_in_gamma),
        Some(ReactiveAction::HoistInitOnce)
    );
    Ok(())
}

#[test]
fn p1_5_diamond_chain_downstream_cost_bounded() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (fid, r_fn, fp) = b.begin_function(
        interner.intern("diamond64"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (mut va, mut vb) = (fp[0], fp[0]);
    let mut first_n = None;
    for _ in 0..64 {
        let (na, a_next) = b.emit_prim(r_fn, PrimOp::Add, &[va, vb], fact_cost(10), sp)?;
        let (_, b_next) = b.emit_prim(r_fn, PrimOp::Sub, &[va, vb], fact_cost(10), sp)?;
        first_n.get_or_insert(na);
        va = a_next;
        vb = b_next;
    }
    b.set_region_results(r_fn, &[va])?;
    let mut spec = WaveRootSpec::default();
    spec.wave_values.insert(fp[0]);
    let plan = plan_reactivity(&b.finish(), &spec, &ReactivityProfile::balanced())?;
    let first_r = plan.remark_of(first_n.ok_or("first_n")?).ok_or("remark")?;
    assert!(first_r.est_cycles_saved < 1_000_000);
    Ok(())
}

#[test]
fn new_p1_1_memo_budget_sum_exact_and_bounded() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (f2, r2, p2) = b.begin_function(
        interner.intern("two_memos"),
        &[ParamSpec::typed(None, ZirType::Int)],
        true,
        sp,
    )?;
    b.set_entry(f2);
    let (nm1, vm1) = b.emit_prim(r2, PrimOp::Mul, &[p2[0], p2[0]], fact_cost(2_000), sp)?;
    let (nm2, vm2) = b.emit_prim(r2, PrimOp::Add, &[p2[0], p2[0]], fact_cost(2_000), sp)?;
    let (_, vsum) = b.emit_prim(
        r2,
        PrimOp::Add,
        &[vm1, vm2],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(r2, &[vsum])?;
    let m2 = b.finish();
    let mut sp2 = WaveRootSpec::default();
    sp2.wave_values.insert(p2[0]);

    let prof_bal = ReactivityProfile::balanced();
    let pl_bal = plan_reactivity(&m2, &sp2, &prof_bal)?;
    let mut sum_bytes = 0u64;
    for nid in [nm1, nm2] {
        match pl_bal.action_of(nid) {
            Some(ReactiveAction::MemoCheckpoint {
                entry_bytes,
                max_entries,
                ..
            }) => {
                assert_eq!((entry_bytes, max_entries), (80, 26_214));
                sum_bytes += (max_entries as u64) * entry_bytes;
            }
            other => return Err(format!("expected MemoCheckpoint, got {other:?}").into()),
        }
    }
    assert_eq!(sum_bytes, pl_bal.memo_bytes_used);
    assert_eq!(sum_bytes, 4_194_240);
    assert!(sum_bytes <= prof_bal.memo_budget_bytes);

    let prof_tight = ReactivityProfile::balanced().with_budgets(100_000, 4_096, 160, 1);
    let pl_tight = plan_reactivity(&m2, &sp2, &prof_tight)?;
    assert_eq!(pl_tight.memo_bytes_used, 160);
    for nid in [nm1, nm2] {
        assert!(matches!(
            pl_tight.action_of(nid),
            Some(ReactiveAction::MemoCheckpoint { max_entries: 1, .. })
        ));
    }
    Ok(())
}
