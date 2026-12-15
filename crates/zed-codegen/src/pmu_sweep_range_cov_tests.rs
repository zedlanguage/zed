//! Targeted unit coverage for `match_plan/range.rs` (`collect_cryptosafe_switch_regions`,
//! `is_cryptosafe_switch_scope`, `analyze_interval_set_pred`, and `unwrap_close_guard`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::RegionKind::{
    DagChunk, ElseBody, ElseHandler, GammaBranch, Lambda, ParBoolBranch, ParForkBranch, ThetaBody,
};
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, ForkMode, IdSpan, JoinMode, ModuleBuilder, Node, NodeId, NodeKind,
    ParBoolOp, ParForkPlan, ParamSpec, PrimOp, RegionId, RegionKind, TestIntervalSetSpec,
    ThetaKeyOnlySplit, ThetaLoopKind, ThetaLoopPlan, ThetaStepCountSpec, ValueId, ZirInterval,
    ZirType, emit_test_interval_set, plan_module_rc,
};

use crate::match_gen::analyze_module_switch_plans;
use crate::match_plan::{collect_cryptosafe_switch_regions, is_cryptosafe_switch_scope};
use crate::proof_opts::analyze_module_opts;

type TestRes = Result<(), Box<dyn Error>>;
const SP: Span = Span::synthetic();

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_fn1() -> EdgeFact {
    let (params, results) = (vec![ZirType::Int], vec![ZirType::Int]);
    EdgeFact::typed(ZirType::Function { params, results })
}
fn ci(b: &mut ModuleBuilder, r: RegionId, v: i64) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_const(r, ConstVal::Int(Int::from(v)), f_int(), SP)?.1)
}
fn cb(b: &mut ModuleBuilder, r: RegionId, v: bool) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_const(r, ConstVal::Bool(v), f_bool(), SP)?.1)
}
fn ireg(
    b: &mut ModuleBuilder,
    rk: RegionKind,
    ps: &[ParamSpec],
    v: i64,
) -> Result<RegionId, Box<dyn Error>> {
    let (r, _) = b.create_region(rk, ps)?;
    let c = ci(b, r, v)?;
    b.set_region_results(r, &[c])?;
    Ok(r)
}
fn breg(b: &mut ModuleBuilder, rk: RegionKind, v: bool) -> Result<RegionId, Box<dyn Error>> {
    let (r, _) = b.create_region(rk, &[])?;
    let c = cb(b, r, v)?;
    b.set_region_results(r, &[c])?;
    Ok(r)
}
fn mk_theta_plan(bound: Option<u64>, it: &Interner) -> ThetaLoopPlan {
    let split = ThetaKeyOnlySplit {
        enabled: false,
        key_only_slots: vec![],
        cryptosafe_padded_bound: bound,
    };
    let step = ThetaStepCountSpec::ExactConst(8);
    ThetaLoopPlan::new(
        ThetaLoopKind::GenLoop,
        vec![],
        vec![],
        vec![],
        vec![],
        step,
        None,
        split,
        false,
        None,
        SP,
        it,
    )
}

#[test]
fn match_plan_range_cryptosafe_regions_and_scope_closure() -> TestRes {
    let (mut b, it) = (ModuleBuilder::new(), Interner::new());
    let (pi, pu) = (
        [ParamSpec::new(f_int())],
        [ParamSpec::new(EdgeFact::unknown())],
    );
    let (f0, r0, p0) = b.begin_function(SymId(1), &pi, true, SP)?;
    b.set_entry(f0);
    let (tb0, tp0) = b.create_region(ThetaBody, &pi)?;
    let bf0 = cb(&mut b, tb0, false)?;
    b.set_region_results(tb0, &[bf0, tp0[0]])?;
    let _ = b.emit_theta(r0, tb0, &[p0[0]], &[f_int()], SP)?;
    let (lam0, lp0) = b.create_region(Lambda, &pi)?;
    b.set_region_results(lam0, &[lp0[0]])?;
    let _ = b.emit_lambda(r0, lam0, 1, 1, &[], f_fn1(), SP)?;
    let gb0 = ireg(&mut b, GammaBranch, &[], 1)?;
    let bt = cb(&mut b, r0, true)?;
    let _ = b.emit_gamma(r0, bt, &[], &[gb0, gb0], &[f_int()], SP)?;
    let pbb0 = breg(&mut b, ParBoolBranch, true)?;
    let _ = b.emit_par_bool(r0, ParBoolOp::And, false, &[], &[pbb0, pbb0], f_bool(), SP)?;
    let (eb0, eb1) = (
        ireg(&mut b, ElseBody, &[], 2)?,
        ireg(&mut b, ElseBody, &[], 5)?,
    );
    let (eh0, ed0) = (
        ireg(&mut b, ElseHandler, &pu, 3)?,
        ireg(&mut b, ElseHandler, &pu, 4)?,
    );
    let arm0 = ElseArm {
        atom: SymId(7),
        handler: eh0,
    };
    let _ = b.emit_else_handle(r0, eb0, &[arm0], Some(ed0), &[], &[f_int()], SP)?;
    let _ = b.emit_else_handle(r0, eb1, &[], None, &[], &[f_int()], SP)?;
    let (pfb, dch) = (
        ireg(&mut b, ParForkBranch, &[], 6)?,
        ireg(&mut b, DagChunk, &[], 7)?,
    );
    b.set_region_results(r0, &[p0[0]])?;
    let base_ct = [r0, tb0, lam0, gb0, eh0, ed0, pfb, dch];
    verify_cryptosafe_sibling_funcs(b, &it, f0, &base_ct)
}

fn verify_cryptosafe_sibling_funcs(
    mut b: ModuleBuilder,
    it: &Interner,
    f0: zed_zir::FuncId,
    base_ct: &[RegionId; 8],
) -> TestRes {
    let (r0, gb0, pfb, dch) = (base_ct[0], base_ct[3], base_ct[6], base_ct[7]);
    let (_, r1, _) = b.begin_function(SymId(2), &[], true, SP)?;
    let (n_cs, c1) = b.emit_const(r1, ConstVal::Int(Int::from(10)), f_int(), SP)?;
    b.set_region_results(r1, &[c1])?;

    let (_, r2, _) = b.begin_function(SymId(3), &[], true, SP)?;
    let pb2 = breg(&mut b, ParBoolBranch, true)?;
    let (_, pb_o) = b.emit_par_bool(r2, ParBoolOp::Or, true, &[], &[pb2, pb2], f_bool(), SP)?;
    let g2a = ireg(&mut b, GammaBranch, &[], 20)?;
    let (_, g2_o) = b.emit_gamma(r2, pb_o, &[], &[g2a, g2a], &[f_int()], SP)?;
    b.set_region_results(r2, &[g2_o[0]])?;

    let (_, r2l, _) = b.begin_function(SymId(4), &[], true, SP)?;
    let btl = cb(&mut b, r2l, true)?;
    let (g_low, _) = b.create_region(GammaBranch, &[])?;
    let pbl = breg(&mut b, ParBoolBranch, true)?;
    let _ = b.emit_par_bool(g_low, ParBoolOp::And, true, &[], &[pbl, pbl], f_bool(), SP)?;
    let gcl_v = ci(&mut b, g_low, 30)?;
    b.set_region_results(g_low, &[gcl_v])?;
    let g_top = ireg(&mut b, GammaBranch, &[], 31)?;
    let (_, gl_o) = b.emit_gamma(r2l, btl, &[], &[g_low, g_top], &[f_int()], SP)?;
    b.set_region_results(r2l, &[gl_o[0]])?;

    let (_, r3, _) = b.begin_function(SymId(5), &[], true, SP)?;
    let (n_pl, bt3) = b.emit_const(r3, ConstVal::Bool(false), f_bool(), SP)?;
    let g3a = ireg(&mut b, GammaBranch, &[], 40)?;
    let (_, g3_o) = b.emit_gamma(r3, bt3, &[], &[g3a, g3a], &[f_int()], SP)?;
    b.set_region_results(r3, &[g3_o[0]])?;
    let (r_orph, _) = b.create_region(GammaBranch, &[])?;

    let mut m = b.finish();
    attach_synthetic_fork_and_dag(&mut m, r0, pfb, dch)?;
    m.cryptosafe_funcs.push(f0);
    let mk_pf = |node, cryptosafe| ParForkPlan {
        node,
        branch_quanta: vec![],
        guard: None,
        spec_mem_headroom_pct: 0,
        cryptosafe,
    };
    m.par_fork_plans
        .extend([mk_pf(n_pl, false), mk_pf(n_cs, true)]);
    m.theta_plans.push(mk_theta_plan(None, it));

    let (all_ct, ct_r) = collect_cryptosafe_switch_regions(&m);
    let ct_idx = crate::ssa_flat_mut::CtRcScopeIndex::build(&m);
    assert!(
        !all_ct
            && base_ct
                .iter()
                .chain(&[r1, r2, r2l])
                .all(|r| ct_r.contains(r) && ct_idx.is_cryptosafe_switch(*r))
    );
    assert!(!ct_r.contains(&r3) && !ct_r.contains(&g3a));
    assert!(!ct_idx.is_cryptosafe_switch(r3) && !ct_idx.is_cryptosafe_switch(g3a));
    assert!(
        [r0, gb0, r1, g2a, g_top]
            .iter()
            .all(|&r| is_cryptosafe_switch_scope(&m, r) && ct_idx.is_cryptosafe_switch(r))
    );
    assert!(
        [r3, g3a, r_orph]
            .iter()
            .all(|&r| !is_cryptosafe_switch_scope(&m, r) && !ct_idx.is_cryptosafe_switch(r))
    );

    m.theta_plans.push(mk_theta_plan(Some(8), it));
    assert_eq!(
        collect_cryptosafe_switch_regions(&m),
        (true, FastHashSet::default())
    );
    assert!(is_cryptosafe_switch_scope(&m, r3));
    assert!(crate::ssa_flat_mut::CtRcScopeIndex::build(&m).is_cryptosafe_switch(r3));
    Ok(())
}

fn attach_synthetic_fork_and_dag(
    m: &mut zed_zir::ZirModule,
    r0: RegionId,
    pfb: RegionId,
    dch: RegionId,
) -> TestRes {
    let s = u32::try_from(m.region_pool.len())?;
    m.region_pool.extend([pfb, RegionId(999), dch]);
    let pfk = NodeKind::ParFork {
        join_mode: JoinMode::All,
        fork_mode: ForkMode::Inline,
        spec_arm_mask: 0,
        branches: IdSpan::new(s, 2),
    };
    let dsk = NodeKind::DagSchedule {
        fork_mode: ForkMode::Inline,
        chunks: IdSpan::new(s + 2, 1),
        schedule_idx: 0,
    };
    let pfn = m.nodes.push(Node {
        region: r0,
        kind: pfk,
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
    });
    let dsn = m.nodes.push(Node {
        region: r0,
        kind: dsk,
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
    });
    if let Some(reg0) = m.regions.get_mut(r0) {
        reg0.nodes.extend([pfn, dsn, NodeId(999)]);
    }
    Ok(())
}

#[test]
fn match_plan_range_interval_set_and_close_guard_edges() -> TestRes {
    let pi = [ParamSpec::new(f_int())];
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(SymId(10), &pi, true, SP)?;
    b.set_entry(fid);
    let ivs = vec![ZirInterval { lo: 1, hi: 3 }, ZirInterval { lo: 7, hi: 8 }];
    let (_, p0) = emit_test_interval_set(
        &mut b,
        root,
        ps[0],
        &TestIntervalSetSpec::new(ivs, false),
        SP,
    )?;
    let th0 = ireg(&mut b, GammaBranch, &pi, 100)?;
    let (el0, ep0) = b.create_region(GammaBranch, &pi)?;
    let iv1 = vec![ZirInterval { lo: 10, hi: 12 }];
    let (_, p1) = emit_test_interval_set(
        &mut b,
        el0,
        ep0[0],
        &TestIntervalSetSpec::new(iv1, false),
        SP,
    )?;
    let (th1, el1) = (
        ireg(&mut b, GammaBranch, &[], 200)?,
        ireg(&mut b, GammaBranch, &[], -1)?,
    );
    let (_, g1) = b.emit_gamma(el0, p1, &[], &[el1, th1], &[f_int()], SP)?;
    b.set_region_results(el0, &[g1[0]])?;
    let (_, g0) = b.emit_gamma(root, p0, &[ps[0]], &[el0, th0], &[f_int()], SP)?;
    b.set_region_results(root, &[g0[0]])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let ps_out = analyze_module_switch_plans(&m, &rc, &analyze_module_opts(&m, &rc, true));
    assert_eq!(
        (ps_out.len(), ps_out[0].arm_count, ps_out[0].key_count),
        (1, 2, 8)
    );

    let neg_cases = [
        (true, false, 5, f_int()),
        (false, true, 5, f_int()),
        (false, false, 300, f_int()),
        (false, false, 5, EdgeFact::unknown()),
    ];
    for (neg, ct, hi, fact) in neg_cases {
        let mut bn = ModuleBuilder::new();
        let (fnid, rn, nps) = bn.begin_function(SymId(11), &[ParamSpec::new(fact)], true, SP)?;
        bn.set_entry(fnid);
        let spc =
            TestIntervalSetSpec::new(vec![ZirInterval { lo: 0, hi }], neg).with_constant_time(ct);
        let (_, pr) = emit_test_interval_set(&mut bn, rn, nps[0], &spc, SP)?;
        let (t, e) = (
            ireg(&mut bn, GammaBranch, &[], 1)?,
            ireg(&mut bn, GammaBranch, &[], 0)?,
        );
        let (_, go) = bn.emit_gamma(rn, pr, &[], &[e, t], &[f_int()], SP)?;
        bn.set_region_results(rn, &[go[0]])?;
        let mn = bn.finish();
        let rcn = plan_module_rc(&mn)?;
        assert!(
            analyze_module_switch_plans(&mn, &rcn, &analyze_module_opts(&mn, &rcn, true))
                .is_empty()
        );
    }
    Ok(())
}

#[test]
fn match_plan_range_close_guard_switch_plan() -> TestRes {
    let mut bc = ModuleBuilder::new();
    let pu = [ParamSpec::new(EdgeFact::unknown())];
    let (fc, rcr, cps) = bc.begin_function(SymId(12), &pu, true, SP)?;
    bc.set_entry(fc);
    let mk_cg =
        |bc: &mut ModuleBuilder, ow: RegionId, s: SymId| -> Result<ValueId, Box<dyn Error>> {
            let (_, isa) = bc.emit_prim(ow, PrimOp::AtomIs(s), &[cps[0]], f_bool(), SP)?;
            let (bf, bt) = (breg(bc, GammaBranch, false)?, breg(bc, GammaBranch, true)?);
            Ok(bc.emit_gamma(ow, isa, &[], &[bf, bt], &[f_bool()], SP)?.1[0])
        };
    let gp0 = mk_cg(&mut bc, rcr, SymId(1))?;
    let cth0 = ireg(&mut bc, GammaBranch, &[], 11)?;
    let (cel0, _) = bc.create_region(GammaBranch, &[])?;
    let gp1 = mk_cg(&mut bc, cel0, SymId(2))?;
    let (cth1, cel1) = (
        ireg(&mut bc, GammaBranch, &[], 22)?,
        ireg(&mut bc, GammaBranch, &[], 0)?,
    );
    let (_, cg1) = bc.emit_gamma(cel0, gp1, &[], &[cel1, cth1], &[f_int()], SP)?;
    bc.set_region_results(cel0, &[cg1[0]])?;
    let (_, cg0) = bc.emit_gamma(rcr, gp0, &[], &[cel0, cth0], &[f_int()], SP)?;
    bc.set_region_results(rcr, &[cg0[0]])?;
    let mc = bc.finish();
    let rcc = plan_module_rc(&mc)?;
    assert_eq!(
        analyze_module_switch_plans(&mc, &rcc, &analyze_module_opts(&mc, &rcc, true)).len(),
        1
    );
    Ok(())
}
