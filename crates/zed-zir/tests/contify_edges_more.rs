//! Edge-case, nested-group composition, heterogeneous-slot, preserved-control,
//! and scope-conflict soundness tests for `contify-zir`.

mod common;

use std::error::Error;

use common::count_kind;
use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, ContifyDecision, ContifySkipReason, EdgeFact, ModuleBuilder, NodeKind,
    ParamSpec, PrimOp, RegionKind, ZirModule, ZirType, analyze_contification, contify_module,
    plan_module_rc, validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn heterogeneous_mutual_slots_sentinels_and_all_entry_loop_with_no_direct_exit() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let str_f = EdgeFact::typed(ZirType::Str);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let f32_f = EdgeFact::typed(ZirType::F32);
    let rat_f = EdgeFact::typed(ZirType::Rat);
    let unit_f = EdgeFact::typed(ZirType::Unit);
    let unk_f = EdgeFact::typed(ZirType::Unknown);
    let port_sym = interner.intern("p");
    let port2_sym = interner.intern("p2");
    let state_f = EdgeFact::typed(ZirType::State(port_sym));
    let state2_f = EdgeFact::typed(ZirType::State(port2_sym));

    // Exercises sentinel emission across scalar/heap/heterogeneous types AND
    // multi-entry ThetaLoop with `!has_direct_exit` (both branches enter loop!).
    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("hetero_loop"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(str_f.clone()),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f32_f.clone()),
            ParamSpec::new(rat_f.clone()),
            ParamSpec::new(unit_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);

    // L_a takes (a_fn, b_fn, n: Int, f64, f32, rat, unit) -> Str
    // L_b takes (a_fn, b_fn, s: Str) -> Str  (fewer & heterogeneous slots!)
    let (la_r, lap) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f32_f),
            ParamSpec::new(rat_f),
            ParamSpec::new(unit_f),
        ],
    )?;
    let (_, z) = b.emit_const(la_r, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, done) = b.emit_prim(la_r, PrimOp::Eq, &[lap[2], z], bool_f.clone(), syn)?;
    let (la_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, s_lit) = b.emit_const(
        la_rec,
        ConstVal::Str("ping".to_string()),
        str_f.clone(),
        syn,
    )?;
    let (_, la_call) = b.emit_apply(
        la_rec,
        ApplyTarget::Indirect,
        &[lap[1], lap[0], lap[1], s_lit],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b.set_region_results(la_rec, &la_call)?;
    let (la_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, s_done) = b.emit_const(
        la_base,
        ConstVal::Str("done".to_string()),
        str_f.clone(),
        syn,
    )?;
    b.set_region_results(la_base, &[s_done])?;
    let (_, la_g) = b.emit_gamma(
        la_r,
        done,
        &[],
        &[la_rec, la_base],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b.set_region_results(la_r, &la_g)?;
    let (_, la_v) = b.emit_lambda(r0, la_r, 7, 1, &[], unk_f.clone(), syn)?;

    let (lb_r, lbp) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(str_f.clone()),
        ],
    )?;
    let (_, lb_done) = b.emit_const(lb_r, ConstVal::Bool(true), bool_f.clone(), syn)?;
    let (lb_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z0) = b.emit_const(lb_rec, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, cf64) = b.emit_const(
        lb_rec,
        ConstVal::F64(CanonF64::new(1.0)),
        EdgeFact::typed(ZirType::F64),
        syn,
    )?;
    let (_, cf32) = b.emit_const(
        lb_rec,
        ConstVal::F32(CanonF32::new(1.0)),
        EdgeFact::typed(ZirType::F32),
        syn,
    )?;
    let (_, crat) = b.emit_const(
        lb_rec,
        ConstVal::Rat(Rat::zero()),
        EdgeFact::typed(ZirType::Rat),
        syn,
    )?;
    let (_, cu) = b.emit_const(lb_rec, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), syn)?;
    let (_, lb_call) = b.emit_apply(
        lb_rec,
        ApplyTarget::Indirect,
        &[lbp[0], lbp[0], lbp[1], z0, cf64, cf32, crat, cu],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b.set_region_results(lb_rec, &lb_call)?;
    let (lb_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(lb_base, &[lbp[2]])?;
    let (_, lb_g) = b.emit_gamma(
        lb_r,
        lb_done,
        &[],
        &[lb_rec, lb_base],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b.set_region_results(lb_r, &lb_g)?;
    let (_, lb_v) = b.emit_lambda(r0, lb_r, 3, 1, &[], unk_f, syn)?;

    // Both branches of Gamma enter the loop (`!has_direct_exit`)!
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c0) = b.emit_apply(
        br0,
        ApplyTarget::Indirect,
        &[la_v, la_v, lb_v, ps[1], ps[3], ps[4], ps[5], ps[6]],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b.set_region_results(br0, &c0)?;

    let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = b.emit_apply(
        br1,
        ApplyTarget::Indirect,
        &[lb_v, la_v, lb_v, ps[2]],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b.set_region_results(br1, &c1)?;

    let (_, gam) = b.emit_gamma(
        r0,
        ps[0],
        &[],
        &[br0, br1],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b.set_region_results(r0, &gam)?;
    let module = b.finish();

    let (after, stats) = contify_module(&module)?;
    assert_eq!(stats.recursive_lambdas_lowered, 2);
    assert_eq!(stats.theta_loops_created, 1);
    assert_eq!(
        count_kind(&after, |k| matches!(k, NodeKind::Lambda { .. })),
        0
    );
    validate_module(&after)?;
    let rc_plan = plan_module_rc(&after)?;
    verify_rc_balance(&after, &rc_plan)?;

    // R9-U1 (Contify S1): mixed-state and distinct-port join groups must be cleanly
    // declined (never widening `State` into `Union` or emitting `Const(Unit): State`),
    // while pure same-port `State` joins (`!has_direct_exit`) still contify & validate.
    let mut b2 = ModuleBuilder::new();
    let (fid2, r2, p2) = b2.begin_function(
        interner.intern("state_mixed_declined"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(state_f.clone()),
            ParamSpec::new(state2_f.clone()),
        ],
        true,
        syn,
    )?;
    b2.set_entry(fid2);
    let l_state_fn = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::State(port_sym), ZirType::State(port2_sym)],
        results: vec![ZirType::Str],
    });
    let l_plain_fn = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::F64],
        results: vec![ZirType::Str],
    });
    let (ls_r, _) = b2.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(state_f.clone()),
            ParamSpec::new(state2_f.clone()),
        ],
    )?;
    let (_, ls_s) = b2.emit_const(ls_r, ConstVal::Str("st".to_string()), str_f.clone(), syn)?;
    b2.set_region_results(ls_r, &[ls_s])?;
    let (ls_n, ls_v) = b2.emit_lambda(r2, ls_r, 2, 1, &[], l_state_fn, syn)?;

    let (lp_r, _) = b2.create_region(RegionKind::Lambda, &[ParamSpec::new(f64_f)])?;
    let (_, lp_s) = b2.emit_const(lp_r, ConstVal::Str("ok".to_string()), str_f.clone(), syn)?;
    b2.set_region_results(lp_r, &[lp_s])?;
    let (lp_n, lp_v) = b2.emit_lambda(r2, lp_r, 1, 1, &[], l_plain_fn, syn)?;

    let (ba, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (ba0, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ca0) = b2.emit_apply(
        ba0,
        ApplyTarget::Indirect,
        &[ls_v, p2[3], p2[4]],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b2.set_region_results(ba0, &ca0)?;
    let (ba1, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ca1) = b2.emit_apply(
        ba1,
        ApplyTarget::Indirect,
        &[lp_v, p2[2]],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b2.set_region_results(ba1, &ca1)?;
    let (_, ga) = b2.emit_gamma(
        ba,
        p2[1],
        &[],
        &[ba0, ba1],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b2.set_region_results(ba, &ga)?;

    let (bb, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (bb0, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cb0) = b2.emit_apply(
        bb0,
        ApplyTarget::Indirect,
        &[lp_v, p2[2]],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b2.set_region_results(bb0, &cb0)?;
    let (bb1, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cb1) = b2.emit_apply(
        bb1,
        ApplyTarget::Indirect,
        &[ls_v, p2[3], p2[4]],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b2.set_region_results(bb1, &cb1)?;
    let (_, gb) = b2.emit_gamma(
        bb,
        p2[1],
        &[],
        &[bb0, bb1],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b2.set_region_results(bb, &gb)?;

    let (_, g_top) = b2.emit_gamma(r2, p2[0], &[], &[ba, bb], std::slice::from_ref(&str_f), syn)?;
    b2.set_region_results(r2, &g_top)?;
    let mod2 = b2.finish();
    let plan2 = analyze_contification(&mod2)?;
    assert_eq!(
        plan2.decision(ls_n),
        Some(ContifyDecision::Kept(ContifySkipReason::ScopeConflict))
    );
    assert_eq!(
        plan2.decision(lp_n),
        Some(ContifyDecision::Kept(ContifySkipReason::ScopeConflict))
    );
    let (after2, stats2) = contify_module(&mod2)?;
    assert_eq!(stats2.lambdas_contified, 0);
    validate_module(&after2)?;

    // Pure same-port `State(p)` GammaJoin (`!has_direct_exit`): contifies cleanly with
    // zero sentinel constants, plus a direct-exit State-result group that is cleanly declined.
    for (same_port, with_direct_exit) in [(true, false), (false, false), (true, true)] {
        let mut b3 = ModuleBuilder::new();
        let ret_f = if with_direct_exit {
            state_f.clone()
        } else {
            str_f.clone()
        };
        let (fid3, r3, p3) = b3.begin_function(
            interner.intern("state_pure_join"),
            &[
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(state_f.clone()),
                ParamSpec::new(state2_f.clone()),
            ],
            true,
            syn,
        )?;
        b3.set_entry(fid3);
        let p_b = if same_port {
            state_f.clone()
        } else {
            state2_f.clone()
        };
        let fn_a = EdgeFact::typed(ZirType::Function {
            params: vec![state_f.ty.clone()],
            results: vec![ret_f.ty.clone()],
        });
        let fn_b = EdgeFact::typed(ZirType::Function {
            params: vec![p_b.ty.clone()],
            results: vec![ret_f.ty.clone()],
        });
        let (l1r, l1p) =
            b3.create_region(RegionKind::Lambda, &[ParamSpec::new(state_f.clone())])?;
        let r1 = if with_direct_exit {
            l1p[0]
        } else {
            b3.emit_const(l1r, ConstVal::Str("a".to_string()), str_f.clone(), syn)?
                .1
        };
        b3.set_region_results(l1r, &[r1])?;
        let (_, l1v) = b3.emit_lambda(r3, l1r, 1, 1, &[], fn_a, syn)?;
        let (l2r, l2p) = b3.create_region(RegionKind::Lambda, &[ParamSpec::new(p_b)])?;
        let r2_v = if with_direct_exit {
            l2p[0]
        } else {
            b3.emit_const(l2r, ConstVal::Str("b".to_string()), str_f.clone(), syn)?
                .1
        };
        b3.set_region_results(l2r, &[r2_v])?;
        let (_, l2v) = b3.emit_lambda(r3, l2r, 1, 1, &[], fn_b, syn)?;
        let arg_b = if same_port { p3[2] } else { p3[3] };
        let (g0, _) = b3.create_region(RegionKind::GammaBranch, &[])?;
        let (g00, _) = b3.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c00) = b3.emit_apply(
            g00,
            ApplyTarget::Indirect,
            &[l1v, p3[2]],
            std::slice::from_ref(&ret_f),
            syn,
        )?;
        b3.set_region_results(g00, &c00)?;
        let (g01, _) = b3.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c01) = b3.emit_apply(
            g01,
            ApplyTarget::Indirect,
            &[l2v, arg_b],
            std::slice::from_ref(&ret_f),
            syn,
        )?;
        b3.set_region_results(g01, &c01)?;
        let g0_branches = if with_direct_exit {
            let (g02, _) = b3.create_region(RegionKind::GammaBranch, &[])?;
            b3.set_region_results(g02, &[p3[2]])?;
            vec![g00, g01, g02]
        } else {
            vec![g00, g01]
        };
        let (_, ga3) = b3.emit_gamma(
            g0,
            p3[1],
            &[],
            &g0_branches,
            std::slice::from_ref(&ret_f),
            syn,
        )?;
        b3.set_region_results(g0, &ga3)?;
        let (g1, _) = b3.create_region(RegionKind::GammaBranch, &[])?;
        let (g10, _) = b3.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c10) = b3.emit_apply(
            g10,
            ApplyTarget::Indirect,
            &[l2v, arg_b],
            std::slice::from_ref(&ret_f),
            syn,
        )?;
        b3.set_region_results(g10, &c10)?;
        let (g11, _) = b3.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c11) = b3.emit_apply(
            g11,
            ApplyTarget::Indirect,
            &[l1v, p3[2]],
            std::slice::from_ref(&ret_f),
            syn,
        )?;
        b3.set_region_results(g11, &c11)?;
        let (_, gb3) = b3.emit_gamma(
            g1,
            p3[1],
            &[],
            &[g10, g11],
            std::slice::from_ref(&ret_f),
            syn,
        )?;
        b3.set_region_results(g1, &gb3)?;
        let (_, gt3) = b3.emit_gamma(r3, p3[0], &[], &[g0, g1], &[ret_f], syn)?;
        b3.set_region_results(r3, &gt3)?;
        let m3 = b3.finish();
        let (after3, stats3) = contify_module(&m3)?;
        validate_module(&after3)?;
        if same_port && !with_direct_exit {
            assert_eq!(stats3.join_points_lowered, 2);
            assert_eq!(
                count_kind(&after3, |k| matches!(k, NodeKind::Lambda { .. })),
                0
            );
            let rc3 = plan_module_rc(&after3)?;
            verify_rc_balance(&after3, &rc3)?;
        } else {
            assert_eq!(stats3.lambdas_contified, 0);
        }
    }

    // 4. Nested pure-`Int` `ThetaLoop` inside a branch of an outer `State(p1)` `GammaJoin`:
    //    outer join has `has_direct_exit == true` (declined by `check_group_state_slots`),
    //    while inner `ThetaLoop` contifies cleanly (`theta_loops_created == 1, lambdas_kept == 2`).
    let mut b4 = ModuleBuilder::new();
    let fn_gen_st = EdgeFact::typed(ZirType::Function {
        params: Vec::new(),
        results: vec![state_f.ty.clone()],
    });
    let (fid4, r4, p4) = b4.begin_function(
        interner.intern("nested_theta_under_state_join"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(fn_gen_st),
        ],
        true,
        syn,
    )?;
    b4.set_entry(fid4);
    let fn_st_str = EdgeFact::typed(ZirType::Function {
        params: vec![state_f.ty.clone()],
        results: vec![str_f.ty.clone()],
    });
    let (j1r, _) = b4.create_region(RegionKind::Lambda, &[ParamSpec::new(state_f.clone())])?;
    let (_, j1s) = b4.emit_const(j1r, ConstVal::Str("j1".to_string()), str_f.clone(), syn)?;
    b4.set_region_results(j1r, &[j1s])?;
    let (_, j1v) = b4.emit_lambda(r4, j1r, 1, 1, &[], fn_st_str.clone(), syn)?;
    let (j2r, _) = b4.create_region(RegionKind::Lambda, &[ParamSpec::new(state_f.clone())])?;
    let (_, j2s) = b4.emit_const(j2r, ConstVal::Str("j2".to_string()), str_f.clone(), syn)?;
    b4.set_region_results(j2r, &[j2s])?;
    let (_, j2v) = b4.emit_lambda(r4, j2r, 1, 1, &[], fn_st_str, syn)?;

    let (g0, _) = b4.create_region(RegionKind::GammaBranch, &[])?;
    let (g00, _) = b4.create_region(RegionKind::GammaBranch, &[])?;
    let fn_loop = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Unknown, ZirType::Int],
        results: vec![ZirType::Str],
    });
    let (lr, lp) = b4.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(EdgeFact::unknown()), ParamSpec::new(int_f)],
    )?;
    let (lb0, _) = b4.create_region(RegionKind::GammaBranch, &[])?;
    let (lb1, _) = b4.create_region(RegionKind::GammaBranch, &[])?;
    let (_, st_lp) = b4.emit_apply(
        lb1,
        ApplyTarget::Indirect,
        &[p4[3]],
        std::slice::from_ref(&state_f),
        syn,
    )?;
    let (_, ex_lp) = b4.emit_apply(
        lb1,
        ApplyTarget::Indirect,
        &[j1v, st_lp[0]],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b4.set_region_results(lb1, &ex_lp)?;
    let (_, rec_lp) = b4.emit_apply(
        lb0,
        ApplyTarget::Indirect,
        &[lp[0], lp[0], lp[1]],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b4.set_region_results(lb0, &rec_lp)?;
    let (_, lg) = b4.emit_gamma(
        lr,
        p4[1],
        &[],
        &[lb0, lb1],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b4.set_region_results(lr, &lg)?;
    let (_, lv) = b4.emit_lambda(g00, lr, 2, 1, &[], fn_loop, syn)?;
    let (_, call_lp) = b4.emit_apply(
        g00,
        ApplyTarget::Indirect,
        &[lv, lv, p4[2]],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b4.set_region_results(g00, &call_lp)?;
    let (g01, _) = b4.create_region(RegionKind::GammaBranch, &[])?;
    let (_, st01) = b4.emit_apply(
        g01,
        ApplyTarget::Indirect,
        &[p4[3]],
        std::slice::from_ref(&state_f),
        syn,
    )?;
    let (_, c01) = b4.emit_apply(
        g01,
        ApplyTarget::Indirect,
        &[j2v, st01[0]],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b4.set_region_results(g01, &c01)?;
    let (_, ga4) = b4.emit_gamma(
        g0,
        p4[1],
        &[],
        &[g00, g01],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b4.set_region_results(g0, &ga4)?;

    let (g1, _) = b4.create_region(RegionKind::GammaBranch, &[])?;
    let (g10, _) = b4.create_region(RegionKind::GammaBranch, &[])?;
    let (_, st10) = b4.emit_apply(
        g10,
        ApplyTarget::Indirect,
        &[p4[3]],
        std::slice::from_ref(&state_f),
        syn,
    )?;
    let (_, c10) = b4.emit_apply(
        g10,
        ApplyTarget::Indirect,
        &[j2v, st10[0]],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b4.set_region_results(g10, &c10)?;
    let (g11, _) = b4.create_region(RegionKind::GammaBranch, &[])?;
    let (_, st11) = b4.emit_apply(
        g11,
        ApplyTarget::Indirect,
        &[p4[3]],
        std::slice::from_ref(&state_f),
        syn,
    )?;
    let (_, c11) = b4.emit_apply(
        g11,
        ApplyTarget::Indirect,
        &[j1v, st11[0]],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b4.set_region_results(g11, &c11)?;
    let (_, gb4) = b4.emit_gamma(
        g1,
        p4[1],
        &[],
        &[g10, g11],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    b4.set_region_results(g1, &gb4)?;
    let (_, gt4) = b4.emit_gamma(r4, p4[0], &[], &[g0, g1], &[str_f], syn)?;
    b4.set_region_results(r4, &gt4)?;
    let m4 = b4.finish();
    validate_module(&m4)?;
    let (after4, stats4) = contify_module(&m4)?;
    assert_eq!(stats4.theta_loops_created, 1);
    assert_eq!(stats4.lambdas_contified, 1);
    assert_eq!(stats4.lambdas_kept, 2);
    validate_module(&after4)?;
    Ok(())
}

#[test]
fn scope_conflict_and_empty_module_are_handled_soundly() -> TestRes {
    // 1. Empty module (0 lambdas) fast path.
    let empty = ZirModule::new();
    let empty_plan = analyze_contification(&empty)?;
    assert_eq!(empty_plan.lambda_count(), 0);
    assert_eq!(empty_plan.contifiable_count(), 0);
    assert_eq!(empty_plan.decision(zed_zir::NodeId(0)), None);
    let (_, empty_stats) = contify_module(&empty)?;
    assert_eq!(empty_stats.lambdas_inspected, 0);

    // 2. Scope conflict: `outer(self_o, x)` defines `inner(self_i, y) [self_o, x]`
    //    where `inner` tail-calls `outer` back while capturing `outer`'s param `x`.
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::typed(ZirType::Unknown);

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("scope_conflict"),
        &[ParamSpec::new(int_f.clone())],
        true,
        syn,
    )?;
    b.set_entry(fid);

    let (out_r, op) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (in_r, ip) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
    )?;
    let (_, iz) = b.emit_const(in_r, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, ieq) = b.emit_prim(in_r, PrimOp::Eq, &[ip[1], iz], bool_f.clone(), syn)?;
    let (i_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, i1) = b.emit_const(i_rec, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, iy1) = b.emit_prim(i_rec, PrimOp::Sub, &[ip[1], i1], int_f.clone(), syn)?;
    let (_, ic) = b.emit_apply(
        i_rec,
        ApplyTarget::Indirect,
        &[ip[0], ip[0], iy1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(i_rec, &ic)?;
    let (i_back, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ix1) = b.emit_prim(i_back, PrimOp::Sub, &[ip[3], iz], int_f.clone(), syn)?;
    let (_, ob) = b.emit_apply(
        i_back,
        ApplyTarget::Indirect,
        &[ip[2], ip[2], ix1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(i_back, &ob)?;
    let (_, ig) = b.emit_gamma(
        in_r,
        ieq,
        &[],
        &[i_rec, i_back],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(in_r, &ig)?;
    let (in_lam_n, in_lam_v) =
        b.emit_lambda(out_r, in_r, 2, 1, &[op[0], op[1]], unk_f.clone(), syn)?;

    let (_, oz) = b.emit_const(out_r, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, oeq) = b.emit_prim(out_r, PrimOp::Eq, &[op[1], oz], bool_f, syn)?;
    let (o_call_in, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cin) = b.emit_apply(
        o_call_in,
        ApplyTarget::Indirect,
        &[in_lam_v, in_lam_v, op[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(o_call_in, &cin)?;
    let (o_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(o_base, &[oz])?;
    let (_, og) = b.emit_gamma(
        out_r,
        oeq,
        &[],
        &[o_call_in, o_base],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(out_r, &og)?;
    let (out_lam_n, out_lam_v) = b.emit_lambda(r0, out_r, 2, 1, &[], unk_f, syn)?;

    let (_, top) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[out_lam_v, out_lam_v, ps[0]],
        &[int_f],
        syn,
    )?;
    b.set_region_results(r0, &top)?;
    let module = b.finish();

    let plan = analyze_contification(&module)?;
    assert_eq!(
        plan.decision(in_lam_n),
        Some(ContifyDecision::Kept(ContifySkipReason::ScopeConflict))
    );
    assert_eq!(
        plan.decision(out_lam_n),
        Some(ContifyDecision::Kept(ContifySkipReason::ScopeConflict))
    );
    let (after, stats) = contify_module(&module)?;
    assert_eq!(stats.lambdas_contified, 0);
    validate_module(&after)?;
    Ok(())
}

#[test]
fn polymorphic_unknown_state_join_loop_and_direct_exit_declined_safely() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let p_io = interner.intern("io");
    let st_f = EdgeFact::typed(ZirType::State(p_io));
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::unknown();
    let fn_gen_st = EdgeFact::typed(ZirType::Function {
        params: Vec::new(),
        results: vec![ZirType::State(p_io)],
    });

    // 1a. Polymorphic `Unknown`-param `GammaJoin` mixing `State(io)` and `Int`
    //     + 1b. 2-hop hidden `Unknown` via `id_unk(State)` vs `id_unk(Int)`.
    for two_hop in [false, true] {
        let mut b = ModuleBuilder::new();
        let id_fid = if two_hop {
            let (id_f, id_r, id_p) = b.begin_function(
                interner.intern("id_unk"),
                &[ParamSpec::new(unk_f.clone())],
                false,
                syn,
            )?;
            b.set_region_results(id_r, &[id_p[0]])?;
            Some(id_f)
        } else {
            None
        };
        let (fid, r, ps) = b.begin_function(
            interner.intern("poly_join_state_int"),
            &[
                ParamSpec::new(bool_f.clone()),
                ParamSpec::new(st_f.clone()),
                ParamSpec::new(int_f.clone()),
            ],
            true,
            syn,
        )?;
        b.set_entry(fid);
        let (arg0, arg1) = if let Some(id_f) = id_fid {
            let (_, a0) = b.emit_apply(
                r,
                ApplyTarget::Direct(id_f),
                &[ps[1]],
                std::slice::from_ref(&unk_f),
                syn,
            )?;
            let (_, a1) = b.emit_apply(
                r,
                ApplyTarget::Direct(id_f),
                &[ps[2]],
                std::slice::from_ref(&unk_f),
                syn,
            )?;
            (a0[0], a1[0])
        } else {
            (ps[1], ps[2])
        };
        let (jr, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(unk_f.clone())])?;
        let (_, c42) = b.emit_const(jr, ConstVal::Int(Int::from(42)), int_f.clone(), syn)?;
        b.set_region_results(jr, &[c42])?;
        let (jn, jv) = b.emit_lambda(r, jr, 1, 1, &[], unk_f.clone(), syn)?;
        let (b0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, call0) = b.emit_apply(
            b0,
            ApplyTarget::Indirect,
            &[jv, arg0],
            std::slice::from_ref(&int_f),
            syn,
        )?;
        b.set_region_results(b0, &call0)?;
        let (b1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, call1) = b.emit_apply(
            b1,
            ApplyTarget::Indirect,
            &[jv, arg1],
            std::slice::from_ref(&int_f),
            syn,
        )?;
        b.set_region_results(b1, &call1)?;
        let (_, g) = b.emit_gamma(r, ps[0], &[], &[b0, b1], std::slice::from_ref(&int_f), syn)?;
        b.set_region_results(r, &g)?;
        let m = b.finish();
        validate_module(&m)?;
        let plan = analyze_contification(&m)?;
        assert_eq!(
            plan.decision(jn),
            Some(ContifyDecision::Kept(ContifySkipReason::ScopeConflict))
        );
        let (after, stats) = contify_module(&m)?;
        assert_eq!(stats.lambdas_contified, 0);
        validate_module(&after)?;
    }

    // 2. Direct-exit `Unknown`-param `GammaJoin` (`needs_sentinels == true`) called with
    //    `State(io)` returning `Unknown` (and variant returning concrete `Int` so the
    //    call-site arg / param-slot guard is exercised independently of `group_results_risky`).
    for ret_unk in [true, false] {
        let mut b = ModuleBuilder::new();
        let ret_f = if ret_unk {
            unk_f.clone()
        } else {
            int_f.clone()
        };
        let (fid, r, ps) = b.begin_function(
            interner.intern("direct_exit_unk_param_state"),
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(st_f.clone())],
            true,
            syn,
        )?;
        b.set_entry(fid);
        let (jr, jp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(unk_f.clone())])?;
        let j_ret = if ret_unk {
            jp[0]
        } else {
            b.emit_const(jr, ConstVal::Int(Int::from(7)), int_f.clone(), syn)?
                .1
        };
        b.set_region_results(jr, &[j_ret])?;
        let (jn, jv) = b.emit_lambda(r, jr, 1, 1, &[], unk_f.clone(), syn)?;
        let mut branches = Vec::new();
        for _ in 0..2 {
            let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, call) = b.emit_apply(
                br,
                ApplyTarget::Indirect,
                &[jv, ps[1]],
                std::slice::from_ref(&ret_f),
                syn,
            )?;
            b.set_region_results(br, &call)?;
            branches.push(br);
        }
        let (b2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let dir_v = if ret_unk {
            ps[1]
        } else {
            b.emit_const(b2, ConstVal::Int(Int::from(9)), int_f.clone(), syn)?
                .1
        };
        b.set_region_results(b2, &[dir_v])?;
        branches.push(b2);
        let (_, g) = b.emit_gamma(r, ps[0], &[], &branches, std::slice::from_ref(&ret_f), syn)?;
        b.set_region_results(r, &g)?;
        let m = b.finish();
        validate_module(&m)?;
        let plan = analyze_contification(&m)?;
        assert_eq!(
            plan.decision(jn),
            Some(ContifyDecision::Kept(ContifySkipReason::ScopeConflict))
        );
        let (after, stats) = contify_module(&m)?;
        assert_eq!(stats.lambdas_contified, 0);
        validate_module(&after)?;
    }

    // 3. Direct-exit `GammaJoin` whose `host_region.results[0]` is `Unknown` while a member
    //    returns `State(io)` (or `Unknown` carrying `State(io)`) from `f: Function{[] -> [State]}`.
    for body_ret_state in [true, false] {
        let mut b = ModuleBuilder::new();
        let (fid, r, ps) = b.begin_function(
            interner.intern("direct_exit_unk_res_state"),
            &[
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(fn_gen_st.clone()),
            ],
            true,
            syn,
        )?;
        b.set_entry(fid);
        let (jr, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
        let (_, j_st) = b.emit_apply(
            jr,
            ApplyTarget::Indirect,
            &[ps[1]],
            std::slice::from_ref(&st_f),
            syn,
        )?;
        b.set_region_results(jr, &j_st)?;
        let j_lam_f = if body_ret_state {
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::State(p_io)],
            })
        } else {
            unk_f.clone()
        };
        let (jn, jv) = b.emit_lambda(r, jr, 1, 1, &[], j_lam_f, syn)?;
        let mut branches = Vec::new();
        for k in 1..=2i64 {
            let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (_, ck) = b.emit_const(br, ConstVal::Int(Int::from(k)), int_f.clone(), syn)?;
            let (_, call) = b.emit_apply(
                br,
                ApplyTarget::Indirect,
                &[jv, ck],
                std::slice::from_ref(&unk_f),
                syn,
            )?;
            b.set_region_results(br, &call)?;
            branches.push(br);
        }
        let (b2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, dir) = b.emit_apply(
            b2,
            ApplyTarget::Indirect,
            &[ps[1]],
            std::slice::from_ref(&st_f),
            syn,
        )?;
        b.set_region_results(b2, &dir)?;
        branches.push(b2);
        let (_, g) = b.emit_gamma(r, ps[0], &[], &branches, std::slice::from_ref(&unk_f), syn)?;
        b.set_region_results(r, &g)?;
        let m = b.finish();
        validate_module(&m)?;
        let plan = analyze_contification(&m)?;
        assert_eq!(
            plan.decision(jn),
            Some(ContifyDecision::Kept(ContifySkipReason::ScopeConflict))
        );
        let (after, stats) = contify_module(&m)?;
        assert_eq!(stats.lambdas_contified, 0);
        validate_module(&after)?;
    }
    Ok(())
}
