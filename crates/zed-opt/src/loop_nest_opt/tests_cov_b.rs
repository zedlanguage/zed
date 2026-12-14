//! Exhaustive unit coverage for `nested_licm` and `par_vec_plan` (`Wave O23`).

#![forbid(unsafe_code)]

use zed_zir::{
    ApplyTarget, FuncId, IdSpan, Node, NodeKind, PrimOp, Region, RegionId, RegionKind, ZirModule,
    ZirType, validate_module,
};

use crate::laws::OptLevel;
use crate::vectorize::SimdTargetSpec;

use super::tests::{
    EF, R, Res, Tb, V, ZRes, dom_iv, f_arr_i, f_bool, f_int, has_plan, has_rej, ps,
};
use super::{
    DEFAULT_MIN_WORK_QUANTUM, LoopNestOptConfig, LoopParVecPlan, ParVecRejectReason,
    hoist_nested_invariant_reductions, optimize_loop_nests, plan_loop_nest_par_vec,
};

#[test]
fn nested_licm_false_branch_guard_1out_while_and_api() -> Res {
    let mut bad = ZirModule::new();
    bad.entry = Some(FuncId(88));
    assert!(hoist_nested_invariant_reductions(&mut bad, false).is_err());

    let mut t1 = Tb::new();
    let (r1, p1) = t1.entry("api_h", &[dom_iv(1, 32)])?;
    let z0 = t1.ci(r1, 0)?;
    let out1 = t1.loop1(r1, 0, p1[0], z0, f_int(), |t, ob, _, acc| {
        t.loop1(ob, 0, p1[0], acc, f_int(), |t, ib, j, a| {
            t.pi(ib, PrimOp::Add, &[a, j])
        })
    })?;
    t1.b.set_region_results(r1, &[out1])?;
    let mut m1 = t1.b.finish();
    assert_eq!(hoist_nested_invariant_reductions(&mut m1, false)?, 1);
    validate_module(&m1)?;

    let mut t = Tb::new();
    let (root, pv) = t.entry("shapes", &[dom_iv(0, 64), f_int()])?;
    let rz = t.ci(root, 0)?;
    let out = t.loop1(root, 0, pv[0], rz, f_int(), |t, ob, iv, acc| {
        let s_false = build_false_guarded_div_loop(t, ob, iv, acc, [pv[0], pv[1]])?;
        let s_notrap = build_true_guarded_add_loop(t, ob, iv, acc, pv[0])?;
        let s_w1 = build_single_out_while_loop(t, ob, acc, pv[0])?;
        let s12 = t.pi(ob, PrimOp::Add, &[s_false, s_notrap])?;
        t.pi(ob, PrimOp::Add, &[s12, s_w1])
    })?;
    t.b.set_region_results(root, &[out])?;
    let opt = optimize_loop_nests(&t.b.finish(), OptLevel::Release);
    validate_module(&opt.module)?;
    assert_eq!(opt.report.nested_reductions_hoisted, 3);
    assert_eq!(opt.report.nested_zero_trip_guarded, 1);
    Ok(())
}

fn build_false_guarded_div_loop(t: &mut Tb, ob: R, iv: V, acc: V, lim_u: [V; 2]) -> ZRes<V> {
    let [n_v, u_v] = lim_u;
    let ge_p = t.pb(ob, PrimOp::Ge, &[iv, n_v])?;
    let (br_step, p_st) = t.reg(RegionKind::GammaBranch, &[f_int()])?;
    let (_, lp_u) = t.b.emit_load_param(br_step, 0, f_int(), t.sp)?;
    let s_div = t.loop1(br_step, 0, n_v, acc, f_int(), |t, ib, j, a| {
        let q = t.pi(ib, PrimOp::Div, &[j, lp_u])?;
        t.pi(ib, PrimOp::Add, &[a, q])
    })?;
    t.b.set_region_results(br_step, &[s_div])?;
    let (br_exit, _) = t.reg(RegionKind::GammaBranch, &[f_int()])?;
    t.b.set_region_results(br_exit, &[acc])?;
    let _ = p_st;
    Ok(t.gm(ob, ge_p, &[u_v], &[br_step, br_exit], &[f_int()])?[0])
}

fn build_true_guarded_add_loop(t: &mut Tb, ob: R, iv: V, acc: V, n_v: V) -> ZRes<V> {
    let lt_p = t.pb(ob, PrimOp::Lt, &[iv, n_v])?;
    let (br_exit, _) = t.reg(RegionKind::GammaBranch, &[])?;
    t.b.set_region_results(br_exit, &[acc])?;
    let (br_step, _) = t.reg(RegionKind::GammaBranch, &[])?;
    let s_add = t.loop1(br_step, 0, n_v, acc, f_int(), |t, ib, j, a| {
        t.pi(ib, PrimOp::Add, &[a, j])
    })?;
    t.b.set_region_results(br_step, &[s_add])?;
    Ok(t.gm(ob, lt_p, &[], &[br_exit, br_step], &[f_int()])?[0])
}

fn build_single_out_while_loop(t: &mut Tb, ob: R, acc: V, n_v: V) -> ZRes<V> {
    let cz = t.ci(ob, 0)?;
    let ep = t.pb(ob, PrimOp::Lt, &[cz, n_v])?;
    let (bz, p_bz) = t.reg(RegionKind::GammaBranch, &[f_int()])?;
    t.b.set_region_results(bz, &p_bz)?;
    let (br, _) = t.reg(RegionKind::GammaBranch, &[f_int()])?;
    let (_, lp_acc) = t.b.emit_load_param(br, 0, f_int(), t.sp)?;
    let s_w = t.loop1(br, 0, n_v, lp_acc, f_int(), |t, ib, j, a| {
        t.pi(ib, PrimOp::Add, &[a, j])
    })?;
    t.b.set_region_results(br, &[s_w])?;
    t.b.emit_return(br, &[s_w], t.sp)?;
    Ok(t.gm(ob, ep, &[acc], &[bz, br], &[f_int()])?[0])
}

#[test]
fn nested_licm_while_and_guarded_refusal_paths() -> Res {
    let mut t = Tb::new();
    let (hfid, hr, hpv) =
        t.b.begin_function(t.i.intern("imp_h"), &[ps(f_int())], false, t.sp)?;
    t.b.set_region_results(hr, &hpv)?;

    let (root, pv) = t.entry("nref", &[dom_iv(1, 32), f_arr_i()])?;
    let rz = t.ci(root, 0)?;
    let out = t.loop1(root, 0, pv[0], rz, f_int(), |t, ob, iv, acc| {
        let cz = t.ci(ob, 0)?;
        let ep = t.pb(ob, PrimOp::Lt, &[cz, pv[0]])?;

        let (g3a, _) = t.reg(RegionKind::GammaBranch, &[])?;
        t.b.set_region_results(g3a, &[acc])?;
        let (g3b, _) = t.reg(RegionKind::GammaBranch, &[])?;
        t.b.set_region_results(g3b, &[acc])?;
        let (g3c, _) = t.reg(RegionKind::GammaBranch, &[])?;
        t.b.set_region_results(g3c, &[acc])?;
        let o1 = t.gm(ob, iv, &[], &[g3a, g3b, g3c], &[f_int()])?[0];

        let ai = t.pi(ob, PrimOp::ArrayGet, &[pv[1], iv])?;
        let bad_sel = t.pb(ob, PrimOp::Eq, &[ai, cz])?;
        let (z2, pz2) = t.reg(RegionKind::GammaBranch, &[f_int()])?;
        t.b.set_region_results(z2, &pz2)?;
        let (r2, pr2) = t.reg(RegionKind::GammaBranch, &[f_int()])?;
        let extra = t.pi(r2, PrimOp::Add, &[pr2[0], pr2[0]])?;
        let s2 = t.loop1(r2, 0, pv[0], extra, f_int(), |t, ib, j, a| {
            t.pi(ib, PrimOp::Add, &[a, j])
        })?;
        t.b.set_region_results(r2, &[s2])?;
        let o2 = t.gm(ob, bad_sel, &[acc], &[z2, r2], &[f_int()])?[0];

        let (z3, pz3) = t.reg(RegionKind::GammaBranch, &[f_int()])?;
        t.b.set_region_results(z3, &pz3)?;
        let (r3, pr3) = t.reg(RegionKind::GammaBranch, &[f_int()])?;
        t.b.set_region_results(r3, &pr3)?;
        let o3 = t.gm(ob, ep, &[acc], &[z3, r3], &[f_int()])?[0];

        let o4 = add_while_refusal_gammas(t, ob, hfid, [iv, acc, pv[0], ep])?;
        let s12 = t.pi(ob, PrimOp::Add, &[o1, o2])?;
        let s34 = t.pi(ob, PrimOp::Add, &[o3, o4])?;
        t.pi(ob, PrimOp::Add, &[s12, s34])
    })?;
    t.b.set_region_results(root, &[out])?;
    let m = t.b.finish();
    validate_module(&m)?;
    let opt = optimize_loop_nests(&m, OptLevel::Release);
    validate_module(&opt.module)?;
    assert_eq!(opt.report.nested_reductions_hoisted, 0);
    Ok(())
}

fn add_while_refusal_gammas(t: &mut Tb, ob: R, hfid: FuncId, vs: [V; 4]) -> ZRes<V> {
    let [iv, acc, n_v, ep] = vs;
    let (z4, pz4) = t.reg(RegionKind::GammaBranch, &[f_int()])?;
    t.b.set_region_results(z4, &pz4)?;
    let (r4, _) = t.reg(RegionKind::GammaBranch, &[f_int()])?;
    let c0 = t.ci(r4, 0)?;
    let s4 = t.loop1(r4, 0, n_v, c0, f_int(), |t, ib, _, a| {
        t.pi(ib, PrimOp::Add, &[a, iv])
    })?;
    t.b.set_region_results(r4, &[s4])?;
    let o4 = t.gm(ob, ep, &[acc], &[z4, r4], &[f_int()])?[0];

    let iv_ep = t.pb(ob, PrimOp::Lt, &[iv, n_v])?;
    let (z5, pz5) = t.reg(RegionKind::GammaBranch, &[f_int()])?;
    t.b.set_region_results(z5, &pz5)?;
    let (r5, pr5) = t.reg(RegionKind::GammaBranch, &[f_int()])?;
    let s5 = t.loop1(r5, 0, n_v, pr5[0], f_int(), |t, ib, _, a| {
        t.pi(ib, PrimOp::Add, &[a, iv])
    })?;
    t.b.set_region_results(r5, &[s5])?;
    let o5 = t.gm(ob, iv_ep, &[acc], &[z5, r5], &[f_int()])?[0];

    let (z6, pz6) = t.reg(RegionKind::GammaBranch, &[f_int()])?;
    t.b.set_region_results(z6, &pz6)?;
    let (r6, pr6) = t.reg(RegionKind::GammaBranch, &[f_int()])?;
    let (_, ao) =
        t.b.emit_apply(r6, ApplyTarget::Direct(hfid), &pr6, &[f_int()], t.sp)?;
    t.b.set_region_results(r6, &ao)?;
    let o6 = t.gm(ob, ep, &[acc], &[z6, r6], &[f_int()])?[0];

    let s45 = t.pi(ob, PrimOp::Add, &[o4, o5])?;
    t.pi(ob, PrimOp::Add, &[s45, o6])
}

fn assert_synthetic_dangling_theta_rejected() {
    let mut syn = ZirModule::new();
    let sym = zed_intern::Interner::new().intern("syn");
    let fr = syn.regions.push(Region {
        kind: RegionKind::Function,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let tn = syn.nodes.push(Node {
        region: fr,
        kind: NodeKind::Theta { body: RegionId(99) },
        inputs: IdSpan::EMPTY,
        outputs: IdSpan::EMPTY,
    });
    syn.node_spans.push(zed_span::Span::synthetic());
    if let Some(reg) = syn.regions.get_mut(fr) {
        reg.nodes.push(tn);
    }
    let _ = syn.funcs.push(zed_zir::FuncDef {
        name: sym,
        body: fr,
        exported: true,
        span: zed_span::Span::synthetic(),
    });
    let syn_ps = plan_loop_nest_par_vec(&syn, &LoopNestOptConfig::default());
    assert!(has_rej(
        &syn_ps,
        ParVecRejectReason::ImpureOrUnsupportedControl
    ));
}

#[test]
fn par_vec_plan_load_param_aliases_avx2_and_scalar_dp() -> Res {
    assert_synthetic_dangling_theta_rejected();

    let mut t = Tb::new();
    let oob_f = EF::typed(ZirType::Atom(Some(t.i.intern("oob"))));
    let (root, pv) = t.entry("dp_lp", &[f_arr_i(), dom_iv(2, 64)])?;
    let pfacts = [dom_iv(0, 64), f_arr_i()];
    let (b1, _) = t.reg(RegionKind::ThetaBody, &pfacts)?;
    let (_, lp_iv) = t.b.emit_load_param(b1, 0, dom_iv(0, 64), t.sp)?;
    let (_, lp_arr) = t.b.emit_load_param(b1, 1, f_arr_i(), t.sp)?;
    let alen = t.pi(b1, PrimOp::ArrayLen, &[lp_arr])?;
    let in_b = t.pb(b1, PrimOp::Lt, &[lp_iv, alen])?;
    let (gf, gfp) = t.reg(RegionKind::GammaBranch, &[f_arr_i(), dom_iv(0, 64)])?;
    let gz = t.ci(gf, 0)?;
    t.b.set_region_results(gf, &[gz])?;
    let _ = gfp;
    let (gt, gtp) = t.reg(RegionKind::GammaBranch, &[f_arr_i(), dom_iv(0, 64)])?;
    let gv = t.pi(gt, PrimOp::ArrayGet, &[gtp[0], gtp[1]])?;
    t.b.set_region_results(gt, &[gv])?;
    let elem_v = t.gm(b1, in_b, &[lp_arr, lp_iv], &[gf, gt], &[f_int()])?[0];
    let set1 = t.pf(b1, PrimOp::ArraySet, &[lp_arr, lp_iv, elem_v], f_arr_i())?;
    t.close_iv(b1, lp_iv, 1, pv[1], &[set1])?;
    let c0 = t.ci(root, 0)?;
    let a1 = t.th(root, b1, &[c0, pv[0]], &pfacts)?[1];

    let a2 = t.loop1(root, 0, pv[1], a1, f_arr_i(), |t, b2, iv, arr| {
        let (eb, _) = t.reg(RegionKind::ElseBody, &[])?;
        let es = t.pf(eb, PrimOp::ArraySet, &[arr, iv, iv], f_arr_i())?;
        t.b.set_region_results(eb, &[es])?;
        let (eh, _) = t.reg(RegionKind::ElseHandler, &[oob_f.clone()])?;
        t.b.set_region_results(eh, &[arr])?;
        t.eh1(b2, eb, "oob", eh, &[], f_arr_i())
    })?;
    t.b.set_region_results(root, &[a2])?;
    let m = t.b.finish();
    validate_module(&m)?;

    let avx_cfg = LoopNestOptConfig {
        target: SimdTargetSpec::avx2(),
        ..LoopNestOptConfig::default()
    };
    let avx_ps = plan_loop_nest_par_vec(&m, &avx_cfg);
    let dp4 = LoopParVecPlan::DataParallel {
        lanes: 4,
        parallel_chunks: 4,
        min_work_quantum: DEFAULT_MIN_WORK_QUANTUM,
    };
    assert_eq!(avx_ps.iter().filter(|e| e.plan == dp4).count(), 2);

    let sc_cfg = LoopNestOptConfig {
        target: SimdTargetSpec::scalar_only(),
        parallel_workers: 1,
        ..LoopNestOptConfig::default()
    };
    let sc_ps = plan_loop_nest_par_vec(&m, &sc_cfg);
    assert!(has_plan(
        &sc_ps,
        LoopParVecPlan::Rejected {
            reason: ParVecRejectReason::ScalarOnlyTarget,
        }
    ));
    Ok(())
}

#[test]
fn par_vec_plan_all_rejection_arms_exhaustive() -> Res {
    let mut t = Tb::new();
    let oob_f = EF::typed(ZirType::Atom(Some(t.i.intern("oob"))));
    let (root, pv) = t.entry("prej", &[f_arr_i(), dom_iv(2, 32), f_bool()])?;
    let z0 = t.ci(root, 0)?;

    let (cb, cp) = t.reg(RegionKind::ThetaBody, &[dom_iv(0, 32)])?;
    t.close_iv(cb, cp[0], 1, pv[1], &[])?;
    let _ = t.th(root, cb, &[z0], &[dom_iv(0, 32)])?;

    let _ = t.loop1(root, 0, pv[1], pv[2], f_bool(), |t, b, _, bv| {
        t.pb(b, PrimOp::Not, &[bv])
    })?;

    let f2 = [dom_iv(0, 32), f_int(), f_int()];
    let (b2, p2) = t.reg(RegionKind::ThetaBody, &f2)?;
    let s2a = t.pi(b2, PrimOp::Add, &[p2[1], p2[0]])?;
    let s2b = t.pi(b2, PrimOp::Add, &[p2[2], p2[0]])?;
    t.close_iv(b2, p2[0], 1, pv[1], &[s2a, s2b])?;
    let _ = t.th(root, b2, &[z0, z0, z0], &f2)?;

    let _ = t.loop1(root, 0, pv[1], z0, f_int(), |t, b, iv, acc| {
        t.pi(b, PrimOp::Mul, &[acc, iv])
    })?;

    let a_cat = t.loop1(root, 0, pv[1], pv[0], f_arr_i(), |t, b, _, arr| {
        t.pf(b, PrimOp::ArrayConcat, &[arr, arr], f_arr_i())
    })?;
    let a_c0 = t.loop1(root, 0, pv[1], a_cat, f_arr_i(), |t, b, iv, arr| {
        let kz = t.ci(b, 0)?;
        t.pf(b, PrimOp::ArraySet, &[arr, kz, iv], f_arr_i())
    })?;
    let a_eh = add_array_else_and_push_rejections(&mut t, root, [a_c0, pv[1]], &oob_f)?;
    let _ = add_unsupported_simd_step_loops(&mut t, root, [z0, pv[1]], &oob_f)?;
    t.b.set_region_results(root, &[a_eh])?;
    let m = t.b.finish();
    validate_module(&m)?;

    let ps_out = plan_loop_nest_par_vec(&m, &LoopNestOptConfig::default());
    let n_dep = ps_out
        .iter()
        .filter(|e| {
            e.plan
                == LoopParVecPlan::Rejected {
                    reason: ParVecRejectReason::CrossIterationDependence,
                }
        })
        .count();
    let n_unsup = ps_out
        .iter()
        .filter(|e| {
            e.plan
                == LoopParVecPlan::Rejected {
                    reason: ParVecRejectReason::UnsupportedSimdStepOp,
                }
        })
        .count();
    assert_eq!((n_dep, n_unsup), (10, 2));
    Ok(())
}

fn add_array_else_and_push_rejections(t: &mut Tb, root: R, av: [V; 2], oob_f: &EF) -> ZRes<V> {
    let [arr0, n_v] = av;
    let z0 = t.ci(root, 0)?;
    let f_sw = [dom_iv(0, 32), f_arr_i(), f_arr_i()];
    let (bsw, psw) = t.reg(RegionKind::ThetaBody, &f_sw)?;
    t.close_iv(bsw, psw[0], 1, n_v, &[psw[2], psw[2]])?;
    let a1 = t.th(root, bsw, &[z0, arr0, arr0], &f_sw)?[1];

    let a2 = t.loop1(root, 0, n_v, a1, f_arr_i(), |t, b, _, arr| {
        let (eb, ebp) = t.reg(RegionKind::ElseBody, &[f_arr_i()])?;
        t.b.set_region_results(eb, &[ebp[0]])?;
        let (eh, ehp) = t.reg(RegionKind::ElseHandler, &[oob_f.clone(), f_arr_i()])?;
        t.b.set_region_results(eh, &[ehp[1]])?;
        t.eh1(b, eb, "oob", eh, &[arr], f_arr_i())
    })?;
    let a3 = t.loop1(root, 0, n_v, a2, f_arr_i(), |t, b, iv, arr| {
        let (eb, ebp) = t.reg(RegionKind::ElseBody, &[f_arr_i()])?;
        let ep = t.pf(eb, PrimOp::ArrayPush, &[ebp[0], iv], f_arr_i())?;
        t.b.set_region_results(eb, &[ep])?;
        let (eh, ehp) = t.reg(RegionKind::ElseHandler, &[oob_f.clone(), f_arr_i()])?;
        t.b.set_region_results(eh, &[ehp[1]])?;
        t.eh1(b, eb, "oob", eh, &[arr], f_arr_i())
    })?;
    t.loop1(root, 0, n_v, a3, f_arr_i(), |t, b, _, arr| {
        let ln = t.pi(b, PrimOp::ArrayLen, &[arr])?;
        t.pf(b, PrimOp::ArrayPush, &[arr, ln], f_arr_i())
    })
}

fn add_unsupported_simd_step_loops(t: &mut Tb, root: R, zv: [V; 2], oob_f: &EF) -> ZRes<V> {
    let [z0, n_v] = zv;
    let _ = t.loop1(root, 0, n_v, z0, f_int(), |t, b, iv, acc| {
        let (g0, _) = t.reg(RegionKind::GammaBranch, &[])?;
        let c1 = t.ci(g0, 1)?;
        t.b.set_region_results(g0, &[c1])?;
        let (g1, _) = t.reg(RegionKind::GammaBranch, &[])?;
        let c2 = t.ci(g1, 2)?;
        t.b.set_region_results(g1, &[c2])?;
        let (g2, _) = t.reg(RegionKind::GammaBranch, &[])?;
        let c3 = t.ci(g2, 3)?;
        t.b.set_region_results(g2, &[c3])?;
        let gv = t.gm(b, iv, &[], &[g0, g1, g2], &[f_int()])?[0];
        t.pi(b, PrimOp::Add, &[acc, gv])
    })?;
    t.loop1(root, 0, n_v, z0, f_int(), |t, b, iv, acc| {
        let (eb, _) = t.reg(RegionKind::ElseBody, &[])?;
        t.b.set_region_results(eb, &[iv])?;
        let (eh, _) = t.reg(RegionKind::ElseHandler, &[oob_f.clone()])?;
        let c3 = t.ci(eh, 3)?;
        let q = t.pi(eh, PrimOp::Div, &[iv, c3])?;
        t.b.set_region_results(eh, &[q])?;
        let ev = t.eh1(b, eb, "oob", eh, &[], f_int())?;
        t.pi(b, PrimOp::Add, &[acc, ev])
    })
}
