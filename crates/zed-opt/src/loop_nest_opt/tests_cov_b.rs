//! Exhaustive unit coverage for `nested_licm` and `par_vec_plan` (`Wave O23`).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_zir::{
    ApplyTarget, FuncId, IdSpan, Node, NodeId, NodeKind, PrimOp, RegionId, RegionKind, ZirModule,
    ZirType, validate_module,
};

use crate::laws::OptLevel;
use crate::vectorize::SimdTargetSpec;

use super::tests::{
    EF, R, Res, Tb, V, ZRes, dom_iv, f_arr_i, f_bool, f_int, has_plan, has_rej, ps,
};
use super::{
    DEFAULT_MIN_WORK_QUANTUM, LoopNestOptConfig, LoopNestOptReport, LoopParVecPlan,
    ParVecRejectReason, hoist_nested_invariant_reductions, optimize_loop_nests,
    plan_loop_nest_par_vec,
};

struct Al<'a>(&'a mut Tb, R, V);

impl Al<'_> {
    fn lp(&mut self, a: V, f: impl FnOnce(&mut Tb, R, V, V) -> ZRes<V>) -> ZRes<V> {
        self.0.loop1(self.1, 0, self.2, a, f_arr_i(), f)
    }
}

fn sum_ints(t: &mut Tb, r: R, first: V, rest: &[V]) -> ZRes<V> {
    rest.iter()
        .try_fold(first, |a, &v| t.pi(r, PrimOp::Add, &[a, v]))
}

fn reg_res(t: &mut Tb, k: RegionKind, fs: &[EF], res: &[V]) -> ZRes<R> {
    let (r, _) = t.reg(k, fs)?;
    t.b.set_region_results(r, res)?;
    Ok(r)
}

fn sum_j_loop(t: &mut Tb, par: R, lim: V, init: V) -> ZRes<V> {
    t.loop1(par, 0, lim, init, f_int(), |t, b, j, a| {
        t.pi(b, PrimOp::Add, &[a, j])
    })
}

fn add_iv_loop(t: &mut Tb, par: R, lim: V, init: V, rhs: V) -> ZRes<V> {
    t.loop1(par, 0, lim, init, f_int(), |t, b, _, a| {
        t.pi(b, PrimOp::Add, &[a, rhs])
    })
}

fn wgm<F: FnOnce(&mut Tb, R, V) -> ZRes<V>>(t: &mut Tb, ob: R, ep: V, a: V, f: F) -> ZRes<V> {
    let (bz, pz) = t.reg(RegionKind::GammaBranch, &[f_int()])?;
    t.b.set_region_results(bz, &pz)?;
    let (br, pr) = t.reg(RegionKind::GammaBranch, &[f_int()])?;
    let rv = f(t, br, pr[0])?;
    t.b.set_region_results(br, &[rv])?;
    Ok(t.gm(ob, ep, &[a], &[bz, br], &[f_int()])?[0])
}

fn eh_arr<F: FnOnce(&mut Tb, R) -> ZRes<V>>(t: &mut Tb, par: R, oob: &EF, fb: V, f: F) -> ZRes<V> {
    let (eb, _) = t.reg(RegionKind::ElseBody, &[])?;
    let es = f(t, eb)?;
    t.b.set_region_results(eb, &[es])?;
    let eh = reg_res(t, RegionKind::ElseHandler, std::slice::from_ref(oob), &[fb])?;
    t.eh1(par, eb, "oob", eh, &[], f_arr_i())
}

fn ep_arr(t: &mut Tb, r: R, op: PrimOp, ins: &[V], nid: &mut NodeId) -> ZRes<V> {
    let (n, v) = t.b.emit_prim(r, op, ins, f_arr_i(), t.sp)?;
    *nid = n;
    Ok(v)
}

#[test]
fn nested_licm_false_branch_guard_1out_while_and_api() -> Res {
    let mut bad = ZirModule::new();
    bad.entry = Some(FuncId(88));
    assert!(hoist_nested_invariant_reductions(&mut bad, false).is_err());
    let mut t1 = Tb::new();
    let (r1, p1) = t1.entry("api_h", &[dom_iv(1, 32)])?;
    let z0 = t1.ci(r1, 0)?;
    let out1 = t1.loop1(r1, 0, p1[0], z0, f_int(), |t, ob, _, a| {
        sum_j_loop(t, ob, p1[0], a)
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
        sum_ints(t, ob, s_false, &[s_notrap, s_w1])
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
    let (br_step, _) = t.reg(RegionKind::GammaBranch, &[f_int()])?;
    let (_, lp_u) = t.b.emit_load_param(br_step, 0, f_int(), t.sp)?;
    let s_div = t.loop1(br_step, 0, n_v, acc, f_int(), |t, ib, j, a| {
        let q = t.pi(ib, PrimOp::Div, &[j, lp_u])?;
        t.pi(ib, PrimOp::Add, &[a, q])
    })?;
    t.b.set_region_results(br_step, &[s_div])?;
    let br_exit = reg_res(t, RegionKind::GammaBranch, &[f_int()], &[acc])?;
    Ok(t.gm(ob, ge_p, &[u_v], &[br_step, br_exit], &[f_int()])?[0])
}

fn build_true_guarded_add_loop(t: &mut Tb, ob: R, iv: V, acc: V, n_v: V) -> ZRes<V> {
    let lt_p = t.pb(ob, PrimOp::Lt, &[iv, n_v])?;
    let br_exit = reg_res(t, RegionKind::GammaBranch, &[], &[acc])?;
    let (br_step, _) = t.reg(RegionKind::GammaBranch, &[])?;
    let s_add = sum_j_loop(t, br_step, n_v, acc)?;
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
    let s_w = sum_j_loop(t, br, n_v, lp_acc)?;
    t.b.set_region_results(br, &[s_w])?;
    t.b.emit_return(br, &[s_w], t.sp)?;
    Ok(t.gm(ob, ep, &[acc], &[bz, br], &[f_int()])?[0])
}

#[test]
fn nested_licm_while_and_guarded_refusal_paths() -> Res {
    let mut t = Tb::new();
    let fn_nm = t.i.intern("imp_h");
    let (hfid, hr, hpv) = t.b.begin_function(fn_nm, &[ps(f_int())], false, t.sp)?;
    t.b.set_region_results(hr, &hpv)?;
    let (root, pv) = t.entry("nref", &[dom_iv(1, 32), f_arr_i()])?;
    let rz = t.ci(root, 0)?;
    let out = t.loop1(root, 0, pv[0], rz, f_int(), |t, ob, iv, acc| {
        let cz = t.ci(ob, 0)?;
        let ep = t.pb(ob, PrimOp::Lt, &[cz, pv[0]])?;
        let gb = RegionKind::GammaBranch;
        let br3 = [
            reg_res(t, gb, &[], &[acc])?,
            reg_res(t, gb, &[], &[acc])?,
            reg_res(t, gb, &[], &[acc])?,
        ];
        let o1 = t.gm(ob, iv, &[], &br3, &[f_int()])?[0];
        let ai = t.pi(ob, PrimOp::ArrayGet, &[pv[1], iv])?;
        let bad_sel = t.pb(ob, PrimOp::Eq, &[ai, cz])?;
        let o2 = wgm(t, ob, bad_sel, acc, |t, r2, p2| {
            let extra = t.pi(r2, PrimOp::Add, &[p2, p2])?;
            sum_j_loop(t, r2, pv[0], extra)
        })?;
        let o3 = wgm(t, ob, ep, acc, |_, _, p3| Ok(p3))?;
        let o4 = add_while_refusal_gammas(t, ob, hfid, [iv, acc, pv[0], ep])?;
        let o5 = add_more_licm_refusals(t, ob, hfid, [iv, acc, pv[0], ep])?;
        sum_ints(t, ob, o1, &[o2, o3, o4, o5])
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
    let o4 = wgm(t, ob, ep, acc, |t, r, _| {
        let z = t.ci(r, 0)?;
        add_iv_loop(t, r, n_v, z, iv)
    })?;
    let iv_ep = t.pb(ob, PrimOp::Lt, &[iv, n_v])?;
    let o5 = wgm(t, ob, iv_ep, acc, |t, r, p| add_iv_loop(t, r, n_v, p, iv))?;
    let o6 = wgm(t, ob, ep, acc, |t, r, p| {
        let (_, ao) =
            t.b.emit_apply(r, ApplyTarget::Direct(hfid), &[p], &[f_int()], t.sp)?;
        Ok(ao[0])
    })?;
    let u1 = wgm(t, ob, ep, acc, |t, r, p| {
        let a = add_iv_loop(t, r, n_v, p, iv)?;
        add_iv_loop(t, r, n_v, a, iv)
    })?;
    let u2 = wgm(t, ob, ep, acc, |t, r, p| {
        let _ = add_iv_loop(t, r, n_v, p, iv)?;
        Ok(p)
    })?;
    let u3 = wgm(t, ob, ep, acc, |t, r, p| {
        t.loop1(r, 0, n_v, p, f_int(), |t, b, j, s| {
            t.pi(b, PrimOp::Mul, &[s, j])
        })
    })?;
    let u4 = wgm(t, ob, ep, acc, |t, r, p| add_iv_loop(t, r, n_v, p, iv))?;
    sum_ints(t, ob, o4, &[o5, o6, u1, u2, u3, u4])
}

fn add_more_licm_refusals(t: &mut Tb, ob: R, hfid: FuncId, vs: [V; 4]) -> ZRes<V> {
    let [iv, acc, n_v, ep] = vs;
    let (fi, gb) = ([f_int(), f_int()], RegionKind::GammaBranch);
    let tgt = ApplyTarget::Direct(hfid);
    let _ = sum_j_loop(t, ob, n_v, acc)?;
    let (ib0, ip0) = t.reg(RegionKind::ThetaBody, &fi)?;
    let s0 = t.pi(ib0, PrimOp::Add, &[ip0[1], ip0[0]])?;
    t.close_iv(ib0, ip0[0], 1, n_v, &[s0])?;
    let d1 = t.th(ob, ib0, &[iv, acc], &fi)?[1];
    let za = reg_res(t, gb, &[], &[acc, n_v])?;
    let ra = reg_res(t, gb, &[], &[n_v, acc])?;
    let ga = t.gm(ob, ep, &[], &[za, ra], &fi)?;
    let w1 = t.pi(ob, PrimOp::Add, &[ga[0], ga[1]])?;
    let (zb, _) = t.reg(gb, &[])?;
    let (_, ao) = t.b.emit_apply(zb, tgt, &[acc], &[f_int()], t.sp)?;
    t.b.set_region_results(zb, &ao)?;
    let rb = reg_res(t, gb, &[], &[acc])?;
    let w2 = t.gm(ob, ep, &[], &[zb, rb], &[f_int()])?[0];
    let w3 = wgm(t, ob, ep, acc, |t, r, p| {
        let (ib, ip) = t.reg(RegionKind::ThetaBody, &fi)?;
        let s = t.pi(ib, PrimOp::Add, &[ip[1], iv])?;
        t.close_iv(ib, ip[0], 1, n_v, &[s])?;
        Ok(t.th(r, ib, &[p, p], &fi)?[1])
    })?;
    let (zg, pzg) = t.reg(gb, &fi)?;
    t.b.set_region_results(zg, &[pzg[0]])?;
    let (rg, prg) = t.reg(gb, &fi)?;
    let (ibg, ipg) = t.reg(RegionKind::ThetaBody, &fi)?;
    let sg = t.pi(ibg, PrimOp::Add, &[ipg[1], ipg[0]])?;
    t.close_iv(ibg, ipg[0], 1, n_v, &[sg])?;
    let thg = t.th(rg, ibg, &[prg[1], prg[0]], &fi)?[1];
    t.b.set_region_results(rg, &[thg])?;
    let w4 = t.gm(ob, ep, &[acc, iv], &[zg, rg], &[f_int()])?[0];
    sum_ints(t, ob, d1, &[w1, w2, w3, w4])
}

fn assert_synthetic_dangling_theta_rejected() -> Res {
    let mut t = Tb::new();
    let (cf, cr, _) = t.b.begin_function(t.i.intern("cf"), &[], true, t.sp)?;
    t.b.record_cryptosafe(cf);
    let (ob, _) = t.reg(RegionKind::ThetaBody, &[])?;
    let (fr, _) = t.entry("syn", &[])?;
    let (mut syn, e) = (t.b.finish(), IdSpan::EMPTY);
    syn.region_pool.extend_from_slice(&[cr, cr]);
    let mut pn = |r, k| {
        syn.node_spans.push(t.sp);
        syn.nodes.push(Node {
            region: r,
            kind: k,
            inputs: e,
            outputs: e,
        })
    };
    let mk_t = |body| NodeKind::Theta { body };
    let mk_g = |s| {
        let branches = IdSpan::new(s, 2);
        NodeKind::Gamma { branches }
    };
    let t0 = pn(fr, mk_t(RegionId(99)));
    let (t1, t2) = (pn(fr, mk_t(cr)), pn(fr, mk_t(ob)));
    let n_ob = [NodeId(99), pn(ob, mk_g(99)), pn(ob, mk_g(0))];
    if let Some(r) = syn.regions.get_mut(fr) {
        r.nodes.extend_from_slice(&[NodeId(99), t0, t1, t2]);
    }
    if let Some(r) = syn.regions.get_mut(ob) {
        r.nodes.extend_from_slice(&n_ob);
    }
    let (cfg, mut rep) = (LoopNestOptConfig::default(), LoopNestOptReport::default());
    super::nested_licm::hoist_nested_in_place(&mut syn, &cfg, &mut rep);
    assert_eq!(rep.nested_reductions_hoisted, 0);
    let syn_ps = plan_loop_nest_par_vec(&syn, &cfg);
    let r_ctl = ParVecRejectReason::ImpureOrUnsupportedControl;
    assert!(has_rej(&syn_ps, r_ctl) && has_rej(&syn_ps, ParVecRejectReason::CryptosafeRegion));
    Ok(())
}

#[test]
fn par_vec_plan_load_param_aliases_avx2_and_scalar_dp() -> Res {
    assert_synthetic_dangling_theta_rejected()?;
    let mut t = Tb::new();
    let oob_f = EF::typed(ZirType::Atom(Some(t.i.intern("oob"))));
    let (root, pv) = t.entry("dp_lp", &[f_arr_i(), dom_iv(2, 64)])?;
    let pfacts = [dom_iv(0, 64), f_arr_i()];
    let (b1, _) = t.reg(RegionKind::ThetaBody, &pfacts)?;
    let (_, lp_iv) = t.b.emit_load_param(b1, 0, dom_iv(0, 64), t.sp)?;
    let (_, lp_arr) = t.b.emit_load_param(b1, 1, f_arr_i(), t.sp)?;
    let alen = t.pi(b1, PrimOp::ArrayLen, &[lp_arr])?;
    let in_b = t.pb(b1, PrimOp::Lt, &[lp_iv, alen])?;
    let (gf, _) = t.reg(RegionKind::GammaBranch, &[f_arr_i(), dom_iv(0, 64)])?;
    let gz = t.ci(gf, 0)?;
    t.b.set_region_results(gf, &[gz])?;
    let (gt, gtp) = t.reg(RegionKind::GammaBranch, &[f_arr_i(), dom_iv(0, 64)])?;
    let sp = t.sp;
    let (gnid, gv) =
        t.b.emit_prim(gt, PrimOp::ArrayGet, &[gtp[0], gtp[1]], f_int(), sp)?;
    t.b.set_region_results(gt, &[gv])?;
    let elem_v = t.gm(b1, in_b, &[lp_arr, lp_iv], &[gf, gt], &[f_int()])?[0];
    let set1 = t.pf(b1, PrimOp::ArraySet, &[lp_arr, lp_iv, elem_v], f_arr_i())?;
    t.close_iv(b1, lp_iv, 1, pv[1], &[set1])?;
    let r_b1 = t.b.module().regions.get(b1);
    let b1_res = r_b1.map_or_else(Vec::new, |r| r.results.clone());
    t.b.emit_return(b1, &b1_res, sp)?;
    let c0 = t.ci(root, 0)?;
    let a1 = t.th(root, b1, &[c0, pv[0]], &pfacts)?[1];
    let a2 = Al(&mut t, root, pv[1]).lp(a1, |t, b2, i, a| {
        eh_arr(t, b2, &oob_f, a, |t, eb| {
            t.pf(eb, PrimOp::ArraySet, &[a, i, i], f_arr_i())
        })
    })?;
    t.b.set_region_results(root, &[a2])?;
    let mut m = t.b.finish();
    validate_module(&m)?;
    verify_dp_configs_and_get_guards(&mut m, gnid);
    Ok(())
}

fn verify_dp_configs_and_get_guards(m: &mut ZirModule, gnid: NodeId) {
    let mut cfg = LoopNestOptConfig {
        target: SimdTargetSpec::avx2(),
        ..LoopNestOptConfig::default()
    };
    let dp4 = LoopParVecPlan::DataParallel {
        lanes: 4,
        parallel_chunks: 4,
        min_work_quantum: DEFAULT_MIN_WORK_QUANTUM,
    };
    let ps4 = plan_loop_nest_par_vec(m, &cfg);
    assert_eq!(ps4.iter().filter(|e| e.plan == dp4).count(), 2);
    cfg.target = SimdTargetSpec::scalar_only();
    cfg.min_work_quantum = 0;
    let dpm = LoopParVecPlan::DataParallel {
        lanes: 1,
        parallel_chunks: 4,
        min_work_quantum: 1,
    };
    assert!(has_plan(&plan_loop_nest_par_vec(m, &cfg), dpm));
    cfg.parallel_workers = 1;
    let ps1 = plan_loop_nest_par_vec(m, &cfg);
    assert!(has_rej(&ps1, ParVecRejectReason::ScalarOnlyTarget));
    cfg.target = SimdTargetSpec::avx2();
    cfg.parallel_workers = 4;
    let st = m.nodes.get(gnid).map_or(0, |n| n.inputs.start as usize);
    m.value_pool.swap(st, st + 1);
    let dep = ParVecRejectReason::CrossIterationDependence;
    assert!(has_rej(&plan_loop_nest_par_vec(m, &cfg), dep));
    m.value_pool.swap(st, st + 1);
    if let Some(nd) = m.nodes.get_mut(gnid) {
        nd.inputs.len = 1;
    }
    assert!(has_rej(&plan_loop_nest_par_vec(m, &cfg), dep));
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
    let _ = t.loop1(root, 0, pv[1], z0, f_int(), |t, b, i, a| {
        t.pi(b, PrimOp::Mul, &[a, i])
    })?;
    let a_cat = Al(&mut t, root, pv[1]).lp(pv[0], |t, b, _, a| {
        t.pf(b, PrimOp::ArrayConcat, &[a, a], f_arr_i())
    })?;
    let a_c0 = Al(&mut t, root, pv[1]).lp(a_cat, |t, b, iv, a| {
        let kz = t.ci(b, 0)?;
        t.pf(b, PrimOp::ArraySet, &[a, kz, iv], f_arr_i())
    })?;
    let _ = add_unsupported_simd_step_loops(&mut t, root, [z0, pv[1]], &oob_f)?;
    let (a_more, bad_nids, acc_bp) = add_array_rejections(&mut t, root, [a_c0, pv[1]], &oob_f)?;
    t.b.set_region_results(root, &[a_more])?;
    let mut m = t.b.finish();
    validate_module(&m)?;

    let cfg = LoopNestOptConfig::default();
    let ps_out = plan_loop_nest_par_vec(&m, &cfg);
    let cnt = |ps: &[super::ThetaLoopPlanEntry], reason| {
        let r = LoopParVecPlan::Rejected { reason };
        ps.iter().filter(|e| e.plan == r).count()
    };
    let dep = ParVecRejectReason::CrossIterationDependence;
    let unsup = ParVecRejectReason::UnsupportedSimdStepOp;
    assert_eq!((cnt(&ps_out, dep), cnt(&ps_out, unsup)), (16, 2));
    let sr = LoopParVecPlan::SimdReduction {
        lanes: 2,
        has_wrap_rem: false,
        parallel_chunks: 4,
    };
    assert!(has_plan(&ps_out, sr));
    for nid in bad_nids {
        if let Some(nd) = m.nodes.get_mut(nid) {
            nd.inputs = IdSpan::EMPTY;
        }
    }
    m.edge_facts.truncate(acc_bp.index());
    assert_eq!(cnt(&plan_loop_nest_par_vec(&m, &cfg), dep), 17);
    Ok(())
}

fn add_array_rejections(t: &mut Tb, root: R, av: [V; 2], oob: &EF) -> ZRes<(V, [NodeId; 3], V)> {
    let ([a0, n_v], set, push) = (av, PrimOp::ArraySet, PrimOp::ArrayPush);
    let z0 = t.ci(root, 0)?;
    let ext_arr = t.pf(root, PrimOp::ArrayConcat, &[a0, a0], f_arr_i())?;
    let f_sw = [dom_iv(0, 32), f_arr_i(), f_arr_i()];
    let (bsw, psw) = t.reg(RegionKind::ThetaBody, &f_sw)?;
    t.close_iv(bsw, psw[0], 1, n_v, &[psw[2], psw[2]])?;
    let a1 = t.th(root, bsw, &[z0, a0, a0], &f_sw)?[1];
    let mut al = Al(t, root, n_v);
    let a2 = al.lp(a1, |t, b, _, a| eh_arr(t, b, oob, a, |_, _| Ok(a)))?;
    let a3 = al.lp(a2, |t, b, i, a| {
        eh_arr(t, b, oob, a, |t, e| t.pf(e, push, &[a, i], f_arr_i()))
    })?;
    let a4 = al.lp(a3, |t, b, _, a| {
        let ln = t.pi(b, PrimOp::ArrayLen, &[a])?;
        t.pf(b, push, &[a, ln], f_arr_i())
    })?;
    let (mut ns, mut np, mut ne) = (NodeId(0), NodeId(0), NodeId(0));
    let d1 = al.lp(a4, |_, _, _, _| Ok(ext_arr))?;
    let d2 = al.lp(d1, |t, b, i, _| ep_arr(t, b, set, &[a0, i, i], &mut ns))?;
    let d3 = al.lp(d2, |t, b, i, _| ep_arr(t, b, push, &[a0, i], &mut np))?;
    let d4 = al.lp(d3, |t, b, i, a| {
        eh_arr(t, b, oob, a, |t, e| ep_arr(t, e, set, &[a0, i, i], &mut ne))
    })?;
    let d5 = al.lp(d4, |t, b, i, a| {
        eh_arr(t, b, oob, a, |t, e| {
            let kz = t.ci(e, 0)?;
            t.pf(e, set, &[a, kz, i], f_arr_i())
        })
    })?;
    let d6 = al.lp(d5, |t, b, i, a| {
        let gv = t.pi(b, PrimOp::ArrayGet, &[a, i])?;
        t.pf(b, push, &[a, gv], f_arr_i())
    })?;
    let ft = [dom_iv(0, 32), f_int(), f_int()];
    let (bt, pt) = t.reg(RegionKind::ThetaBody, &ft)?;
    let (st, kt) = (t.pi(bt, PrimOp::Add, &[pt[1], pt[0]])?, t.ci(bt, 0)?);
    t.close_iv(bt, pt[0], 1, n_v, &[st, kt])?;
    let _ = t.th(root, bt, &[z0, z0, z0], &ft)?;
    Ok((d6, [ns, np, ne], pt[1]))
}

fn add_unsupported_simd_step_loops(t: &mut Tb, root: R, zv: [V; 2], oob_f: &EF) -> ZRes<V> {
    let [z0, n_v] = zv;
    let _ = t.loop1(root, 0, n_v, z0, f_int(), |t, b, iv, acc| {
        let (c1, c2, c3) = (t.ci(b, 1)?, t.ci(b, 2)?, t.ci(b, 3)?);
        let gb = RegionKind::GammaBranch;
        let br3 = [
            reg_res(t, gb, &[], &[c1])?,
            reg_res(t, gb, &[], &[c2])?,
            reg_res(t, gb, &[], &[c3])?,
        ];
        let gv = t.gm(b, iv, &[], &br3, &[f_int()])?[0];
        t.pi(b, PrimOp::Add, &[acc, gv])
    })?;
    t.loop1(root, 0, n_v, z0, f_int(), |t, b, iv, acc| {
        let eb = reg_res(t, RegionKind::ElseBody, &[], &[iv])?;
        let (eh, _) = t.reg(RegionKind::ElseHandler, std::slice::from_ref(oob_f))?;
        let c3 = t.ci(eh, 3)?;
        let q = t.pi(eh, PrimOp::Div, &[iv, c3])?;
        t.b.set_region_results(eh, &[q])?;
        let ev = t.eh1(b, eb, "oob", eh, &[], f_int())?;
        t.pi(b, PrimOp::Add, &[acc, ev])
    })
}
