//! Targeted coverage top-off tests for `theta_iv_refine`, `theta_iv_eval`,
//! `contify_scc_lower`, and `egraph::zir_bridge::subdag`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::slice::from_ref;

use zed_ds::Id;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::ContifySccKind as K;
use zed_zir::{
    Congruence, ConstVal, DomainSummary, EdgeFact, FuncId, IdSpan, IntInterval, ModuleBuilder,
    NodeId, ParamSpec, PrimOp as P, Purity, RegionId, RegionKind, ValueId, ValueOrigin, ZirError,
    ZirModule, ZirType, validate_module,
};

use crate::contify_scc_analyze::SccPlan;
use crate::contify_scc_lower::{inline_straight_line_body, lower_contify_sccs};
use crate::egraph::zir_bridge::{
    SubdagConfig, collect_nested_regions, extract_pure_subdags_in_region,
};
use crate::theta_iv_eval::{
    I64_MAX_128, eval_prim_interval, extract_asc_step, find_upper_bound, is_nonneg_shrinking,
    update_bound,
};
use crate::theta_iv_refine::refine_theta_iv_domains_validated;
use crate::wave_o8_util::{
    CmpOp, PredConstraint, domain_i128_bounds_of, domain_singleton, run_wave_o8_passes,
    value_i128_interval,
};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn fi() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn fb() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}
fn ci(b: &mut ModuleBuilder, r: RegionId, n: i64) -> Result<ValueId, ZirError> {
    Ok(b.emit_const(r, ConstVal::Int(Int::from(n)), fi(), sp())?.1)
}
fn iv(lo: Option<i128>, hi: Option<i128>) -> EdgeFact {
    let mut f = fi();
    f.domain = Some(DomainSummary::from_interval(IntInterval {
        lo: lo.map(Int::from),
        hi: hi.map(Int::from),
    }));
    f
}
fn push_bad_node(m: &mut ZirModule, r: RegionId) -> Res {
    m.regions.get_mut(r).ok_or("reg")?.nodes.push(NodeId(999));
    Ok(())
}

#[test]
fn theta_iv_refine_defensive_and_branch_topoff() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fc, r_sh, pc) = b.begin_function(it.intern("cs"), from_ref(&p(fi())), false, sp())?;
    b.record_cryptosafe(fc);
    b.set_region_results(r_sh, &pc)?;

    let (fm, root, pm) = b.begin_function(it.intern("main"), &[p(fb()), p(fi())], true, sp())?;
    b.set_entry(fm);
    let huge = Int::from(i128::MAX).add(&Int::from(1));
    let _ = b.emit_const(root, ConstVal::Int(huge), fi(), sp())?;
    let mut imp = fi();
    imp.purity = Purity::Impure;
    let _ = b.emit_const(root, ConstVal::Int(Int::from(1)), imp, sp())?;
    for f in [
        iv(Some(0), None),
        iv(Some(-10), Some(10)),
        iv(Some(5), Some(10)),
    ] {
        let _ = b.emit_const(root, ConstVal::Int(Int::from(5)), f, sp())?;
    }
    let c1 = ci(&mut b, root, 1)?;
    let cneg = ci(&mut b, root, -1)?;
    let cbig = ci(&mut b, root, 2_000_000)?;
    let _ = b.emit_load_param(root, 1, fi(), sp())?;

    let (g_empty, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let fi_v = fi();
    let out1 = from_ref(&fi_v);
    let _ = b.emit_gamma(root, pm[0], &[], &[], out1, sp())?;
    let _ = b.emit_gamma(root, pm[0], &[], from_ref(&g_empty), out1, sp())?;
    let _ = b.emit_gamma(root, pm[0], from_ref(&c1), from_ref(&r_sh), out1, sp())?;
    let _ = b.emit_else_handle(root, r_sh, &[], None, from_ref(&c1), out1, sp())?;
    let _ = b.emit_theta(root, r_sh, from_ref(&c1), out1, sp())?;

    let t_ps: [_; 6] = std::array::from_fn(|_| p(fi()));
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &t_ps)?;
    let (_, ct) = b.emit_const(tb, ConstVal::Bool(true), fb(), sp())?;
    let (_, n0) = b.emit_prim(tb, P::Add, &[tp[0], cneg], fi(), sp())?;
    let (_, n1) = b.emit_prim(tb, P::Add, &[tp[1], cbig], fi(), sp())?;
    let (_, n2) = b.emit_prim(tb, P::Add, &[tp[2], c1], fi(), sp())?;
    let (_, n3) = b.emit_prim(tb, P::Shr, &[tp[3], c1], fi(), sp())?;
    b.set_region_results(tb, &[ct, n0, n1, n2, n3, tp[4]])?;
    let t_out: [_; 4] = std::array::from_fn(|_| fi());
    let _ = b.emit_theta(root, tb, &[c1, c1, c1, cneg, c1], &t_out, sp())?;
    let c_last = ci(&mut b, root, 7)?;
    b.set_region_results(root, from_ref(&c_last))?;

    let mut m = b.finish();
    push_bad_node(&mut m, root)?;
    m.edge_facts.pop();
    let rep = refine_theta_iv_domains_validated(&mut m);
    assert!(rep.thetas_inspected >= 1 && rep.facts_refined >= 3);
    Ok(())
}

#[test]
fn theta_iv_eval_interval_short_circuits() {
    let (mn, mx) = (i128::MIN, i128::MAX);
    let mut b = [
        None,
        Some((1, I64_MAX_128 + 2)),
        Some((mn, mn)),
        Some((mn, -1)),
        Some((mn, 5)),
        Some((mn, 0)),
        Some((-1, 0)),
        Some((0, mx)),
        Some((0, 1)),
        Some((0, 2)),
        Some((2, 2)),
        Some((0, 10)),
        Some((0, 5)),
        Some((-1, 2)),
        Some((0, 32)),
        Some((-5, -2)),
        Some((0, 20)),
    ];
    let v = ValueId;
    assert!(update_bound(&mut b, v(16), (0, 15)) && b[16] == Some((0, 15)));
    for a in [0, 2, 5] {
        assert_eq!(eval_prim_interval(P::Neg, from_ref(&v(a)), &b), None);
    }
    for a in [0, 2, 3, 4] {
        assert_eq!(eval_prim_interval(P::Abs, from_ref(&v(a)), &b), None);
    }
    for (op, a, c) in [
        (P::Mod, 11, 0),
        (P::Mod, 11, 1),
        (P::Add, 0, 11),
        (P::Add, 5, 6),
        (P::Add, 7, 8),
        (P::Sub, 5, 8),
        (P::Sub, 7, 6),
        (P::Mul, 5, 6),
        (P::Mul, 5, 9),
        (P::Mul, 7, 10),
        (P::Mul, 7, 9),
        (P::Div, 11, 12),
        (P::Shr, 11, 13),
        (P::Shl, 11, 13),
        (P::Shl, 11, 14),
        (P::BitOr, 11, 15),
        (P::BitXor, 11, 15),
    ] {
        assert_eq!(eval_prim_interval(op, &[v(a), v(c)], &b), None);
    }
}

#[test]
fn theta_iv_eval_matcher_short_circuits() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (_, r, ps) = b.begin_function(it.intern("m"), &[p(fi()), p(fi())], true, sp())?;
    let (pv, other) = (ps[0], ps[1]);
    let (c0, c1, c10) = (ci(&mut b, r, 0)?, ci(&mut b, r, 1)?, ci(&mut b, r, 10)?);
    let (cneg, c65) = (ci(&mut b, r, -1)?, ci(&mut b, r, 65)?);
    let (cmin, cmax) = (ci(&mut b, r, 0)?, ci(&mut b, r, 0)?);

    let (_, add_lr) = b.emit_prim(r, P::Add, &[pv, c1], fi(), sp())?;
    let (_, add_1in) = b.emit_prim(r, P::Add, from_ref(&pv), fi(), sp())?;
    let (bad_n, add_bad) = b.emit_prim(r, P::Add, &[pv, c1], fi(), sp())?;
    let (_, dang) = b.emit_prim(r, P::Add, &[pv, c1], fi(), sp())?;
    let (_, c_eq) = b.emit_prim(r, P::Eq, &[add_lr, c10], fb(), sp())?;
    let (_, c_lt_o) = b.emit_prim(r, P::Lt, &[other, c10], fb(), sp())?;
    let (_, c_lt_mn) = b.emit_prim(r, P::Lt, &[add_lr, cmin], fb(), sp())?;
    let (_, c_lt_mp) = b.emit_prim(r, P::Lt, &[pv, cmin], fb(), sp())?;
    let (_, c_le_xp) = b.emit_prim(r, P::Le, &[pv, cmax], fb(), sp())?;

    let (_, s_neg) = b.emit_prim(r, P::Shr, &[pv, cneg], fi(), sp())?;
    let (_, s_hi) = b.emit_prim(r, P::Shr, &[pv, c65], fi(), sp())?;
    let (_, s_unk) = b.emit_prim(r, P::Shr, &[pv, other], fi(), sp())?;
    let (_, d_z) = b.emit_prim(r, P::Div, &[pv, c0], fi(), sp())?;
    let (_, sub_n) = b.emit_prim(r, P::Sub, &[pv, cneg], fi(), sp())?;
    let (_, sub) = b.emit_prim(r, P::Sub, &[pv, c1], fi(), sp())?;
    let (_, g_gt) = b.emit_prim(r, P::Gt, &[other, c0], fb(), sp())?;
    let (_, g_lt) = b.emit_prim(r, P::Lt, &[c0, other], fb(), sp())?;
    let (_, g_neg) = b.emit_prim(r, P::Lt, &[cneg, sub], fb(), sp())?;
    b.set_region_results(r, from_ref(&add_lr))?;

    let mut m = b.finish();
    m.nodes.get_mut(bad_n).ok_or("bad_n")?.inputs = IdSpan::new(9999, 2);
    let bad_orig = ValueOrigin::NodeOutput {
        node: NodeId(999),
        index: 0,
    };
    m.values.get_mut(dang).ok_or("dang")?.origin = bad_orig;
    let mut bds = vec![None; m.values.len()];
    for (v, k) in [(c0, 0), (c1, 1), (c10, 10), (cneg, -1), (c65, 65)] {
        bds[v.0 as usize] = Some((k, k));
    }
    bds[cmin.0 as usize] = Some((i128::MIN, i128::MIN));
    bds[cmax.0 as usize] = Some((i128::MAX, i128::MAX));
    for v_bad in [ValueId(999), dang, add_bad, add_1in] {
        assert_eq!(extract_asc_step(&m, pv, v_bad, &bds), None);
    }
    for cond in [c_eq, c_lt_o, c_lt_mn, c_lt_mp, c_le_xp, ValueId(999), dang] {
        assert_eq!(find_upper_bound(&m, cond, pv, add_lr, 1, &bds), None);
    }
    for nv in [s_neg, s_hi, s_unk, d_z, sub_n, sub, dang, ValueId(999)] {
        assert!(!is_nonneg_shrinking(&m, pv, nv, None, &bds));
    }
    for c in [g_gt, g_lt, g_neg, dang] {
        assert!(!is_nonneg_shrinking(&m, pv, sub, Some(c), &bds));
    }
    Ok(())
}

#[test]
fn contify_scc_lower_errors_and_load_param_branches() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (f0, r0, _) = b.begin_function(it.intern("f0"), &[], true, sp())?;
    let c0 = ci(&mut b, r0, 0)?;
    b.set_region_results(r0, from_ref(&c0))?;
    let (f1, r1, _) = b.begin_function(it.intern("f1"), from_ref(&p(fi())), false, sp())?;
    let _ = b.emit_load_param(r1, 5, fi(), sp())?;
    let _ = b.emit_load_param(r1, 0, fi(), sp())?;
    let (lp_no_out, _) = b.emit_load_param(r1, 0, fi(), sp())?;
    let c1 = ci(&mut b, r1, 1)?;
    b.set_region_results(r1, from_ref(&c1))?;
    let (f2, r2, _) = b.begin_function(it.intern("f2"), &[], false, sp())?;
    let c2 = ci(&mut b, r2, 2)?;
    b.set_region_results(r2, from_ref(&c2))?;

    let m = b.finish();
    let (mut m_lp, mut m_reg, mut m_n0, mut m_n2) = (m.clone(), m.clone(), m.clone(), m.clone());
    m_lp.nodes.get_mut(lp_no_out).ok_or("lp")?.outputs = IdSpan::EMPTY;
    m_reg.funcs.get_mut(f0).ok_or("f0")?.body = RegionId(99);
    push_bad_node(&mut m_n0, r0)?;
    push_bad_node(&mut m_n2, r2)?;

    let mut db = ModuleBuilder::new();
    let (_, dr, dp) = db.begin_function(it.intern("dst"), from_ref(&p(fi())), true, sp())?;
    assert!(inline_straight_line_body(&m, &mut db, FuncId(99), dr, &[]).is_err());
    assert!(inline_straight_line_body(&m_reg, &mut db, f0, dr, &[]).is_err());
    assert!(inline_straight_line_body(&m_n0, &mut db, f0, dr, &[]).is_err());
    assert!(inline_straight_line_body(&m_lp, &mut db, f1, dr, &dp)?.is_empty());
    assert!(inline_straight_line_body(&m_lp, &mut db, f1, dr, &[])?.is_empty());
    assert!(inline_straight_line_body(&m, &mut db, f0, RegionId(99), &[]).is_err());

    assert!(lower_contify_sccs(&m, &[]).is_ok());
    assert!(lower_contify_sccs(&m_reg, &[]).is_err());
    assert!(lower_contify_sccs(&m_n0, &[]).is_err());

    let mk = |kind, entry_func, members: Vec<FuncId>| SccPlan {
        kind,
        param_slots: vec![vec![]; members.len()],
        members,
        entry_func,
        shared_slots: vec![],
        result_facts: vec![fi()],
    };
    let bad_f = FuncId(99);
    for (md, plan) in [
        (&m, mk(K::StateMachine, bad_f, vec![bad_f])),
        (&m, mk(K::StateMachine, f0, vec![f0, bad_f])),
        (&m, mk(K::DeterministicChain, bad_f, vec![bad_f])),
        (&m_n0, mk(K::DeterministicChain, f0, vec![f0])),
        (&m, mk(K::DeterministicChain, f0, vec![f0, bad_f])),
        (&m_n2, mk(K::DeterministicChain, f0, vec![f0, f2])),
    ] {
        assert!(lower_contify_sccs(md, from_ref(&plan)).is_err());
    }
    Ok(())
}

#[test]
fn subdag_nested_theta_guards_and_caps_topoff() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let ff64 = EdgeFact::typed(ZirType::F64);
    let (fid, root, ps) =
        b.begin_function(it.intern("sd"), &[p(fi()), p(ff64), p(fb())], true, sp())?;
    b.set_entry(fid);
    let c2 = ci(&mut b, root, 2)?;

    let (tb, tp) = b.create_region(RegionKind::ThetaBody, from_ref(&p(fi())))?;
    let (_, cf) = b.emit_const(tb, ConstVal::Bool(false), fb(), sp())?;
    b.set_region_results(tb, &[cf, tp[0]])?;
    let _ = b.emit_theta(root, tb, from_ref(&ps[0]), from_ref(&fi()), sp())?;
    let (gb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, gt) = b.emit_theta(gb, tb, from_ref(&ps[0]), from_ref(&fi()), sp())?;
    b.set_region_results(gb, &gt)?;
    let _ = b.emit_gamma(root, ps[2], &[], from_ref(&gb), from_ref(&fi()), sp())?;

    let _ = b.emit_prim(root, P::Add, &[ps[0], ps[1]], fi(), sp())?;
    let _ = b.emit_prim(root, P::Neg, &[ps[0], ps[0]], fi(), sp())?;
    for op in [P::Div, P::Mod, P::Shr, P::Shl, P::Pow] {
        let _ = b.emit_prim(root, op, &[ps[0], c2], fi(), sp())?;
    }
    let (_, p1) = b.emit_prim(root, P::Add, &[c2, c2], fi(), sp())?;
    let (_, p2) = b.emit_prim(root, P::Add, &[c2, p1], fi(), sp())?;
    let (_, q1) = b.emit_prim(root, P::Add, &[ps[0], c2], fi(), sp())?;
    let (_, q2) = b.emit_prim(root, P::Add, &[q1, c2], fi(), sp())?;
    let (_, q3) = b.emit_prim(root, P::Add, &[q2, ps[0]], fi(), sp())?;
    b.set_region_results(root, &[p2, q3])?;

    let mut m = b.finish();
    push_bad_node(&mut m, root)?;
    let (d, r99) = (SubdagConfig::default(), RegionId(99));
    assert!(collect_nested_regions(&m, root, 0).is_empty());
    assert_eq!(collect_nested_regions(&m, root, 1), [root]);
    assert_eq!(collect_nested_regions(&m, r99, 4), [r99]);
    assert_eq!(collect_nested_regions(&m, root, 8), [root, tb, gb]);
    assert!(extract_pure_subdags_in_region(&m, r99, d).is_empty());
    let cap1 = SubdagConfig {
        max_subdags_per_region: 1,
        ..d
    };
    assert_eq!(extract_pure_subdags_in_region(&m, root, cap1).len(), 1);
    let tiny = SubdagConfig {
        max_subdag_nodes: 2,
        min_prim_ops: 1,
        ..d
    };
    assert!(!extract_pure_subdags_in_region(&m, root, tiny).is_empty());
    assert!(extract_pure_subdags_in_region(&m, root, d).len() >= 2);
    Ok(())
}

#[test]
fn wave_o8_cmp_op_and_domain_edge_cases() -> Res {
    use CmpOp as C;
    use PredConstraint as PC;
    let table = [
        (P::Eq, C::Eq, C::Ne, C::Eq, PC::Eq(5)),
        (P::Ne, C::Ne, C::Eq, C::Ne, PC::Ne(5)),
        (P::Lt, C::Lt, C::Ge, C::Gt, PC::Le(4)),
        (P::Le, C::Le, C::Gt, C::Ge, PC::Le(5)),
        (P::Gt, C::Gt, C::Le, C::Lt, PC::Ge(6)),
        (P::Ge, C::Ge, C::Lt, C::Le, PC::Ge(5)),
    ];
    for (prim, op, neg, flp, cst) in table {
        assert_eq!(C::from_prim(prim), Some(op));
        assert_eq!(op.negate(), neg);
        assert_eq!(op.flip(), flp);
        assert_eq!(op.to_const_constraint(5), Some(cst));
    }
    assert_eq!(C::from_prim(P::Add), None);
    assert_eq!(C::Gt.to_const_constraint(i128::MAX), None);
    assert_eq!(C::Lt.to_const_constraint(i128::MIN), None);

    let non_unit_cong = DomainSummary {
        congruence: Congruence::new(Int::from(1), Int::from(4)),
        finite_set: Some(vec![Int::from(1), Int::from(5)]),
        interval: Some(IntInterval::closed(Int::from(5), Int::from(5))),
        is_bottom: false,
    };
    assert_eq!(domain_singleton(&non_unit_cong), Some(5));
    let ropen = DomainSummary {
        interval: Some(IntInterval {
            lo: Some(Int::from(1)),
            hi: None,
        }),
        ..Default::default()
    };
    assert_eq!(domain_singleton(&ropen), None);

    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let (fid, root, pv) =
        b.begin_function(it.intern("dom_edges"), &[p(fi()), p(arr_f)], true, sp())?;
    b.set_entry(fid);
    let (_, alen) = b.emit_prim(
        root,
        P::ArrayLen,
        from_ref(&pv[1]),
        iv(Some(3), Some(3)),
        sp(),
    )?;
    b.set_region_results(root, from_ref(&alen))?;
    let mut m = b.finish();
    assert_eq!(domain_i128_bounds_of(&m, pv[0]), None);
    assert_eq!(value_i128_interval(&m, pv[0], &[]), None);
    assert_eq!(value_i128_interval(&m, alen, &[]), Some((Some(3), Some(3))));
    if let Some(ef) = m.edge_facts.get_mut(pv[0].index()) {
        ef.domain = Some(DomainSummary::default());
    }
    assert_eq!(value_i128_interval(&m, pv[0], &[]), None);
    if let Some(ef) = m.edge_facts.get_mut(pv[0].index()) {
        ef.domain = Some(DomainSummary {
            interval: Some(IntInterval {
                lo: Some(Int::from(9)),
                hi: Some(Int::from(2)),
            }),
            ..Default::default()
        });
    }
    assert_eq!(domain_i128_bounds_of(&m, pv[0]), None);
    Ok(())
}

#[test]
fn wave_o8_run_passes_integrates_iv_gamma_and_licm() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let f15 = iv(Some(1), Some(5));
    let (fid, root, pv) =
        b.begin_function(it.intern("run_all"), from_ref(&p(f15.clone())), true, sp())?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(
        root,
        ConstVal::Int(Int::from(0)),
        iv(Some(0), Some(0)),
        sp(),
    )?;
    let (_, c2) = b.emit_const(
        root,
        ConstVal::Int(Int::from(2)),
        iv(Some(2), Some(2)),
        sp(),
    )?;
    let (tb, tbp) = b.create_region(RegionKind::ThetaBody, &[p(fi()), p(f15.clone())])?;
    let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::from(1)), iv(Some(1), Some(1)), sp())?;
    let (_, inv) = b.emit_prim(tb, P::Add, &[tbp[1], c1], fi(), sp())?;
    let (_, nxt) = b.emit_prim(tb, P::Add, &[tbp[0], c1], fi(), sp())?;
    let (_, cnd) = b.emit_prim(tb, P::Lt, &[nxt, inv], fb(), sp())?;
    b.set_region_results(tb, &[cnd, nxt, tbp[1]])?;
    let (_, tout) = b.emit_theta(root, tb, &[c0, pv[0]], &[fi(), f15.clone()], sp())?;
    let (_, eq2) = b.emit_prim(root, P::Eq, &[pv[0], c2], fb(), sp())?;
    let (g0, gp0) = b.create_region(RegionKind::GammaBranch, from_ref(&p(f15.clone())))?;
    b.set_region_results(g0, from_ref(&gp0[0]))?;
    let (g1, gp1) = b.create_region(RegionKind::GammaBranch, from_ref(&p(f15)))?;
    b.set_region_results(g1, from_ref(&gp1[0]))?;
    let (_, gout) = b.emit_gamma(
        root,
        eq2,
        from_ref(&pv[0]),
        &[g0, g1],
        from_ref(&fi()),
        sp(),
    )?;
    let (_, sum) = b.emit_prim(root, P::Add, &[tout[0], gout[0]], fi(), sp())?;
    b.set_region_results(root, from_ref(&sum))?;
    let mut m = b.finish();
    let (gr, tl) = run_wave_o8_passes(&mut m);
    assert!(gr.facts_refined >= 2 && tl.nodes_hoisted >= 1);
    validate_module(&m)?;
    Ok(())
}

#[test]
fn rec_fuse_analyze_rec_trmc_missing_fwd_param() -> Result<(), Box<dyn std::error::Error>> {
    use crate::rec_fuse::{analyze::AnalyzeIdx, analyze_rec::detect_trmc_list};
    use zed_intern::SymId;
    use zed_zir::{
        ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType,
    };
    let (fi, fb, fa, sp) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
        EdgeFact::typed(ZirType::Atom(Some(SymId(9)))),
        zed_span::Span::synthetic(),
    );
    let mut b = ModuleBuilder::new();
    let (f0, r0, p0) = b.begin_function(SymId(20), &[ParamSpec::new(fi.clone())], true, sp)?;
    let (_, n0) = b.emit_const(r0, ConstVal::Atom(SymId(9)), fa.clone(), sp)?;
    let (_, eq0) = b.emit_prim(r0, PrimOp::Eq, &[p0[0], n0], fb, sp)?;
    let (_, d0) = b.emit_const(r0, ConstVal::Int(zed_num::Int::from(7)), fi.clone(), sp)?;
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi.clone())])?;
    let (_, b0n) = b.emit_const(b0, ConstVal::Atom(SymId(9)), fa, sp)?;
    b.set_region_results(b0, &[b0n])?;
    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fi.clone())])?;
    let fs = std::slice::from_ref(&fi);
    let (_, rc0) = b.emit_apply(b1, ApplyTarget::Direct(f0), &[p0[0]], fs, sp)?;
    let (_, t0) = b.emit_prim(b1, PrimOp::TupleMake, &[p0[0], rc0[0]], fi.clone(), sp)?;
    b.set_region_results(b1, &[t0])?;
    let (_, g0) = b.emit_gamma(r0, eq0, &[d0], &[b1, b0], &[fi], sp)?;
    b.set_region_results(r0, &[g0[0]])?;
    let m = b.finish();
    assert!(detect_trmc_list(&m, &AnalyzeIdx::build(&m)?, f0).is_some());
    Ok(())
}
