use super::*;

#[test]
fn cov_analyze_loop_and_prune_closure() -> Result<(), ZirError> {
    use super::super::super::FuseConfig;
    use super::super::super::analyze::LoopRole;
    use super::super::super::analyze_loop::{extract_theta_fold_plans, match_source_read};
    use crate::fold_plan::Determinism;

    let mut intr = Interner::new();
    let (sp, ff, bf) = (
        Span::synthetic(),
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    use super::super::super::analyze::ModuleFuseView;
    use crate::fold_plan::{FoldPlan, MonoidOp, PolicyRequest, classify_monoid};
    use crate::fold_plan_zir::{carrier_of, loop_policy};
    let mut cfg = FuseConfig::default();
    let spec = classify_monoid(MonoidOp::Add, carrier_of(&ZirType::F64).unwrap()).unwrap();
    let fp = FoldPlan::from_spec(
        spec,
        PolicyRequest::Explicit(loop_policy(&spec, Determinism::Nondeterministic)),
        Determinism::Nondeterministic,
    )
    .unwrap();
    let role = LoopRole::Merger {
        fold_plans: vec![fp],
    };
    assert!(!role.is_order_independent(2, &cfg));
    cfg.determinism = Determinism::Nondeterministic;
    assert!(role.is_order_independent(1, &cfg));

    let mut b = ModuleBuilder::new();
    let (_, e, _) = b.begin_function(intr.intern("u"), &[], true, sp)?;
    let c0 = b
        .emit_const(e, ConstVal::Int(zed_num::Int::from(0)), ff.clone(), sp)?
        .1;
    let c1 = b
        .emit_const(e, ConstVal::Int(zed_num::Int::from(1)), ff.clone(), sp)?
        .1;
    let (add_n, add_v) = b.emit_prim(e, PrimOp::Add, &[c0, c1], ff.clone(), sp)?;
    let (bad_len_n, bad_len_v) = b.emit_prim(e, PrimOp::ArrayLen, &[c0, c1], ff.clone(), sp)?;
    let (tb1, tp1) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(ff.clone())])?;
    b.set_region_results(tb1, &[tp1[0]])?;
    let (tb2, tp2) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(ff.clone()), ParamSpec::new(ff.clone())],
    )?;
    let step = b
        .emit_prim(tb2, PrimOp::Sub, &[tp2[1], c1], ff.clone(), sp)?
        .1;
    b.set_region_results(tb2, &[tp2[0], step])?;
    let _t1 = b.emit_theta(e, tb1, &[c0], std::slice::from_ref(&ff), sp)?;
    let _t2 = b.emit_theta(e, tb2, &[c0, c1], &[ff.clone(), ff.clone()], sp)?;
    let bc = b.emit_const(e, ConstVal::Bool(true), bf.clone(), sp)?.1;
    let s_two = b
        .emit_prim(e, PrimOp::IsAnyAtom, &[c0, c1], bf.clone(), sp)?
        .1;
    let (f_m, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (fg1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(fg1, &[c0])?;
    let (fg2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(fg2, &[c0])?;
    let _ng = b.emit_gamma(f_m, bc, &[], &[fg1, fg2], std::slice::from_ref(&ff), sp)?;
    b.set_region_results(f_m, &[c1])?;
    let (t_m, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(t_m, &[c0])?;
    let (f_ok, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (ok1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(ok1, &[c0])?;
    let (ok2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(ok2, &[c0])?;
    let ok_g = b.emit_gamma(f_ok, bc, &[], &[ok1, ok2], std::slice::from_ref(&ff), sp)?;
    b.set_region_results(f_ok, &ok_g.1)?;
    let (g_two, _) = b.emit_gamma(e, s_two, &[], &[f_m, t_m], std::slice::from_ref(&ff), sp)?;
    let s_ok = b.emit_prim(e, PrimOp::IsAnyAtom, &[c0], bf.clone(), sp)?.1;
    let (g_ok, _) = b.emit_gamma(e, s_ok, &[], &[f_ok, t_m], std::slice::from_ref(&ff), sp)?;
    let gt0 = b.emit_prim(e, PrimOp::Gt, &[c1, c0], bf, sp)?.1;
    let (ep1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(ff.clone())])?;
    b.set_region_results(ep1, &[c0])?;
    let (lp1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(ff.clone())])?;
    b.set_region_results(lp1, &[c0])?;
    let _g_p2 = b.emit_gamma(e, gt0, &[c1], &[ep1, lp1], std::slice::from_ref(&ff), sp)?;
    let _g_p1 = b.emit_gamma(e, gt0, &[], &[ep1, lp1], std::slice::from_ref(&ff), sp)?;
    let s_one = b
        .emit_prim(
            e,
            PrimOp::IsAnyAtom,
            &[c0],
            EdgeFact::typed(ZirType::Bool),
            sp,
        )?
        .1;
    let (g_mis, _) = b.emit_gamma(e, s_one, &[], &[f_m, t_m], &[ff], sp)?;
    b.set_region_results(e, &[c0])?;
    let m = b.finish();
    let idx = ModuleIndex::build(&m);
    assert!(
        match_source_read(
            &m,
            &idx,
            tb1,
            m.regions.get(tb1).unwrap(),
            tp1[0],
            bad_len_v
        )
        .is_none()
    );
    assert!(match_source_read(&m, &idx, tb1, m.regions.get(tb1).unwrap(), tp1[0], add_v).is_none());
    let _ = (add_n, bad_len_n);
    assert!(extract_theta_fold_plans(&m, &idx, &cfg, tb1, &tp1[1..], &[c0], &[]).is_empty());
    let _la = ModuleFuseView::build(&m, &idx, &intr, &cfg);
    if let Some(zed_zir::Node {
        kind: NodeKind::Gamma { branches },
        ..
    }) = m.nodes.get(g_ok)
    {
        assert_eq!(
            unwrap_non_atom_guards(&m, &idx, g_ok, *branches).inner_gamma,
            ok_g.0
        );
    }
    assert!(extract_theta_fold_plans(&m, &idx, &cfg, tb2, &tp2[1..], &[c1], &[step]).is_empty());
    for g in [g_two, g_mis] {
        if let Some(zed_zir::Node {
            kind: NodeKind::Gamma { branches },
            ..
        }) = m.nodes.get(g)
        {
            assert_eq!(
                unwrap_non_atom_guards(&m, &idx, g, *branches).inner_gamma,
                g
            );
        }
    }
    Ok(())
}

#[test]
fn cov_wheremap_factory_seq_ordered_and_acc_sites() -> Result<(), ZirError> {
    use super::super::super::FuseConfig;
    use super::super::super::analyze_loop::acc_used_only_at_sites;

    let mut intr = Interner::new();
    let none_s = intr.intern("none");
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let none_f = EdgeFact::typed(ZirType::Atom(Some(none_s)));
    let opt_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Int,
        ZirType::Atom(Some(none_s)),
    ]));

    let mut b = ModuleBuilder::new();
    let (mk_fid, mk_r, mk_p) = b.begin_function(
        intr.intern("mk_add"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (f_reg, f_p) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let f_sum = b
        .emit_prim(f_reg, PrimOp::Add, &[f_p[0], f_p[1]], int_f.clone(), sp)?
        .1;
    b.set_region_results(f_reg, &[f_sum])?;
    let f_lam = b
        .emit_lambda(mk_r, f_reg, 1, 1, &[mk_p[0]], int_f.clone(), sp)?
        .1;
    b.set_region_results(mk_r, &[f_lam])?;

    let (_, e, ep) = b.begin_function(
        intr.intern("main"),
        &[ParamSpec::new(arr_f.clone())],
        true,
        sp,
    )?;
    let xs = ep[0];
    let c0 = b
        .emit_const(e, ConstVal::Int(zed_num::Int::from(0)), int_f.clone(), sp)?
        .1;
    let c1 = b
        .emit_const(e, ConstVal::Int(zed_num::Int::from(1)), int_f.clone(), sp)?
        .1;
    let c3 = b
        .emit_const(e, ConstVal::Int(zed_num::Int::from(3)), int_f.clone(), sp)?
        .1;
    let c_wm1 = b
        .emit_const(
            e,
            ConstVal::Int(zed_num::Int::from(zed_zir::coll_part_win_mode::WHERE_MAP_1)),
            int_f.clone(),
            sp,
        )?
        .1;
    let c_wm2 = b
        .emit_const(
            e,
            ConstVal::Int(zed_num::Int::from(zed_zir::coll_part_win_mode::WHERE_MAP_2)),
            int_f.clone(),
            sp,
        )?
        .1;
    let v_none = b.emit_const(e, ConstVal::Atom(none_s), none_f, sp)?.1;
    let f_val = b
        .emit_apply(
            e,
            ApplyTarget::Direct(mk_fid),
            &[c3],
            std::slice::from_ref(&int_f),
            sp,
        )?
        .1[0];

    let (wm1_r, wm1_p) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let y = b
        .emit_apply(
            wm1_r,
            ApplyTarget::Indirect,
            &[wm1_p[1], wm1_p[0]],
            std::slice::from_ref(&int_f),
            sp,
        )?
        .1[0];
    let c0_w = b
        .emit_const(
            wm1_r,
            ConstVal::Int(zed_num::Int::from(0)),
            int_f.clone(),
            sp,
        )?
        .1;
    let gt_y = b
        .emit_prim(wm1_r, PrimOp::Gt, &[y, c0_w], bool_f.clone(), sp)?
        .1;
    let (b_skip, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let v_none_w = b
        .emit_const(
            b_skip,
            ConstVal::Atom(none_s),
            EdgeFact::typed(ZirType::Atom(Some(none_s))),
            sp,
        )?
        .1;
    b.set_region_results(b_skip, &[v_none_w])?;
    let (b_keep, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b_keep, &[y])?;
    let g_wm = b
        .emit_gamma(
            wm1_r,
            gt_y,
            &[],
            &[b_skip, b_keep],
            std::slice::from_ref(&opt_f),
            sp,
        )?
        .1[0];
    b.set_region_results(wm1_r, &[g_wm])?;
    let wm1_lam = b
        .emit_lambda(e, wm1_r, 1, 1, &[f_val], int_f.clone(), sp)?
        .1;
    let (wm2_r, wm2_p) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let s2 = b
        .emit_prim(wm2_r, PrimOp::Add, &[wm2_p[0], wm2_p[1]], int_f.clone(), sp)?
        .1;
    b.set_region_results(wm2_r, &[s2])?;
    let wm2_lam = b.emit_lambda(e, wm2_r, 2, 1, &[], int_f.clone(), sp)?.1;
    let wm1 = b
        .emit_prim(
            e,
            PrimOp::CollPartWin,
            &[c_wm2, xs, wm2_lam, v_none],
            arr_f.clone(),
            sp,
        )?
        .1;
    let wm2 = b
        .emit_prim(
            e,
            PrimOp::CollPartWin,
            &[c_wm1, wm1, wm1_lam, v_none],
            arr_f.clone(),
            sp,
        )?
        .1;

    let ord = b
        .emit_prim(e, PrimOp::SeqOrderedValues, &[wm2], arr_f, sp)?
        .1;
    let len = b
        .emit_prim(e, PrimOp::ArrayLen, &[ord], int_f.clone(), sp)?
        .1;
    let gt0 = b
        .emit_prim(e, PrimOp::Gt, &[len, c0], bool_f.clone(), sp)?
        .1;
    let (empty_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(empty_br, &[c0])?;
    let (loop_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tbp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let el = b
        .emit_prim(tb, PrimOp::ArrayGet, &[ord, tbp[0]], int_f.clone(), sp)?
        .1;
    let acc_n = b
        .emit_prim(tb, PrimOp::Add, &[tbp[1], el], int_f.clone(), sp)?
        .1;
    let i_n = b
        .emit_prim(tb, PrimOp::Add, &[tbp[0], c1], int_f.clone(), sp)?
        .1;
    let cont = b
        .emit_prim(tb, PrimOp::Lt, &[i_n, len], bool_f.clone(), sp)?
        .1;
    b.set_region_results(tb, &[cont, i_n, acc_n])?;
    let t_outs = b
        .emit_theta(loop_br, tb, &[c0, c0], &[int_f.clone(), int_f.clone()], sp)?
        .1;
    b.set_region_results(loop_br, &[t_outs[1]])?;

    let (false_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let inner_g = b
        .emit_gamma(
            false_br,
            gt0,
            &[],
            &[empty_br, loop_br],
            std::slice::from_ref(&int_f),
            sp,
        )?
        .1[0];
    b.set_region_results(false_br, &[inner_g])?;
    let (true_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(true_br, &[wm2])?;
    let sel = b.emit_prim(e, PrimOp::IsAnyAtom, &[wm2], bool_f, sp)?.1;
    let outer_g = b
        .emit_gamma(
            e,
            sel,
            &[],
            &[false_br, true_br],
            std::slice::from_ref(&int_f),
            sp,
        )?
        .1[0];
    b.set_region_results(e, &[outer_g])?;

    let m = b.finish();
    let res = super::super::super::fuse_module(&m, &intr, &FuseConfig::default())
        .expect("whereMap + factory + SeqOrderedValues must fuse and verify");
    assert!(res.stats.fusions_applied >= 1);
    zed_verify::verify_fusion_cert(
        &m,
        &res.module,
        &res.cert,
        &intr,
        &zed_verify::FuseCheckContext::strict(),
    )
    .expect("whereMap + factory + SeqOrderedValues cert must verify");

    let mut b2 = ModuleBuilder::new();
    let (_, e2, p2) = b2.begin_function(
        intr.intern("acc"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let lp1 = b2.emit_load_param(e2, 1, int_f.clone(), sp)?.1;
    let (eb, _) = b2.create_region(RegionKind::ElseBody, &[ParamSpec::new(int_f.clone())])?;
    let elp = b2.emit_load_param(eb, 0, int_f.clone(), sp)?.1;
    let (slot_n, slot_v) = b2.emit_prim(eb, PrimOp::Add, &[elp, p2[0]], int_f.clone(), sp)?;
    b2.set_region_results(eb, &[slot_v])?;
    let (eh_n, eh_v) = b2.emit_else_handle(e2, eb, &[], None, &[lp1], &[int_f], sp)?;
    b2.set_region_results(e2, &eh_v)?;
    let m2 = b2.finish();
    assert!(acc_used_only_at_sites(
        &m2,
        e2,
        p2[1],
        &[slot_n],
        Some(eh_n)
    ));
    Ok(())
}
