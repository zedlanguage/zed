use super::*;

#[test]
fn cov_opt_final_four_files_closure() -> Result<(), ZirError> {
    use super::super::super::FuseConfig;
    use super::super::super::analyze_high::{callee_lambda_body_of, lambda_pure_non_failing};
    use super::super::super::analyze_loop::{find_sole_theta_in_region, match_source_read};
    use super::super::super::guards::{const_i64_val, fuse_region_cannot_fail, prim_is_fuse_safe};
    use zed_zir::PortOp;

    let mut intr = Interner::new();
    let none_s = intr.intern("none");
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let range_f = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let none_f = EdgeFact::typed(ZirType::Atom(Some(none_s)));

    let mut b = ModuleBuilder::new();
    // Non-lambda factory + failing factory for callee_lambda_body_of
    let (f_int, f_int_r, _) = b.begin_function(intr.intern("fi"), &[], false, sp)?;
    let fi_c = b
        .emit_const(
            f_int_r,
            ConstVal::Int(zed_num::Int::from(1)),
            int_f.clone(),
            sp,
        )?
        .1;
    b.set_region_results(f_int_r, &[fi_c])?;

    let (f_fail, f_fail_r, _) = b.begin_function(intr.intern("ff"), &[], false, sp)?;
    let (_, ff_po) = b.emit_port_call(
        f_fail_r,
        intr.intern("io"),
        PortOp::Read,
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(f_fail_r, &ff_po)?;

    let (_, e, ep) = b.begin_function(
        intr.intern("opt_f4"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(range_f.clone()),
        ],
        true,
        sp,
    )?;
    let (xs, rng) = (ep[0], ep[1]);
    let c0 = b
        .emit_const(e, ConstVal::Int(zed_num::Int::from(0)), int_f.clone(), sp)?
        .1;
    let c1 = b
        .emit_const(e, ConstVal::Int(zed_num::Int::from(1)), int_f.clone(), sp)?
        .1;
    let c5 = b
        .emit_const(e, ConstVal::Int(zed_num::Int::from(5)), int_f.clone(), sp)?
        .1;
    let bc = b.emit_const(e, ConstVal::Bool(true), bool_f.clone(), sp)?.1;
    let c_wm1 = b
        .emit_const(
            e,
            ConstVal::Int(zed_num::Int::from(zed_zir::coll_part_win_mode::WHERE_MAP_1)),
            int_f.clone(),
            sp,
        )?
        .1;
    let v_none = b.emit_const(e, ConstVal::Atom(none_s), none_f, sp)?.1;

    // 1. Guards: PortCall, Mod positive rhs, ArrayGet -> false, Theta inside region
    let (port_n, _) = b.emit_port_call(
        e,
        intr.intern("io"),
        PortOp::Read,
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (mod_n, _) = b.emit_prim(e, PrimOp::Mod, &[c5, c1], int_f.clone(), sp)?;
    let (get_n, _) = b.emit_prim(e, PrimOp::ArrayGet, &[xs, c0], int_f.clone(), sp)?;

    let (call_fi_v, call_ff_v) = (
        b.emit_apply(
            e,
            ApplyTarget::Direct(f_int),
            &[],
            std::slice::from_ref(&int_f),
            sp,
        )?
        .1[0],
        b.emit_apply(
            e,
            ApplyTarget::Direct(f_fail),
            &[],
            std::slice::from_ref(&int_f),
            sp,
        )?
        .1[0],
    );
    let (l_bad_r, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, lb_po) = b.emit_port_call(
        l_bad_r,
        intr.intern("io"),
        PortOp::Read,
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(l_bad_r, &lb_po)?;
    let lam_bad = b.emit_lambda(e, l_bad_r, 1, 1, &[], int_f.clone(), sp)?.1;

    // 2. Two-theta region for find_sole_theta_in_region + RangeLen/RangeGet + commuted 1 + idx
    let (two_t_r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (ta, tap) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(ta, &[bc, tap[0]])?;
    let _ = b.emit_theta(two_t_r, ta, &[c0], std::slice::from_ref(&int_f), sp)?;
    let (tbx, tbxp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(tbx, &[bc, tbxp[0]])?;
    let tbx_o = b
        .emit_theta(two_t_r, tbx, &[c0], std::slice::from_ref(&int_f), sp)?
        .1;
    b.set_region_results(two_t_r, &tbx_o)?;
    let d1 = mk_br(&mut b, c0, &int_f, false)?;
    let _ = b.emit_gamma(e, bc, &[], &[two_t_r, d1], std::slice::from_ref(&int_f), sp)?;

    // Range loop with commuted 1 + idx
    let r_len = b
        .emit_prim(e, PrimOp::RangeLen, &[rng], int_f.clone(), sp)?
        .1;
    let (r_tb, r_tbp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let r_el = b
        .emit_prim(r_tb, PrimOp::RangeGet, &[rng, r_tbp[0]], int_f.clone(), sp)?
        .1;
    let r_an = b
        .emit_prim(r_tb, PrimOp::Add, &[r_tbp[1], r_el], int_f.clone(), sp)?
        .1;
    let r_in = b
        .emit_prim(r_tb, PrimOp::Add, &[c1, r_tbp[0]], int_f.clone(), sp)?
        .1;
    let r_cn = b
        .emit_prim(r_tb, PrimOp::Lt, &[r_in, r_len], bool_f.clone(), sp)?
        .1;
    b.set_region_results(r_tb, &[r_cn, r_in, r_an])?;
    let _ = b.emit_theta(e, r_tb, &[c0, c0], &[int_f.clone(), int_f.clone()], sp)?;

    // 3. emit_vertical: WhereMap(1) -> unguarded Theta consumer (hits !consumer.is_guarded && may_shrink)
    //    AND WhereMap(1) -> guarded Theta consumer using idx in body (hits !index_preserving && uses_idx)
    let (l1r, l1p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(l1r, &[l1p[0]])?;
    let lam1 = b.emit_lambda(e, l1r, 1, 1, &[], int_f.clone(), sp)?.1;
    let wm_u = b
        .emit_prim(
            e,
            PrimOp::CollPartWin,
            &[c_wm1, xs, lam1, v_none],
            arr_f.clone(),
            sp,
        )?
        .1;
    let len_u = b
        .emit_prim(e, PrimOp::ArrayLen, &[wm_u], int_f.clone(), sp)?
        .1;
    let (utb, utbp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let uel = b
        .emit_prim(utb, PrimOp::ArrayGet, &[wm_u, utbp[0]], int_f.clone(), sp)?
        .1;
    let uan = b
        .emit_prim(utb, PrimOp::Add, &[utbp[1], uel], int_f.clone(), sp)?
        .1;
    let uin = b
        .emit_prim(utb, PrimOp::Add, &[utbp[0], c1], int_f.clone(), sp)?
        .1;
    let ucn = b
        .emit_prim(utb, PrimOp::Lt, &[uin, len_u], bool_f.clone(), sp)?
        .1;
    b.set_region_results(utb, &[ucn, uin, uan])?;
    let _ = b.emit_theta(e, utb, &[c0, c0], &[int_f.clone(), int_f.clone()], sp)?;

    let wm_i = b
        .emit_prim(
            e,
            PrimOp::CollPartWin,
            &[c_wm1, xs, lam1, v_none],
            arr_f,
            sp,
        )?
        .1;
    let len_i = b
        .emit_prim(e, PrimOp::ArrayLen, &[wm_i], int_f.clone(), sp)?
        .1;
    let gt_i = b
        .emit_prim(e, PrimOp::Gt, &[len_i, c0], bool_f.clone(), sp)?
        .1;
    let (eb_i, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb_i, &[c0])?;
    let (lb_i, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (itb, itbp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let iel = b
        .emit_prim(itb, PrimOp::ArrayGet, &[wm_i, itbp[0]], int_f.clone(), sp)?
        .1;
    let iplus = b
        .emit_prim(itb, PrimOp::Add, &[iel, itbp[0]], int_f.clone(), sp)?
        .1;
    let ian = b
        .emit_prim(itb, PrimOp::Add, &[itbp[1], iplus], int_f.clone(), sp)?
        .1;
    let iin = b
        .emit_prim(itb, PrimOp::Add, &[itbp[0], c1], int_f.clone(), sp)?
        .1;
    let icn = b.emit_prim(itb, PrimOp::Lt, &[iin, len_i], bool_f, sp)?.1;
    b.set_region_results(itb, &[icn, iin, ian])?;
    let ito = b
        .emit_theta(lb_i, itb, &[c0, c0], &[int_f.clone(), int_f.clone()], sp)?
        .1;
    b.set_region_results(lb_i, &[ito[1]])?;
    let g_i = b
        .emit_gamma(
            e,
            gt_i,
            &[],
            &[eb_i, lb_i],
            std::slice::from_ref(&int_f),
            sp,
        )?
        .1[0];
    b.set_region_results(e, &[g_i])?;

    let m = b.finish();
    let idx = ModuleIndex::build(&m);
    let _ = port_n;
    assert_eq!(const_i64_val(&m, &idx, bc), None);
    assert!(!fuse_region_cannot_fail(&m, &idx, f_fail_r));
    assert!(prim_is_fuse_safe(&m, &idx, mod_n, PrimOp::Mod));
    assert!(!prim_is_fuse_safe(&m, &idx, get_n, PrimOp::ArrayGet));
    assert!(!fuse_region_cannot_fail(&m, &idx, e));
    assert_eq!(callee_lambda_body_of(&m, &idx, call_fi_v), None);
    assert_eq!(callee_lambda_body_of(&m, &idx, call_ff_v), None);
    assert!(!lambda_pure_non_failing(&m, &idx, lam_bad, 1));
    assert!(!lambda_pure_non_failing(&m, &idx, lam1, 2));
    assert!(!lambda_pure_non_failing(&m, &idx, c0, 1));
    assert!(find_sole_theta_in_region(&m, m.regions.get(two_t_r).expect("two_t_r")).is_none());
    let r_tb_reg = m.regions.get(r_tb).expect("r_tb");
    assert!(match_source_read(&m, &idx, r_tb, r_tb_reg, r_tbp[0], r_len).is_some());
    assert!(match_source_read(&m, &idx, r_tb, r_tb_reg, r_tbp[0], r_tbp[0]).is_none());
    assert!(match_source_read(&m, &idx, r_tb, r_tb_reg, r_tbp[0], c0).is_none());
    assert!(
        super::super::super::analyze_high::analyze_high_where_map(&m, &idx, &[c_wm1, xs]).is_none()
    );
    assert!(
        super::super::super::analyze_high::analyze_high_where_map(
            &m,
            &idx,
            &[c0, xs, lam1, v_none]
        )
        .is_none()
    );
    assert!(
        super::super::super::analyze_high::analyze_high_where_map(&m, &idx, &[c_wm1, xs, lam1, c0])
            .is_none()
    );
    assert!(
        super::super::super::analyze_high::analyze_high_where_map(
            &m,
            &idx,
            &[c_wm1, xs, lam_bad, v_none]
        )
        .is_none()
    );
    assert!(!super::super::super::analyze_high::lambda_where_map_safe(
        &m, &idx, lam_bad, none_s
    ));
    assert!(!super::super::super::analyze_high::lambda_where_map_safe(
        &m, &idx, c0, none_s
    ));
    let _ = super::super::super::fuse_module(&m, &intr, &FuseConfig::default());
    Ok(())
}
