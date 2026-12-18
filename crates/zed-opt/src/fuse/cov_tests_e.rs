use super::*;

#[test]
fn cov_opt_exact_region_closure() -> Result<(), ZirError> {
    use super::super::super::FuseConfig;
    use super::super::super::analyze_high::{analyze_high_where_map, lambda_where_map_safe};
    use super::super::super::analyze_loop::{acc_used_only_at_sites, match_source_read};
    use super::super::super::guards::{
        fuse_region_cannot_fail, is_node_directly_impure, region_is_fuse_safe,
    };
    use zed_zir::{NodeId, PortOp, RegionId, ValueId};

    let mut intr = Interner::new();
    let none_s = intr.intern("none");
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let map_f = EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::Array(Box::new(ZirType::Int))),
    ));
    let none_f = EdgeFact::typed(ZirType::Atom(Some(none_s)));

    let mut b = ModuleBuilder::new();
    let (_, e, ep) = b.begin_function(
        intr.intern("opt_exact"),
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
    let bc = b.emit_const(e, ConstVal::Bool(true), bool_f.clone(), sp)?.1;
    let v_none = b.emit_const(e, ConstVal::Atom(none_s), none_f, sp)?.1;

    // Separate tiny module with ONLY a PortCall -> hits guards.rs L355
    let mut bp = ModuleBuilder::new();
    let (_, port_r, _) = bp.begin_function(intr.intern("port_only"), &[], false, sp)?;
    let (_, po) = bp.emit_port_call(
        port_r,
        intr.intern("io"),
        PortOp::Read,
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    bp.set_region_results(port_r, &po)?;
    let mp = bp.finish();
    let idxp = ModuleIndex::build(&mp);
    assert!(!fuse_region_cannot_fail(&mp, &idxp, port_r));

    // Lambda whose body will get corrupted results=[ValueId(9999)] -> hits analyze_high.rs L302
    let (bad_res_r, bad_res_p) =
        b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(bad_res_r, &[bad_res_p[0]])?;
    let lam_bad_res = b.emit_lambda(e, bad_res_r, 1, 1, &[], int_f.clone(), sp)?.1;

    // Lambda whose body will get corrupted nodes=[NodeId(9999)] -> hits analyze_high.rs L334 & guards.rs L334
    let (bad_node_r, bad_node_p) =
        b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(bad_node_r, &[bad_node_p[0]])?;
    let lam_bad_node = b
        .emit_lambda(e, bad_node_r, 1, 1, &[], int_f.clone(), sp)?
        .1;

    // Pure identity lambda for Group
    let (id_r, id_p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(id_r, &[id_p[0]])?;
    let lam_id = b.emit_lambda(e, id_r, 1, 1, &[], int_f.clone(), sp)?.1;

    // Valid PrefixScan -> Theta consumer pipeline to hit emit_vertical.rs L282 (HighOp::PrefixScan => None)
    let (add2_r, add2_p) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, add2_v) = b.emit_prim(
        add2_r,
        PrimOp::Add,
        &[add2_p[0], add2_p[1]],
        int_f.clone(),
        sp,
    )?;
    b.set_region_results(add2_r, &[add2_v])?;
    let lam_add2 = b.emit_lambda(e, add2_r, 2, 1, &[], int_f.clone(), sp)?.1;
    let c16 = b
        .emit_const(e, ConstVal::Int(zed_num::Int::from(16)), int_f.clone(), sp)?
        .1;
    let c20 = b
        .emit_const(e, ConstVal::Int(zed_num::Int::from(20)), int_f.clone(), sp)?
        .1;
    let (add2r_r, add2r_p) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, add2r_v) = b.emit_prim(
        add2r_r,
        PrimOp::Add,
        &[add2r_p[1], add2r_p[0]],
        int_f.clone(),
        sp,
    )?;
    b.set_region_results(add2r_r, &[add2r_v])?;
    let lam_add2_rev = b.emit_lambda(e, add2r_r, 2, 1, &[], int_f.clone(), sp)?.1;
    let (_, scan_v) = b.emit_prim(
        e,
        PrimOp::PrefixScan,
        &[xs, c16, lam_add2, c0],
        arr_f.clone(),
        sp,
    )?;
    let (scan_bad_nl, _) =
        b.emit_prim(e, PrimOp::PrefixScan, &[xs, c20, c0, c0], arr_f.clone(), sp)?;
    let (scan_bad_1a, _) = b.emit_prim(
        e,
        PrimOp::PrefixScan,
        &[xs, c20, lam_id, c0],
        arr_f.clone(),
        sp,
    )?;
    let (scan_ok_rev, _) = b.emit_prim(
        e,
        PrimOp::PrefixScan,
        &[xs, c20, lam_add2_rev, c0],
        arr_f.clone(),
        sp,
    )?;
    let (grp_n, _) = b.emit_prim(e, PrimOp::Group, &[xs, lam_id], map_f, sp)?;
    let (bad_len_n, bad_len_v) = b.emit_prim(e, PrimOp::ArrayLen, &[xs], int_f.clone(), sp)?;
    let grp_seq = scan_v;
    let (_, grp_len) = b.emit_prim(e, PrimOp::ArrayLen, &[grp_seq], int_f.clone(), sp)?;
    let (_, gt_g) = b.emit_prim(e, PrimOp::Gt, &[grp_len, c0], bool_f.clone(), sp)?;
    let (eb_g, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb_g, &[c0])?;
    let (lb_g, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (gtb, gtp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, ge) = b.emit_prim(gtb, PrimOp::ArrayGet, &[grp_seq, gtp[0]], int_f.clone(), sp)?;
    let (_, gn) = b.emit_prim(gtb, PrimOp::Add, &[gtp[1], ge], int_f.clone(), sp)?;
    let (_, gi) = b.emit_prim(gtb, PrimOp::Add, &[gtp[0], c1], int_f.clone(), sp)?;
    let (_, gc) = b.emit_prim(gtb, PrimOp::Lt, &[gi, grp_len], bool_f.clone(), sp)?;
    b.set_region_results(gtb, &[gc, gi, gn])?;
    let gto = b
        .emit_theta(lb_g, gtb, &[c0, c0], &[int_f.clone(), int_f.clone()], sp)?
        .1;
    b.set_region_results(lb_g, &[gto[1]])?;
    let g_out = b
        .emit_gamma(
            e,
            gt_g,
            &[],
            &[eb_g, lb_g],
            std::slice::from_ref(&int_f),
            sp,
        )?
        .1[0];
    b.set_region_results(e, &[g_out])?;

    let mut m = b.finish();
    m.remaps.push(zed_zir::NodeRemapInfo {
        node: grp_n,
        op: zed_zir::ZirRemapOp::Group,
        cert: None,
        lineage: zed_zir::LineageTransform::Preserve,
        empty_level_policy: zed_zir::EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    // Run fuse_module on the valid module first (hits emit_vertical.rs L282: HighOp::Group => None)
    let _ =
        super::super::super::fuse_module(&m, &intr, &FuseConfig::default()).expect("valid fuse");

    // Now test exact error/defensive branches on mutated copy
    let idx0 = ModuleIndex::build(&m);
    assert!(is_node_directly_impure(&m, NodeId(9999)));
    assert!(!prefix_scan_sound_to_sequentialize(
        &m,
        &idx0,
        scan_bad_nl,
        &FuseConfig::default()
    ));
    assert!(!prefix_scan_sound_to_sequentialize(
        &m,
        &idx0,
        scan_bad_1a,
        &FuseConfig::default()
    ));
    assert!(prefix_scan_sound_to_sequentialize(
        &m,
        &idx0,
        scan_ok_rev,
        &FuseConfig::default()
    ));
    assert!(!fuse_region_cannot_fail(&m, &idx0, RegionId(9999)));
    assert!(analyze_high_where_map(&m, &idx0, &[bc, xs, lam_id, v_none]).is_none());
    assert!(!acc_used_only_at_sites(&m, RegionId(9999), c0, &[], None));
    assert!(
        match_source_read(&m, &idx0, gtb, m.regions.get(gtb).expect("gtb"), gtp[0], c0).is_none()
    );

    if let Some(r) = m.regions.get_mut(bad_res_r) {
        r.results = vec![ValueId(9999)];
    }
    if let Some(r) = m.regions.get_mut(bad_node_r) {
        r.nodes = vec![NodeId(9999)];
    }
    let idx = ModuleIndex::build(&m);
    assert!(!lambda_where_map_safe(&m, &idx, lam_bad_res, none_s));
    assert!(!lambda_where_map_safe(&m, &idx, lam_bad_node, none_s));
    assert!(!fuse_region_cannot_fail(&m, &idx, bad_node_r));
    assert!(!region_is_fuse_safe(
        &m,
        &idx,
        RegionId(9999),
        &[],
        &[],
        Some(RegionId(9999))
    ));
    assert!(!region_is_fuse_safe(
        &mp,
        &idxp,
        port_r,
        &[],
        &[],
        Some(port_r)
    ));
    assert!(!region_is_fuse_safe(
        &m,
        &idx,
        bad_node_r,
        &[],
        &[],
        Some(bad_node_r)
    ));
    let bad_inp_s = m.value_pool.len() as u32;
    m.value_pool.push(gtp[0]);
    if let Some(n) = m.nodes.get_mut(bad_len_n) {
        n.inputs = zed_zir::IdSpan {
            start: bad_inp_s,
            len: 1,
        };
    }
    let idx_bl = ModuleIndex::build(&m);
    assert!(
        match_source_read(
            &m,
            &idx_bl,
            gtb,
            m.regions.get(gtb).expect("gtb"),
            gtp[0],
            bad_len_v
        )
        .is_none()
    );
    Ok(())
}

#[test]
fn cov_opt_final_five_closure() -> Result<(), ZirError> {
    use super::super::super::FuseConfig;
    use super::super::super::guards::{prefix_scan_sound_to_sequentialize, region_is_fuse_safe};
    use zed_ds::Id;
    use zed_zir::{PortOp, Purity};

    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let mut b = ModuleBuilder::new();
    let mut intr = Interner::new();
    // 1. guards.rs: L355 (PortCall with Purity::Pure), L180 (PrefixScan step returns param), L195 (Bool init)
    let (_, r, ep) = b.begin_function(
        intr.intern("g_port"),
        &[ParamSpec::new(arr_f.clone())],
        false,
        sp,
    )?;
    let xs = ep[0];
    let (c0_n, c0_v) = b.emit_const(r, ConstVal::Int(zed_num::Int::from(0)), int_f.clone(), sp)?;
    let (_, c1_v) = b.emit_const(r, ConstVal::Int(zed_num::Int::from(1)), int_f.clone(), sp)?;
    // Separate regions with non-constant Int param so Div/Mod/SeqSort reach prim_is_fuse_safe L426-443
    let (r_div, p_div) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (div_c, _) = b.emit_const(
        r_div,
        ConstVal::Int(zed_num::Int::from(0)),
        int_f.clone(),
        sp,
    )?;
    let (_, div_v) = b.emit_prim(r_div, PrimOp::Div, &[p_div[0], p_div[0]], int_f.clone(), sp)?;
    b.set_region_results(r_div, &[div_v])?;
    let (r_mod, p_mod) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (mod_c, _) = b.emit_const(
        r_mod,
        ConstVal::Int(zed_num::Int::from(0)),
        int_f.clone(),
        sp,
    )?;
    let (_, mod_v) = b.emit_prim(r_mod, PrimOp::Mod, &[p_mod[0], p_mod[0]], int_f.clone(), sp)?;
    b.set_region_results(r_mod, &[mod_v])?;
    let (r_sort, p_sort) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(arr_f.clone())])?;
    let (sort_c, _) = b.emit_const(
        r_sort,
        ConstVal::Int(zed_num::Int::from(0)),
        int_f.clone(),
        sp,
    )?;
    let (_, sort_v) = b.emit_prim(r_sort, PrimOp::SeqSort, &[p_sort[0]], arr_f.clone(), sp)?;
    b.set_region_results(r_sort, &[sort_v])?;
    let (_, b_true) = b.emit_const(r, ConstVal::Bool(true), bool_f.clone(), sp)?;
    let (_, pv) = b.emit_port_call(
        r,
        intr.intern("io"),
        PortOp::Read,
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    // PrefixScan 1: step_fn returns param directly (idx.producer(reg.results[0]) == None -> L180)
    let (ps_r1, ps_p1) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    b.set_region_results(ps_r1, &[ps_p1[0]])?;
    let (_, ps_lam1) = b.emit_lambda(r, ps_r1, 2, 1, &[], int_f.clone(), sp)?;
    let (ps_n1, _) = b.emit_prim(
        r,
        PrimOp::PrefixScan,
        &[xs, c1_v, ps_lam1, c0_v],
        arr_f.clone(),
        sp,
    )?;
    // PrefixScan 2: step_fn is Add(p0, p1), init has Bool type (carrier_of(Bool) == None -> L195)
    let (ps_r2, ps_p2) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, ps_add) = b.emit_prim(ps_r2, PrimOp::Add, &[ps_p2[0], ps_p2[1]], int_f.clone(), sp)?;
    b.set_region_results(ps_r2, &[ps_add])?;
    let (_, ps_lam2) = b.emit_lambda(r, ps_r2, 2, 1, &[], int_f.clone(), sp)?;
    let (ps_n2, _) = b.emit_prim(
        r,
        PrimOp::PrefixScan,
        &[xs, c1_v, ps_lam2, b_true],
        arr_f.clone(),
        sp,
    )?;
    b.set_region_results(r, &[pv[0]])?;
    let mut m = b.finish();
    // Force PortCall output purity to Pure so node_is_fuse_safe reaches `NodeKind::PortCall => false` (L355)
    if let Some(f) = m.edge_facts.get_mut(pv[0].index()) {
        f.purity = Purity::Pure;
    }
    let idx = ModuleIndex::build(&m);
    let cfg = FuseConfig::default();
    assert!(!region_is_fuse_safe(&m, &idx, r, &[c0_n], &[], None));
    assert!(!region_is_fuse_safe(&m, &idx, r_div, &[div_c], &[], None));
    assert!(!region_is_fuse_safe(&m, &idx, r_mod, &[mod_c], &[], None));
    assert!(region_is_fuse_safe(&m, &idx, r_sort, &[sort_c], &[], None));
    assert!(!prefix_scan_sound_to_sequentialize(&m, &idx, ps_n1, &cfg));
    assert!(!prefix_scan_sound_to_sequentialize(&m, &idx, ps_n2, &cfg));

    // 2. emit_vertical.rs: L294 (WhereMap -> ThetaApp using idx -> Theta fold)
    let mut b2 = ModuleBuilder::new();
    let mut intr2 = Interner::new();
    let none_sym = intr2.intern("none");
    let (_, r2, p2) = b2.begin_function(
        intr2.intern("v_idx_shift"),
        &[ParamSpec::new(arr_f.clone())],
        false,
        sp,
    )?;
    let xs2 = p2[0];
    let c0 = b2
        .emit_const(r2, ConstVal::Int(zed_num::Int::from(0)), int_f.clone(), sp)?
        .1;
    let c1 = b2
        .emit_const(r2, ConstVal::Int(zed_num::Int::from(1)), int_f.clone(), sp)?
        .1;
    let c_wm1 = b2
        .emit_const(
            r2,
            ConstVal::Int(zed_num::Int::from(zed_zir::coll_part_win_mode::WHERE_MAP_1)),
            int_f.clone(),
            sp,
        )?
        .1;
    let v_none = b2
        .emit_const(
            r2,
            ConstVal::Atom(none_sym),
            EdgeFact::typed(ZirType::Atom(Some(none_sym))),
            sp,
        )?
        .1;
    let (lm_r, lm_p) = b2.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b2.set_region_results(lm_r, &[lm_p[0]])?;
    let (_, lam_v) = b2.emit_lambda(r2, lm_r, 1, 1, &[], int_f.clone(), sp)?;
    let (_, wm_out) = b2.emit_prim(
        r2,
        PrimOp::CollPartWin,
        &[c_wm1, xs2, lam_v, v_none],
        arr_f.clone(),
        sp,
    )?;
    // Stage 2: Unguarded ThetaApp over wm_out (hits emit_vertical.rs L296-297: !pl.is_guarded && may_shrink)
    let (_, len1) = b2.emit_prim(r2, PrimOp::ArrayLen, &[wm_out], int_f.clone(), sp)?;
    let (_, empty_arr) = b2.emit_prim(r2, PrimOp::ArrayMake, &[], arr_f.clone(), sp)?;
    let (tb1, tp1) = b2.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(arr_f.clone())],
    )?;
    let (_, e1) = b2.emit_prim(tb1, PrimOp::ArrayGet, &[wm_out, tp1[0]], int_f.clone(), sp)?;
    let (_, pushed) = b2.emit_prim(tb1, PrimOp::ArrayPush, &[tp1[1], e1], arr_f.clone(), sp)?;
    let (_, nidx1) = b2.emit_prim(tb1, PrimOp::Add, &[tp1[0], c1], int_f.clone(), sp)?;
    let (_, cont1) = b2.emit_prim(tb1, PrimOp::Lt, &[nidx1, len1], bool_f.clone(), sp)?;
    b2.set_region_results(tb1, &[cont1, nidx1, pushed])?;
    let th1_outs = b2
        .emit_theta(
            r2,
            tb1,
            &[c0, empty_arr],
            &[int_f.clone(), arr_f.clone()],
            sp,
        )?
        .1;
    let app_out = th1_outs[1];
    // Stage 3: Guarded Theta fold over app_out
    let (_, len2) = b2.emit_prim(r2, PrimOp::ArrayLen, &[app_out], int_f.clone(), sp)?;
    let (_, gt2) = b2.emit_prim(r2, PrimOp::Gt, &[len2, c0], bool_f.clone(), sp)?;
    let (eb2, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    b2.set_region_results(eb2, &[c0])?;
    let (lb2, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (tb2, tp2) = b2.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, e2) = b2.emit_prim(tb2, PrimOp::ArrayGet, &[app_out, tp2[0]], int_f.clone(), sp)?;
    let (_, nacc2) = b2.emit_prim(tb2, PrimOp::Add, &[tp2[1], e2], int_f.clone(), sp)?;
    let (_, nidx2) = b2.emit_prim(tb2, PrimOp::Add, &[tp2[0], c1], int_f.clone(), sp)?;
    let (_, cont2) = b2.emit_prim(tb2, PrimOp::Lt, &[nidx2, len2], bool_f.clone(), sp)?;
    b2.set_region_results(tb2, &[cont2, nidx2, nacc2])?;
    let th2_outs = b2
        .emit_theta(lb2, tb2, &[c0, c0], &[int_f.clone(), int_f.clone()], sp)?
        .1;
    b2.set_region_results(lb2, &[th2_outs[1]])?;
    let g2_out = b2
        .emit_gamma(r2, gt2, &[], &[eb2, lb2], std::slice::from_ref(&int_f), sp)?
        .1[0];
    b2.set_region_results(r2, &[g2_out])?;
    let m2 = b2.finish();
    let _ = super::super::super::fuse_module(&m2, &intr2, &cfg).expect("valid fuse");
    Ok(())
}
