use super::*;

#[test]
fn cov_verify_final_four_files_closure() -> Result<(), ZirError> {
    use super::super::super::prune::prune_orphaned_pure_defs;
    use super::super::super::replay::replay_fusion_step;
    use crate::cert::{BuilderKind, FusionCert};
    use crate::fuse_check::analyze_loop::{acc_used_only_at_sites, find_sole_theta_in_region};

    let mut intr = Interner::new();
    let none_s = intr.intern("none");
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let range_f = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let none_f = EdgeFact::typed(ZirType::Atom(Some(none_s)));

    let mut b = ModuleBuilder::new();
    let (_, e, ep) = b.begin_function(
        intr.intern("vf4"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(range_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        sp,
    )?;
    let (xs, rng, acc0) = (ep[0], ep[1], ep[2]);
    let c0 = b
        .emit_const(e, ConstVal::Int(zed_num::Int::from(0)), int_f.clone(), sp)?
        .1;
    let c1 = b
        .emit_const(e, ConstVal::Int(zed_num::Int::from(1)), int_f.clone(), sp)?
        .1;
    let c_wm1 = b
        .emit_const(
            e,
            ConstVal::Int(zed_num::Int::from(zed_zir::coll_part_win_mode::WHERE_MAP_1)),
            int_f.clone(),
            sp,
        )?
        .1;
    let v_none = b.emit_const(e, ConstVal::Atom(none_s), none_f, sp)?.1;

    // 1. Valid IsAnyAtom guard unwrap + value_outside_regions
    let (l_id_r, l_id_p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(l_id_r, &[l_id_p[0]])?;
    let lam_id = b.emit_lambda(e, l_id_r, 1, 1, &[], int_f.clone(), sp)?.1;
    let (wm_n, wm_v) = b.emit_prim(
        e,
        PrimOp::CollPartWin,
        &[c_wm1, xs, lam_id, v_none],
        arr_f.clone(),
        sp,
    )?;
    let sel_ok = b
        .emit_prim(e, PrimOp::IsAnyAtom, &[wm_v], bool_f.clone(), sp)?
        .1;
    let (f_ok, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let len_r = b
        .emit_prim(f_ok, PrimOp::RangeLen, &[rng], int_f.clone(), sp)?
        .1;
    let gt0 = b
        .emit_prim(f_ok, PrimOp::Lt, &[c0, len_r], bool_f.clone(), sp)?
        .1;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[c0])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tbp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let el = b
        .emit_prim(tb, PrimOp::RangeGet, &[rng, tbp[0]], int_f.clone(), sp)?
        .1;
    let an = b
        .emit_prim(tb, PrimOp::Add, &[tbp[1], el], int_f.clone(), sp)?
        .1;
    let in_ = b
        .emit_prim(tb, PrimOp::Add, &[c1, tbp[0]], int_f.clone(), sp)?
        .1;
    let cn = b
        .emit_prim(tb, PrimOp::Lt, &[in_, len_r], bool_f.clone(), sp)?
        .1;
    b.set_region_results(tb, &[cn, in_, an])?;
    let to = b
        .emit_theta(lb, tb, &[c0, c0], &[int_f.clone(), int_f.clone()], sp)?
        .1;
    b.set_region_results(lb, &[to[1]])?;
    let (inner_g, inner_outs) =
        b.emit_gamma(f_ok, gt0, &[], &[eb, lb], std::slice::from_ref(&int_f), sp)?;
    b.set_region_results(f_ok, &inner_outs)?;
    let (t_ok, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(t_ok, &[wm_v])?;
    let (outer_g, _) = b.emit_gamma(
        e,
        sel_ok,
        &[],
        &[f_ok, t_ok],
        std::slice::from_ref(&int_f),
        sp,
    )?;

    // 2. Dead gamma with child regions for prune_orphaned_pure_defs
    let bc = b.emit_const(e, ConstVal::Bool(true), bool_f.clone(), sp)?.1;
    let d1 = mk_br(&mut b, c0, &int_f, false)?;
    let d2 = mk_br(&mut b, c1, &int_f, false)?;
    let (dead_g, _) = b.emit_gamma(e, bc, &[], &[d1, d2], std::slice::from_ref(&int_f), sp)?;

    // 3. ElseHandle forwarding for acc_used_only_at_sites
    let lp2 = b.emit_load_param(e, 2, int_f.clone(), sp)?.1;
    let (eb_h, _) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(int_f.clone())])?;
    let elp = b.emit_load_param(eb_h, 0, int_f.clone(), sp)?.1;
    let (slot_n, slot_v) = b.emit_prim(eb_h, PrimOp::Add, &[elp, c1], int_f.clone(), sp)?;
    b.set_region_results(eb_h, &[slot_v])?;
    let (eh_n, _) =
        b.emit_else_handle(e, eb_h, &[], None, &[lp2], std::slice::from_ref(&int_f), sp)?;

    // 4. Region with 2 thetas for find_sole_theta_in_region rejection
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
    let _ = b.emit_gamma(e, bc, &[], &[two_t_r, d1], std::slice::from_ref(&int_f), sp)?;

    let (add_n, _) = b.emit_prim(e, PrimOp::Add, &[c0, c1], int_f.clone(), sp)?;
    let (grp_n, _) = b.emit_prim(
        e,
        PrimOp::Group,
        &[xs, lam_id],
        EdgeFact::typed(ZirType::Map(
            Box::new(ZirType::Int),
            Box::new(ZirType::Array(Box::new(ZirType::Int))),
        )),
        sp,
    )?;

    let err_s = intr.intern("err");
    let err_f = EdgeFact::typed(ZirType::Atom(Some(err_s)));
    let (lam_err_r, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let v_err = b.emit_const(lam_err_r, ConstVal::Atom(err_s), err_f, sp)?.1;
    b.set_region_results(lam_err_r, &[v_err])?;
    let lam_err = b.emit_lambda(e, lam_err_r, 1, 1, &[], int_f.clone(), sp)?.1;
    let (lam_port_r, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, lp_o) = b.emit_port_call(
        lam_port_r,
        intr.intern("io"),
        zed_zir::PortOp::Read,
        &[],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(lam_port_r, &lp_o)?;
    let lam_port = b
        .emit_lambda(e, lam_port_r, 1, 1, &[], int_f.clone(), sp)?
        .1;

    b.set_region_results(e, &[c0])?;
    let mut m = b.finish();
    m.keypaths.push(zed_zir::ValueKeyPath::derived(
        wm_v,
        xs,
        zed_zir::LineageTransform::Preserve,
        zed_zir::KeyPath::from_steps(vec![zed_zir::KeyStep::DynamicKey(c0)]),
        zed_zir::OriginDescriptor::new(None, sp),
    ));
    let idx = VerifyIndex::build(&m);
    let ctx = FuseCheckContext::strict();

    if let Some(zed_zir::Node {
        kind: NodeKind::Gamma { branches },
        ..
    }) = m.nodes.get(outer_g)
    {
        let u = unwrap_non_atom_guards(&m, &idx, outer_g, *branches);
        assert_eq!(u.inner_gamma, inner_g);
        assert_eq!(u.checked_vals.len(), 1);
    }
    assert!(value_outside_regions(&m, xs, &[]));
    assert!(value_outside_regions(&m, xs, &[f_ok]));
    assert!(value_outside_regions(&m, wm_v, &[f_ok]));
    assert!(!value_outside_regions(&m, ValueId(9999), &[f_ok]));

    let mut batch = EditBatch::new(&m);
    batch.insert_before.push((e, dead_g, add_n));
    batch.mark_dead(dead_g);
    prune_orphaned_pure_defs(&m, &mut batch);
    assert!(
        crate::fuse_check::analyze_loop::match_source_read(
            &m,
            &idx,
            e,
            m.regions.get(e).expect("e"),
            xs,
            c0
        )
        .is_none()
    );
    assert!(
        crate::fuse_check::analyze_loop::match_source_read(
            &m,
            &idx,
            e,
            m.regions.get(e).expect("e"),
            c0,
            c0
        )
        .is_none()
    );
    assert!(!crate::fuse_check::analyze_high::lambda_where_map_safe(
        &m, &idx, lam_err, none_s
    ));
    assert!(!crate::fuse_check::analyze_high::lambda_where_map_safe(
        &m, &idx, lam_port, none_s
    ));
    if let Ok(hn) = analyze_high_node(&m, &idx, &ctx, e, wm_n, 0, PrimOp::CollPartWin, 0) {
        let mut prod_map = zed_hash::FxHashMap::default();
        prod_map.insert(
            wm_n,
            crate::fuse_check::analyze::AnalyzedNode::High(Box::new(hn)),
        );
        let cons_map = zed_hash::FxHashMap::default();
        let unconsumed_cert = FusionCert {
            builder: BuilderKind::Appender,
            producers: vec![wm_n.0],
            consumers: vec![],
            fused: 0,
        };
        assert!(
            crate::fuse_check::replay_vert::replay_vertical(
                &m,
                &idx,
                &unconsumed_cert,
                &ctx,
                &prod_map,
                &cons_map,
                0
            )
            .is_err()
        );
    }

    assert!(acc_used_only_at_sites(&m, e, acc0, &[slot_n], Some(eh_n)));
    assert!(find_sole_theta_in_region(&m, m.regions.get(two_t_r).expect("two_t_r")).is_none());
    assert!(analyze_high_node(&m, &idx, &ctx, e, add_n, 0, PrimOp::Add, 0).is_err());
    assert!(analyze_high_where_map(&m, &idx, &[c_wm1, xs], 0).is_err());
    assert!(analyze_high_where_map(&m, &idx, &[c0, xs, lam_id, v_none], 0).is_err());
    assert!(analyze_high_where_map(&m, &idx, &[c_wm1, xs, lam_id, c0], 0).is_err());
    assert!(analyze_high_where_map(&m, &idx, &[c_wm1, xs, c0, v_none], 0).is_err());
    assert!(type_admits_non_skip_atom(
        &ZirType::Union(vec![ZirType::Int, ZirType::Atom(None)]),
        none_s
    ));

    let bad_wm_cons = FusionCert {
        builder: BuilderKind::Appender,
        producers: vec![wm_n.0],
        consumers: vec![wm_n.0],
        fused: 0,
    };
    assert!(replay_fusion_step(&m, &bad_wm_cons, &intr, &ctx, 0).is_err());

    let bad_grp_prod = FusionCert {
        builder: BuilderKind::Merger,
        producers: vec![grp_n.0],
        consumers: vec![outer_g.0],
        fused: 0,
    };
    assert!(replay_fusion_step(&m, &bad_grp_prod, &intr, &ctx, 0).is_err());
    Ok(())
}
