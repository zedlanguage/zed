use super::*;

#[test]
fn cov_verify_where_map_and_replay_high() -> Result<(), ZirError> {
    let mut intr = Interner::new();
    let (none_s, err_s) = (intr.intern("none"), intr.intern("err"));
    assert!(type_admits_non_skip_atom(&ZirType::Unknown, none_s));
    assert!(type_admits_non_skip_atom(&ZirType::Atom(None), none_s));
    assert!(type_admits_non_skip_atom(
        &ZirType::Atom(Some(err_s)),
        none_s
    ));
    assert!(!type_admits_non_skip_atom(
        &ZirType::Atom(Some(none_s)),
        none_s
    ));
    assert!(type_admits_non_skip_atom(
        &ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(err_s))]),
        none_s,
    ));
    let (sp, ff) = (Span::synthetic(), EdgeFact::typed(ZirType::Int));
    let mut b = ModuleBuilder::new();
    let (fac_fid, fac_r, _) = b.begin_function(intr.intern("fac"), &[], false, sp)?;
    let fv = b
        .emit_const(fac_r, ConstVal::Int(zed_num::Int::from(0)), ff.clone(), sp)?
        .1;
    b.set_region_results(fac_r, &[fv, fv])?;
    let (_, entry, _) = b.begin_function(intr.intern("m"), &[], true, sp)?;
    let c0 = b
        .emit_const(entry, ConstVal::Int(zed_num::Int::from(0)), ff.clone(), sp)?
        .1;
    let c9 = b
        .emit_const(entry, ConstVal::Int(zed_num::Int::from(99)), ff.clone(), sp)?
        .1;
    let c_tag = b
        .emit_const(
            entry,
            ConstVal::Int(zed_num::Int::from(zed_zir::coll_part_win_mode::WHERE_MAP_2)),
            ff.clone(),
            sp,
        )?
        .1;
    let v_err = b
        .emit_const(
            entry,
            ConstVal::Atom(err_s),
            EdgeFact::typed(ZirType::Atom(Some(err_s))),
            sp,
        )?
        .1;
    let v_none = b
        .emit_const(
            entry,
            ConstVal::Atom(none_s),
            EdgeFact::typed(ZirType::Atom(Some(none_s))),
            sp,
        )?
        .1;
    let call_v = b
        .emit_apply(
            entry,
            ApplyTarget::Direct(fac_fid),
            &[],
            std::slice::from_ref(&ff),
            sp,
        )?
        .1[0];
    let (l_ok, lps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(ff.clone())])?;
    let (nb, nps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(ff.clone())])?;
    b.set_region_results(nb, &nps)?;
    let _nested = b.emit_lambda(l_ok, nb, 1, 1, &[], ff.clone(), sp)?.1;
    b.set_region_results(l_ok, &lps)?;
    let lam_ok = b.emit_lambda(entry, l_ok, 1, 1, &[], ff.clone(), sp)?.1;
    let (l_err, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(ff.clone())])?;
    b.set_region_results(l_err, &[v_err])?;
    let lam_err = b.emit_lambda(entry, l_err, 1, 1, &[], ff.clone(), sp)?.1;
    let (l_port, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(ff.clone())])?;
    let (_, po) = b.emit_port_call(
        l_port,
        intr.intern("io"),
        PortOp::Read,
        &[],
        std::slice::from_ref(&ff),
        sp,
    )?;
    b.set_region_results(l_port, &po)?;
    let lam_port = b.emit_lambda(entry, l_port, 1, 1, &[], ff.clone(), sp)?.1;
    let (l_unk, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(EdgeFact::unknown())])?;
    let uv = b
        .emit_const(
            l_unk,
            ConstVal::Int(zed_num::Int::from(0)),
            EdgeFact::unknown(),
            sp,
        )?
        .1;
    b.set_region_results(l_unk, &[uv])?;
    let lam_unk = b.emit_lambda(entry, l_unk, 1, 1, &[], ff.clone(), sp)?.1;
    let (l2, l2p) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(ff.clone()), ParamSpec::new(ff.clone())],
    )?;
    b.set_region_results(l2, &[l2p[0]])?;
    let lam2 = b.emit_lambda(entry, l2, 2, 1, &[], ff.clone(), sp)?.1;
    let (n_multi, _) = b.emit_node(
        entry,
        NodeKind::Prim(PrimOp::Reindex),
        &[c_tag, lam2],
        &[ff.clone(), ff.clone()],
        sp,
    )?;
    let (n_re, _) = b.emit_prim(entry, PrimOp::Reindex, &[c_tag, lam2], ff.clone(), sp)?;
    let (n_di, _) = b.emit_prim(entry, PrimOp::Discard, &[c_tag, lam2], ff.clone(), sp)?;
    let (n_gr, _) = b.emit_prim(entry, PrimOp::Group, &[c_tag, lam2], ff.clone(), sp)?;
    let (n_wm, _) = b.emit_prim(
        entry,
        PrimOp::CollPartWin,
        &[c_tag, c_tag, lam2, v_none],
        ff,
        sp,
    )?;
    b.set_region_results(entry, &[c_tag])?;
    let m = b.finish();
    let idx = VerifyIndex::build(&m);
    let ctx = FuseCheckContext::default();
    assert!(analyze_high_node(&m, &idx, &ctx, entry, n_multi, 0, PrimOp::Reindex, 0).is_err());
    assert!(analyze_high_node(&m, &idx, &ctx, entry, n_re, 0, PrimOp::Reindex, 0).is_err());
    assert!(analyze_high_node(&m, &idx, &ctx, entry, n_di, 0, PrimOp::Discard, 0).is_err());
    assert!(analyze_high_node(&m, &idx, &ctx, entry, n_gr, 0, PrimOp::Group, 0).is_err());
    assert!(analyze_high_where_map(&m, &idx, &[c0], 0).is_err());
    assert!(analyze_high_where_map(&m, &idx, &[c9, c0, lam_ok, v_none], 0).is_err());
    assert!(analyze_high_where_map(&m, &idx, &[c_tag, c0, lam_ok, c0], 0).is_err());
    assert!(analyze_high_where_map(&m, &idx, &[c_tag, c_tag, lam2, v_none], 0).is_ok());
    assert!(analyze_high_where_map(&m, &idx, &[c_tag, c_tag, lam_err, v_none], 0).is_err());
    assert!(analyze_high_where_map(&m, &idx, &[c_tag, c_tag, lam_port, v_none], 0).is_err());
    assert!(callee_lambda_body_of(&m, &idx, call_v).is_none());
    assert!(callee_lambda_body_of(&m, &idx, c0).is_none());
    assert!(lambda_where_map_safe(&m, &idx, lam_ok, none_s));
    assert!(!lambda_where_map_safe(&m, &idx, c0, none_s));
    assert!(!lambda_where_map_safe(&m, &idx, lam_unk, none_s));
    assert!(value_outside_regions(&m, lps[0], &[entry]));
    assert!(!value_outside_regions(&m, lps[0], &[l_ok]));
    assert!(!value_outside_regions(&m, ValueId(9999), &[entry]));
    let hn = analyze_high_node(&m, &idx, &ctx, entry, n_wm, 0, PrimOp::CollPartWin, 0)
        .expect("whereMap node must analyze");
    let mut m2 = m.clone();
    if let Some(ef) = m2.edge_facts.get_mut(c_tag.index()) {
        ef.ty = ZirType::Array(Box::new(ZirType::Int));
    }
    let mut chain = VerticalChain {
        root_src: c_tag,
        stages: Vec::new(),
        producer_nodes: vec![n_wm],
        layout: LayoutFlags::none(),
        index_preserving: true,
        key_valid: true,
        order_preserving: true,
        first_reordering: None,
        may_shrink_to_empty: false,
    };
    let mut batch = EditBatch::new(&m2);
    assert!(emit_vertical_high(&mut m2, &idx, &hn, &mut chain, &mut batch, 0).is_err());
    Ok(())
}

#[test]
fn cov_verify_prune_unwrap_and_branches() -> Result<(), ZirError> {
    let mut intr = Interner::new();
    let (sp, ff, bf) = (
        Span::synthetic(),
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let mut b = ModuleBuilder::new();
    let (_, e, _) = b.begin_function(intr.intern("u"), &[], true, sp)?;
    let vi = b
        .emit_const(e, ConstVal::Int(zed_num::Int::from(1)), ff.clone(), sp)?
        .1;
    let vu = b
        .emit_const(
            e,
            ConstVal::Int(zed_num::Int::from(2)),
            EdgeFact::unknown(),
            sp,
        )?
        .1;
    let su = b.emit_prim(e, PrimOp::IsAnyAtom, &[vu], bf.clone(), sp)?.1;
    let s1 = b.emit_prim(e, PrimOp::IsAnyAtom, &[vi], bf.clone(), sp)?.1;
    let s2 = b.emit_prim(e, PrimOp::IsAnyAtom, &[vi], bf.clone(), sp)?.1;
    let s3 = b.emit_prim(e, PrimOp::IsAnyAtom, &[vi], bf, sp)?.1;
    let (f1, t1) = (
        mk_br(&mut b, vi, &ff, false)?,
        mk_br(&mut b, vi, &ff, false)?,
    );
    let (f2, t2) = (
        mk_br(&mut b, vi, &ff, false)?,
        mk_br(&mut b, vi, &ff, true)?,
    );
    let (f3, t3) = (
        mk_br(&mut b, vi, &ff, true)?,
        mk_br(&mut b, vi, &ff, false)?,
    );
    let (f4, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (r1, r2) = (
        mk_br(&mut b, vi, &ff, false)?,
        mk_br(&mut b, vi, &ff, false)?,
    );
    let (r3, r4) = (
        mk_br(&mut b, vi, &ff, false)?,
        mk_br(&mut b, vi, &ff, false)?,
    );
    let _ = b.emit_gamma(f4, s3, &[], &[r1, r2], std::slice::from_ref(&ff), sp)?;
    let _ = b.emit_gamma(f4, s3, &[], &[r3, r4], std::slice::from_ref(&ff), sp)?;
    b.set_region_results(f4, &[vi])?;
    let t4 = mk_br(&mut b, vi, &ff, false)?;
    let mut gs = Vec::new();
    for (sel, brs) in [
        (su, [f1, t1]),
        (s1, [f2, t2]),
        (s2, [f3, t3]),
        (s3, [f4, t4]),
    ] {
        gs.push(
            b.emit_gamma(e, sel, &[], &brs, std::slice::from_ref(&ff), sp)?
                .0,
        );
    }
    b.set_region_results(e, &[vi])?;
    let m = b.finish();
    let idx = VerifyIndex::build(&m);
    for g in gs {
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
    assert!(validate_guarded_branches(&m, &[RegionId(9999), f1], &[s2], &[vi], vi, 0).is_err());
    assert!(validate_guarded_branches(&m, &[f1, t1], &[s2, vu], &[vi], vi, 0).is_err());
    assert!(validate_guarded_branches(&m, &[f1, t1], &[s2, vi], &[vi], vi, 0).is_err());
    Ok(())
}
