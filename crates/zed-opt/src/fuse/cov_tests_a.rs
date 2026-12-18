use super::*;

#[test]
fn cov_where_map_guards_and_factory_branches() -> Result<(), ZirError> {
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
    let sp = Span::synthetic();
    let ff = EdgeFact::typed(ZirType::Int);
    let mut pos_f = EdgeFact::typed(ZirType::Int);
    pos_f.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        zed_num::Int::from(1),
        zed_num::Int::from(7),
    )));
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
    let c2 = b
        .emit_const(entry, ConstVal::Int(zed_num::Int::from(2)), pos_f, sp)?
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
    let m_out = b
        .emit_prim(l_ok, PrimOp::Mod, &[lps[0], c2], ff.clone(), sp)?
        .1;
    let (nb, nps) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(ff.clone())])?;
    b.set_region_results(nb, &nps)?;
    let _nested = b.emit_lambda(l_ok, nb, 1, 1, &[], ff.clone(), sp)?.1;
    b.set_region_results(l_ok, &[m_out])?;
    let lam_ok = b.emit_lambda(entry, l_ok, 1, 1, &[], ff.clone(), sp)?.1;
    let (l_err, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(ff.clone())])?;
    b.set_region_results(l_err, &[v_err])?;
    let lam_err = b.emit_lambda(entry, l_err, 1, 1, &[], ff.clone(), sp)?.1;
    let (l_port, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(ff.clone())])?;
    let (pn, po) = b.emit_port_call(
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
    let _ = b.emit_prim(entry, PrimOp::Reindex, &[c0, lam_ok], ff.clone(), sp)?;
    let _ = b.emit_prim(entry, PrimOp::SeqSort, &[c0, c0, lam_ok], ff, sp)?;
    b.set_region_results(entry, &[c0])?;
    let m = b.finish();
    let idx = ModuleIndex::build(&m);
    assert!(fuse_region_cannot_fail(&m, &idx, l_ok));
    assert!(!fuse_region_cannot_fail(&m, &idx, l_port));
    assert!(is_node_directly_impure(&m, pn));
    assert!(analyze_high_where_map(&m, &idx, &[c0]).is_none());
    assert!(analyze_high_where_map(&m, &idx, &[c9, c0, lam_ok, v_none]).is_none());
    assert!(analyze_high_where_map(&m, &idx, &[c0, c0, lam_ok, c0]).is_none());
    assert!(analyze_high_where_map(&m, &idx, &[c_tag, c0, lam2, v_none]).is_some());
    assert!(callee_lambda_body_of(&m, &idx, call_v).is_none());
    assert!(callee_lambda_body_of(&m, &idx, c0).is_none());
    assert!(lambda_where_map_safe(&m, &idx, lam_ok, none_s));
    assert!(!lambda_where_map_safe(&m, &idx, c0, none_s));
    assert!(!lambda_where_map_safe(&m, &idx, lam_err, none_s));
    assert!(!lambda_where_map_safe(&m, &idx, lam_port, none_s));
    assert!(!lambda_where_map_safe(&m, &idx, lam_unk, none_s));
    assert!(value_outside_regions(&m, lps[0], &[entry]));
    assert!(!value_outside_regions(&m, lps[0], &[l_ok]));
    assert!(!value_outside_regions(&m, ValueId(9999), &[entry]));
    Ok(())
}

#[test]
fn cov_unwrap_non_atom_guards_rejections() -> Result<(), ZirError> {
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
    let idx = ModuleIndex::build(&m);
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
    Ok(())
}

#[test]
fn cov_guards_and_analyze_high_closure() -> Result<(), ZirError> {
    use super::super::super::FuseConfig;
    use super::super::super::analyze_high::try_analyze_high_node;
    use super::super::super::guards::{prim_is_fuse_safe, region_is_fuse_safe};
    use zed_zir::{
        EmptyLevelPolicy, LineageTransform, NodeId, NodeRemapInfo, RemapMoveKind, ZirRemapOp,
    };

    let mut intr = Interner::new();
    let (sp, ff, bf) = (
        Span::synthetic(),
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let mut b = ModuleBuilder::new();
    let (f_const_id, f_const_r, _) = b.begin_function(intr.intern("fc"), &[], true, sp)?;
    let fc_v = b
        .emit_const(
            f_const_r,
            ConstVal::Int(zed_num::Int::from(7)),
            ff.clone(),
            sp,
        )?
        .1;
    b.set_region_results(f_const_r, &[fc_v])?;
    let (_, e, _) = b.begin_function(intr.intern("u"), &[], true, sp)?;
    let c5 = b
        .emit_const(e, ConstVal::Int(zed_num::Int::from(5)), ff.clone(), sp)?
        .1;
    let c1 = b
        .emit_const(e, ConstVal::Int(zed_num::Int::from(1)), ff.clone(), sp)?
        .1;
    let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(ff.clone())])?;
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb1, &[lp[0]])?;
    let (gb2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(gb2, &[lp[0]])?;
    let bc = b.emit_const(lb, ConstVal::Bool(true), bf, sp)?.1;
    let g_out = b
        .emit_gamma(lb, bc, &[], &[gb1, gb2], std::slice::from_ref(&ff), sp)?
        .1[0];
    let (nb, np) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(ff.clone())])?;
    b.set_region_results(nb, &np)?;
    let _nl = b.emit_lambda(lb, nb, 1, 1, &[], ff.clone(), sp)?;
    b.set_region_results(lb, &[g_out])?;
    let lam_ok = b.emit_lambda(e, lb, 1, 1, &[], ff.clone(), sp)?.1;
    let (lp_r, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(ff.clone())])?;
    let (_, po) = b.emit_port_call(
        lp_r,
        intr.intern("io"),
        PortOp::Read,
        &[],
        std::slice::from_ref(&ff),
        sp,
    )?;
    b.set_region_results(lp_r, &po)?;
    let lam_port = b.emit_lambda(e, lp_r, 1, 1, &[], ff.clone(), sp)?.1;
    let err_s = intr.intern("err");
    let skip_s = intr.intern("none");
    let (la_r, lap) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(ff.clone())])?;
    let av = b
        .emit_const(
            la_r,
            ConstVal::Atom(err_s),
            EdgeFact::typed(ZirType::Atom(Some(err_s))),
            sp,
        )?
        .1;
    let _ = av;
    b.set_region_results(la_r, &[lap[0]])?;
    let lam_atom = b.emit_lambda(e, la_r, 1, 1, &[], ff.clone(), sp)?.1;
    let (lt_r, ltp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(ff.clone())])?;
    let (itb, itp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(ff.clone())])?;
    b.set_region_results(itb, &itp)?;
    let _it = b.emit_theta(lt_r, itb, &[ltp[0]], std::slice::from_ref(&ff), sp)?;
    b.set_region_results(lt_r, &[ltp[0]])?;
    let lam_theta = b.emit_lambda(e, lt_r, 1, 1, &[], ff.clone(), sp)?.1;
    let (f_ext, f_ext_r, _) = b.begin_function(intr.intern("fe"), &[], true, sp)?;
    b.set_region_results(f_ext_r, &[lam_ok])?;
    let (f_par, f_par_r, f_par_p) =
        b.begin_function(intr.intern("fp"), &[ParamSpec::new(ff.clone())], true, sp)?;
    b.set_region_results(f_par_r, &[f_par_p[0]])?;
    let call_fe = b
        .emit_apply(
            e,
            ApplyTarget::Direct(f_ext),
            &[],
            std::slice::from_ref(&ff),
            sp,
        )?
        .1[0];
    let call_fp = b
        .emit_apply(
            e,
            ApplyTarget::Direct(f_par),
            &[c1],
            std::slice::from_ref(&ff),
            sp,
        )?
        .1[0];
    let call_bad = b
        .emit_apply(
            e,
            ApplyTarget::Direct(zed_zir::FuncId(9999)),
            &[],
            std::slice::from_ref(&ff),
            sp,
        )?
        .1[0];
    let lam_bad_r = b
        .emit_lambda(e, RegionId(9999), 1, 1, &[], ff.clone(), sp)?
        .1;
    let (n_re, _) = b.emit_prim(e, PrimOp::Reindex, &[c1, lam_ok], ff.clone(), sp)?;
    let (n_ss, _) = b.emit_prim(e, PrimOp::SeqSort, &[c1, c1, lam_ok], ff.clone(), sp)?;
    let c0_g = b
        .emit_const(e, ConstVal::Int(zed_num::Int::from(0)), ff.clone(), sp)?
        .1;
    let (n_mod, _) = b.emit_prim(e, PrimOp::Mod, &[c1, c0_g], ff.clone(), sp)?;
    let (n_mod_ok, _) = b.emit_prim(e, PrimOp::Mod, &[c1, c5], ff.clone(), sp)?;
    let (n_zout, _) = b.emit_node(e, NodeKind::Prim(PrimOp::Group), &[c1, lam_ok], &[], sp)?;
    let (n_grp, _) = b.emit_prim(e, PrimOp::Group, &[c1], ff.clone(), sp)?;
    let call_fc = b
        .emit_apply(
            e,
            ApplyTarget::Direct(f_const_id),
            &[],
            std::slice::from_ref(&ff),
            sp,
        )?
        .1[0];
    b.set_region_results(e, &[c1])?;
    let mut m = b.finish();
    m.remaps.push(NodeRemapInfo {
        node: n_re,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    m.remaps.push(NodeRemapInfo {
        node: n_grp,
        op: ZirRemapOp::Group,
        cert: None,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    let idx = ModuleIndex::build(&m);
    assert!(prim_is_fuse_safe(&m, &idx, n_re, PrimOp::Reindex));
    assert!(prim_is_fuse_safe(&m, &idx, n_ss, PrimOp::SeqSort));
    assert!(!prim_is_fuse_safe(&m, &idx, n_mod, PrimOp::Mod));
    assert!(prim_is_fuse_safe(&m, &idx, n_mod_ok, PrimOp::Mod));
    assert!(!region_is_fuse_safe(&m, &idx, lp_r, &[], &[], None));
    assert!(callee_lambda_body_of(&m, &idx, lp[0]).is_none());
    assert!(callee_lambda_body_of(&m, &idx, call_fc).is_none());
    assert!(lambda_where_map_safe(&m, &idx, lam_ok, skip_s));
    assert!(!lambda_where_map_safe(&m, &idx, lam_port, skip_s));
    assert!(!lambda_where_map_safe(&m, &idx, lam_atom, skip_s));
    assert!(!lambda_where_map_safe(&m, &idx, lam_theta, skip_s));
    assert!(!lambda_where_map_safe(&m, &idx, lam_bad_r, skip_s));
    assert!(callee_lambda_body_of(&m, &idx, call_fe).is_none());
    assert!(callee_lambda_body_of(&m, &idx, call_fp).is_none());
    assert!(callee_lambda_body_of(&m, &idx, call_bad).is_none());
    let cfg = FuseConfig::default();
    assert!(try_analyze_high_node(&m, &idx, &cfg, e, n_zout).is_none());
    assert!(try_analyze_high_node(&m, &idx, &cfg, e, n_grp).is_none());
    let mut m2 = m.clone();
    m2.values.push(zed_zir::ValueDef {
        region: e,
        origin: zed_zir::ValueOrigin::NodeOutput {
            node: NodeId(9999),
            index: 0,
        },
        name: None,
    });
    assert!(!value_outside_regions(
        &m2,
        ValueId((m2.values.len() - 1) as u32),
        &[e]
    ));
    Ok(())
}
