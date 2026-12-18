use super::*;

#[test]
fn cov_opt_remaining_branches_closure() -> Result<(), ZirError> {
    use super::super::super::FuseConfig;
    use super::super::super::analyze::HighOp;
    use super::super::super::analyze_loop::{
        acc_used_only_at_sites, acc_used_only_structurally, body_uses_idx_outside_skip,
        extract_theta_fold_plans,
    };
    use super::super::super::guards::{apply_is_fuse_safe, prim_is_fuse_safe, proved_positive_int};

    let mut intr = Interner::new();
    let none_s = intr.intern("none");
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let none_f = EdgeFact::typed(ZirType::Atom(Some(none_s)));

    let mut b = ModuleBuilder::new();
    let (pure_fid, pure_r, pure_p) = b.begin_function(
        intr.intern("pure_id"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    b.set_region_results(pure_r, &[pure_p[0]])?;

    let (_, e, ep) = b.begin_function(
        intr.intern("cov2"),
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
    let c5 = b
        .emit_const(e, ConstVal::Int(zed_num::Int::from(5)), int_f.clone(), sp)?
        .1;
    let arr1 = b
        .emit_prim(e, PrimOp::ArrayMake, &[c1], arr_f.clone(), sp)?
        .1;
    let arr1_len = b
        .emit_prim(e, PrimOp::ArrayLen, &[arr1], int_f.clone(), sp)?
        .1;
    let (div_n, _) = b.emit_prim(e, PrimOp::Div, &[c5, c1], int_f.clone(), sp)?;
    let (dir_n, _) = b.emit_apply(
        e,
        ApplyTarget::Direct(pure_fid),
        &[c1],
        std::slice::from_ref(&int_f),
        sp,
    )?;

    // Test unwrap_non_atom_guards with Const + ArrayLen + 2 gammas in false_br using fresh bc
    let bc = b.emit_const(e, ConstVal::Bool(true), bool_f.clone(), sp)?.1;
    let sel = b
        .emit_prim(e, PrimOp::IsAnyAtom, &[c0], bool_f.clone(), sp)?
        .1;
    let (f_two, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let _fc = b
        .emit_const(
            f_two,
            ConstVal::Int(zed_num::Int::from(2)),
            int_f.clone(),
            sp,
        )?
        .1;
    let _fl = b
        .emit_prim(f_two, PrimOp::ArrayLen, &[xs], int_f.clone(), sp)?
        .1;
    let (g1a, g1b) = (
        mk_br(&mut b, c0, &int_f, false)?,
        mk_br(&mut b, c0, &int_f, false)?,
    );
    let (g2a, g2b) = (
        mk_br(&mut b, c0, &int_f, false)?,
        mk_br(&mut b, c0, &int_f, false)?,
    );
    let _ = b.emit_gamma(
        f_two,
        bc,
        &[],
        &[g1a, g1b],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let _ = b.emit_gamma(
        f_two,
        bc,
        &[],
        &[g2a, g2b],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(f_two, &[c0])?;
    let t_two = mk_br(&mut b, c0, &int_f, false)?;
    let (g_two, _) = b.emit_gamma(
        e,
        sel,
        &[],
        &[f_two, t_two],
        std::slice::from_ref(&int_f),
        sp,
    )?;

    // Test body_uses_idx_outside_skip + acc_used_only_structurally/at_sites + right fold plan
    let (tb, tbp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let lp0 = b.emit_load_param(tb, 0, int_f.clone(), sp)?.1;
    let (cb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(cb1, &[lp0])?;
    let (cb2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(cb2, &[tbp[1]])?;
    let _cg = b.emit_gamma(tb, bc, &[], &[cb1, cb2], std::slice::from_ref(&int_f), sp)?;
    let right_add = b
        .emit_prim(tb, PrimOp::Add, &[c1, tbp[1]], int_f.clone(), sp)?
        .1;
    b.set_region_results(tb, &[bc, lp0, right_add])?;
    let _ = b.emit_theta(e, tb, &[c0, c0], &[int_f.clone(), int_f.clone()], sp)?;

    // Shrinking WhereMap(1) -> WhereMap(2) -> Theta so emit_vertical rejects !key_valid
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
    let (l1r, l1p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(l1r, &[l1p[0]])?;
    let lam1 = b.emit_lambda(e, l1r, 1, 1, &[], int_f.clone(), sp)?.1;
    let (l2r, l2p) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let s2 = b
        .emit_prim(l2r, PrimOp::Add, &[l2p[0], l2p[1]], int_f.clone(), sp)?
        .1;
    b.set_region_results(l2r, &[s2])?;
    let lam2 = b.emit_lambda(e, l2r, 2, 1, &[], int_f.clone(), sp)?.1;
    let wm_a = b
        .emit_prim(
            e,
            PrimOp::CollPartWin,
            &[c_wm1, xs, lam1, v_none],
            arr_f.clone(),
            sp,
        )?
        .1;
    let wm_b = b
        .emit_prim(
            e,
            PrimOp::CollPartWin,
            &[c_wm2, wm_a, lam2, v_none],
            arr_f,
            sp,
        )?
        .1;
    let len_b = b
        .emit_prim(e, PrimOp::ArrayLen, &[wm_b], int_f.clone(), sp)?
        .1;
    let gt0 = b
        .emit_prim(e, PrimOp::Gt, &[len_b, c0], bool_f.clone(), sp)?
        .1;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[c0])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb2, tbp2) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let el = b
        .emit_prim(tb2, PrimOp::ArrayGet, &[wm_b, tbp2[0]], int_f.clone(), sp)?
        .1;
    let an = b
        .emit_prim(tb2, PrimOp::Add, &[tbp2[1], el], int_f.clone(), sp)?
        .1;
    let in_ = b
        .emit_prim(tb2, PrimOp::Add, &[tbp2[0], c1], int_f.clone(), sp)?
        .1;
    let cn = b.emit_prim(tb2, PrimOp::Lt, &[in_, len_b], bool_f, sp)?.1;
    b.set_region_results(tb2, &[cn, in_, an])?;
    let to = b
        .emit_theta(lb, tb2, &[c0, c0], &[int_f.clone(), int_f.clone()], sp)?
        .1;
    b.set_region_results(lb, &[to[1]])?;
    let g_main = b
        .emit_gamma(e, gt0, &[], &[eb, lb], std::slice::from_ref(&int_f), sp)?
        .1[0];
    b.set_region_results(e, &[g_main])?;

    let m = b.finish();
    let idx = ModuleIndex::build(&m);
    let cfg = FuseConfig::default();

    assert!(proved_positive_int(&m, &idx, c5));
    assert!(proved_positive_int(&m, &idx, arr1_len));
    assert_eq!(crate::laws::guards::proved_nonzero_int(&m, &idx, c0), None);
    assert!(prim_is_fuse_safe(&m, &idx, div_n, PrimOp::Div));
    assert!(apply_is_fuse_safe(
        &m,
        &idx,
        dir_n,
        ApplyTarget::Direct(pure_fid)
    ));
    if let Some(zed_zir::Node {
        kind: NodeKind::Gamma { branches },
        ..
    }) = m.nodes.get(g_two)
    {
        assert_eq!(
            unwrap_non_atom_guards(&m, &idx, g_two, *branches).inner_gamma,
            g_two
        );
    }
    assert!(body_uses_idx_outside_skip(&m, tb, tbp[0], &[]));
    assert!(!acc_used_only_structurally(
        &m,
        RegionId(9999),
        tbp[1],
        None,
        None,
        None
    ));
    assert!(!acc_used_only_structurally(
        &m, tb, tbp[1], None, None, None
    ));
    assert!(!acc_used_only_at_sites(
        &m,
        RegionId(9999),
        tbp[1],
        &[],
        None
    ));
    assert!(!acc_used_only_at_sites(&m, tb, tbp[1], &[], None));
    assert!(extract_theta_fold_plans(&m, &idx, &cfg, RegionId(9999), &[], &[], &[]).is_empty());
    let plans = extract_theta_fold_plans(&m, &idx, &cfg, tb, &[tbp[1]], &[c0], &[right_add]);
    assert_eq!(plans.len(), 1);
    assert!(
        HighOp::WhereMap {
            src: xs,
            map_fn: lam1,
            map_arity: 1,
            skip_sym: none_s,
        }
        .consumer_builder_kind()
        .is_none()
    );
    assert!(
        HighOp::PrefixScan {
            src: xs,
            step_fn: lam2,
            init: c0,
            exclusive: false,
        }
        .consumer_builder_kind()
        .is_some()
    );
    assert!(
        HighOp::Group {
            src: xs,
            key_fn: lam1,
            key_arity: 1,
        }
        .consumer_builder_kind()
        .is_some()
    );
    let _ = super::super::super::fuse_module(&m, &intr, &cfg).expect("fuse_module");
    Ok(())
}
