//! Wide-varint codec truncation and additional replay branch coverage tests
//! for `InlineCert` and `SroaCert`.

use zed_intern::Interner;
use zed_span::Span;
use zed_verify::{
    InlineCheckError, InlineSiteCert, SroaCheckError, SroaSiteCert, SroaSiteKind, SroaSlotMap,
    build_inline_cert, build_sroa_cert, verify_inline_cert, verify_sroa_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, NodeId, ParamSpec, PrimOp, RegionKind, ValueId,
    ZirType,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn sp() -> Span {
    Span::synthetic()
}

#[test]
fn inline_and_sroa_final_replay_lines() -> TestRes {
    let mut interner = Interner::new();
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let f_main = interner.intern("main");
    let atom = interner.intern("err_z");
    let rec_ty = ZirType::Record(vec![(fx, ZirType::Int), (fy, ZirType::Int)]);

    // 1. inline_check_replay: out-of-bounds spliced_nodes & arg_values & Unknown return type.
    let mut ib = ModuleBuilder::new();
    let (cf, cr, cp) = ib.begin_function(
        fx,
        &[ParamSpec {
            name: Some(fx),
            fact: EdgeFact::typed(ZirType::Int),
        }],
        false,
        sp(),
    )?;
    let (_, c1) = ib.emit_const(
        cr,
        ConstVal::Int(1i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, ca) = ib.emit_prim(
        cr,
        PrimOp::Add,
        &[cp[0], c1],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    ib.set_region_results(cr, &[ca])?;
    let (mf, mr, mp) = ib.begin_function(
        f_main,
        &[ParamSpec {
            name: Some(fx),
            fact: EdgeFact::typed(ZirType::Int),
        }],
        true,
        sp(),
    )?;
    let (cnid, couts) = ib.emit_apply(
        mr,
        ApplyTarget::Direct(cf),
        &[mp[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;
    ib.set_region_results(mr, &[couts[0]])?;
    let mut bm = ib.finish();
    bm.entry = Some(mf);

    let s_oob = InlineSiteCert {
        caller_func: mf,
        callee_func: cf,
        call_node: cnid,
        caller_region: mr,
        caller_cryptosafe: false,
        callee_cryptosafe: false,
        caller_fuel: None,
        callee_fuel: None,
        callee_noinline: false,
        arg_values: vec![ValueId(99)],
        return_values: vec![couts[0]],
        spliced_nodes: vec![NodeId(99)],
        value_map: vec![],
        region_map: vec![(cr, mr)],
        preserved_failure_atoms: vec![],
    };
    let c_oob = build_inline_cert(&bm, &bm, vec![s_oob], &interner)?;
    assert!(matches!(
        verify_inline_cert(&bm, &bm, &c_oob, &interner),
        Err(InlineCheckError::InvalidSiteId { .. })
    ));

    // 2. sroa_check_replay: Gamma branch returning Const (not RecordMake) + RecordMake with non-Atom key.
    let mut sb = ModuleBuilder::new();
    let (sfid, sreg, sparams) = sb.begin_function(
        f_main,
        &[
            ParamSpec {
                name: Some(fx),
                fact: EdgeFact::typed(ZirType::Bool),
            },
            ParamSpec {
                name: Some(fy),
                fact: EdgeFact::typed(ZirType::Int),
            },
        ],
        true,
        sp(),
    )?;
    let (br0, _) = sb.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec {
            name: Some(fy),
            fact: EdgeFact::typed(ZirType::Int),
        }],
    )?;
    let (_, k_int) = sb.emit_const(
        br0,
        ConstVal::Int(1i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    sb.set_region_results(br0, &[k_int])?;
    let (br1, _) = sb.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec {
            name: Some(fy),
            fact: EdgeFact::typed(ZirType::Int),
        }],
    )?;
    let (_, k_int1) = sb.emit_const(
        br1,
        ConstVal::Int(2i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    sb.set_region_results(br1, &[k_int1])?;
    let (gnid, gout) = sb.emit_gamma(
        sreg,
        sparams[0],
        &[sparams[1]],
        &[br0, br1],
        &[EdgeFact::typed(rec_ty.clone())],
        sp(),
    )?;
    let (_, k_not_atom) = sb.emit_const(
        sreg,
        ConstVal::Int(7i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (mk_bad, r_bad) = sb.emit_prim(
        sreg,
        PrimOp::RecordMake,
        &[k_not_atom, sparams[1]],
        EdgeFact::typed(rec_ty.clone()),
        sp(),
    )?;
    let (mk_param_key, r_pkey) = sb.emit_prim(
        sreg,
        PrimOp::RecordMake,
        &[sparams[1], sparams[1]],
        EdgeFact::typed(rec_ty),
        sp(),
    )?;
    sb.set_region_results(sreg, &[r_bad])?;
    let mut sm = sb.finish();
    sm.entry = Some(sfid);

    // Gamma branch returning Const (not RecordMake) -> SourceKindMismatch.
    let sg = SroaSiteCert {
        kind: SroaSiteKind::GammaRecordSplit,
        region: sreg,
        source_node: gnid,
        record_value: gout[0],
        slots: vec![SroaSlotMap {
            field_sym: fx,
            field_index: 0,
            orig_value: sparams[1],
            scalar_value: sparams[1],
        }],
        folded_gets: vec![],
        preserved_failure_atoms: vec![],
    };
    let cg = build_sroa_cert(&sm, &sm, vec![sg], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&sm, &sm, &cg, &interner),
        Err(SroaCheckError::SourceKindMismatch { .. })
    ));

    // RecordMake with non-Atom key -> FieldIndexOrSymbolMismatch (hits const_atom _ => None).
    let smk = SroaSiteCert {
        kind: SroaSiteKind::DirectRecordMake,
        region: sreg,
        source_node: mk_bad,
        record_value: r_bad,
        slots: vec![SroaSlotMap {
            field_sym: fx,
            field_index: 0,
            orig_value: sparams[1],
            scalar_value: sparams[1],
        }],
        folded_gets: vec![],
        preserved_failure_atoms: vec![atom],
    };
    let cmk = build_sroa_cert(&sm, &sm, vec![smk.clone()], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&sm, &sm, &cmk, &interner),
        Err(SroaCheckError::FieldIndexOrSymbolMismatch { .. })
    ));
    let mut smk2 = smk;
    smk2.source_node = mk_param_key;
    smk2.record_value = r_pkey;
    let cmk2 = build_sroa_cert(&sm, &sm, vec![smk2], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&sm, &sm, &cmk2, &interner),
        Err(SroaCheckError::FieldIndexOrSymbolMismatch { .. })
    ));

    // inline_check_replay: duplicate entry in region_map -> StructuralBodyMismatch.
    let s_dup_rmap = InlineSiteCert {
        caller_func: mf,
        callee_func: cf,
        call_node: cnid,
        caller_region: mr,
        caller_cryptosafe: false,
        callee_cryptosafe: false,
        caller_fuel: None,
        callee_fuel: None,
        callee_noinline: false,
        arg_values: vec![mp[0]],
        return_values: vec![couts[0]],
        spliced_nodes: vec![],
        value_map: vec![(cp[0], mp[0])],
        region_map: vec![(cr, mr), (cr, mr)],
        preserved_failure_atoms: vec![],
    };
    let c_dup_rmap = build_inline_cert(&bm, &bm, vec![s_dup_rmap], &interner)?;
    assert!(matches!(
        verify_inline_cert(&bm, &bm, &c_dup_rmap, &interner),
        Err(InlineCheckError::StructuralBodyMismatch { .. })
    ));

    // sroa_check_replay: ThetaRecordState on non-Theta node with matching record_value -> SourceKindMismatch.
    let s_theta_bad = SroaSiteCert {
        kind: SroaSiteKind::ThetaRecordState,
        region: sreg,
        source_node: mk_bad,
        record_value: r_bad,
        slots: vec![SroaSlotMap {
            field_sym: fx,
            field_index: 0,
            orig_value: sparams[1],
            scalar_value: sparams[1],
        }],
        folded_gets: vec![],
        preserved_failure_atoms: vec![],
    };
    let c_tb = build_sroa_cert(&sm, &sm, vec![s_theta_bad], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&sm, &sm, &c_tb, &interner),
        Err(SroaCheckError::SourceKindMismatch { .. })
    ));

    // sroa_check_replay: GammaRecordSplit where after.nodes[source_node] is not a Gamma -> SourceKindMismatch.
    let mut gb = ModuleBuilder::new();
    let rec_ty2 = ZirType::Record(vec![(fx, ZirType::Int)]);
    let (gfid, greg, gparams) = gb.begin_function(
        f_main,
        &[
            ParamSpec {
                name: Some(fx),
                fact: EdgeFact::typed(ZirType::Bool),
            },
            ParamSpec {
                name: Some(fy),
                fact: EdgeFact::typed(ZirType::Int),
            },
        ],
        true,
        sp(),
    )?;
    let (gbr0, gbp0) = gb.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec {
            name: Some(fy),
            fact: EdgeFact::typed(ZirType::Int),
        }],
    )?;
    let (_, gk0) = gb.emit_const(
        gbr0,
        ConstVal::Atom(fx),
        EdgeFact::typed(ZirType::Atom(Some(fx))),
        sp(),
    )?;
    let (_, gr0) = gb.emit_prim(
        gbr0,
        PrimOp::RecordMake,
        &[gk0, gbp0[0]],
        EdgeFact::typed(rec_ty2.clone()),
        sp(),
    )?;
    gb.set_region_results(gbr0, &[gr0])?;
    let (gbr1, gbp1) = gb.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec {
            name: Some(fy),
            fact: EdgeFact::typed(ZirType::Int),
        }],
    )?;
    let (_, gk1) = gb.emit_const(
        gbr1,
        ConstVal::Atom(fx),
        EdgeFact::typed(ZirType::Atom(Some(fx))),
        sp(),
    )?;
    let (_, gr1) = gb.emit_prim(
        gbr1,
        PrimOp::RecordMake,
        &[gk1, gbp1[0]],
        EdgeFact::typed(rec_ty2.clone()),
        sp(),
    )?;
    gb.set_region_results(gbr1, &[gr1])?;
    let (ggnid, ggout) = gb.emit_gamma(
        greg,
        gparams[0],
        &[gparams[1]],
        &[gbr0, gbr1],
        &[EdgeFact::typed(rec_ty2)],
        sp(),
    )?;
    gb.set_region_results(greg, &[gparams[1]])?;
    let mut gm = gb.finish();
    gm.entry = Some(gfid);
    let mut gba = ModuleBuilder::new();
    let (afid, areg, aparams) = gba.begin_function(
        f_main,
        &[
            ParamSpec {
                name: Some(fx),
                fact: EdgeFact::typed(ZirType::Bool),
            },
            ParamSpec {
                name: Some(fy),
                fact: EdgeFact::typed(ZirType::Int),
            },
        ],
        true,
        sp(),
    )?;
    for _ in 0..=ggnid.0 {
        let _ = gba.emit_const(
            areg,
            ConstVal::Int(0i64.into()),
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?;
    }
    gba.set_region_results(areg, &[aparams[1]])?;
    let mut gm_after = gba.finish();
    gm_after.entry = Some(afid);
    let s_g_after = SroaSiteCert {
        kind: SroaSiteKind::GammaRecordSplit,
        region: greg,
        source_node: ggnid,
        record_value: ggout[0],
        slots: vec![SroaSlotMap {
            field_sym: fx,
            field_index: 0,
            orig_value: gparams[1],
            scalar_value: gparams[1],
        }],
        folded_gets: vec![],
        preserved_failure_atoms: vec![],
    };
    let c_ga = build_sroa_cert(&gm, &gm_after, vec![s_g_after], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&gm, &gm_after, &c_ga, &interner),
        Err(SroaCheckError::SourceKindMismatch { .. })
    ));
    Ok(())
}
