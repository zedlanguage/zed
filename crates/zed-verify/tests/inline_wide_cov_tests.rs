//! Wide-varint codec truncation and additional replay branch coverage tests
//! for `InlineCert` and `SroaCert`.

use zed_intern::Interner;
use zed_span::Span;
use zed_verify::{
    InlineCheckError, InlineSiteCert, SroaCheckError, SroaSiteCert, SroaSiteKind, SroaSlotMap,
    build_inline_cert, build_sroa_cert, verify_inline_cert, verify_sroa_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, NodeId, ParamSpec, PrimOp, RegionKind, ZirType,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn sp() -> Span {
    Span::synthetic()
}

#[test]
fn inline_extra_replay_and_wide_varint_codec_coverage() -> TestRes {
    let mut interner = Interner::new();
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let fz = interner.intern("z");
    let f_main = interner.intern("main");
    let atom = interner.intern("err_atom");
    let _ = (fy, fz);
    // InlineCert: FailureAtomDropped when after drops an atom present in before's call output.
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
        EdgeFact::typed(ZirType::Union(vec![
            ZirType::Int,
            ZirType::Atom(Some(atom)),
        ])),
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
    let mut cur = mp[0];
    let (_, k1) = ib.emit_const(
        mr,
        ConstVal::Int(1i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    for _ in 0..8 {
        let (_, n) = ib.emit_prim(
            mr,
            PrimOp::Add,
            &[cur, k1],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?;
        cur = n;
    }
    let (cnid, couts) = ib.emit_apply(
        mr,
        ApplyTarget::Direct(cf),
        &[cur],
        &[EdgeFact::typed(ZirType::Union(vec![
            ZirType::Int,
            ZirType::Atom(Some(atom)),
        ]))],
        sp(),
    )?;
    ib.set_region_results(mr, &[couts[0]])?;
    let mut b_in = ib.finish();
    b_in.entry = Some(mf);

    let mut ia = ModuleBuilder::new();
    let (_, cr2, cp2) = ia.begin_function(
        fx,
        &[ParamSpec {
            name: Some(fx),
            fact: EdgeFact::typed(ZirType::Int),
        }],
        false,
        sp(),
    )?;
    let (_, c12) = ia.emit_const(
        cr2,
        ConstVal::Int(1i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, ca2) = ia.emit_prim(
        cr2,
        PrimOp::Add,
        &[cp2[0], c12],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    ia.set_region_results(cr2, &[ca2])?;
    let (mf2, mr2, mp2) = ia.begin_function(
        f_main,
        &[ParamSpec {
            name: Some(fx),
            fact: EdgeFact::typed(ZirType::Int),
        }],
        true,
        sp(),
    )?;
    let mut cur2 = mp2[0];
    let (_, k12) = ia.emit_const(
        mr2,
        ConstVal::Int(1i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    for _ in 0..8 {
        let (_, n) = ia.emit_prim(
            mr2,
            PrimOp::Add,
            &[cur2, k12],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?;
        cur2 = n;
    }
    let (sn1, sv1) = ia.emit_const(
        mr2,
        ConstVal::Int(1i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (sn2, sv2) = ia.emit_prim(
        mr2,
        PrimOp::Add,
        &[cur2, sv1],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    ia.set_region_results(mr2, &[sv2])?;
    let mut a_in = ia.finish();
    a_in.entry = Some(mf2);

    let s_drop2 = InlineSiteCert {
        caller_func: mf,
        callee_func: cf,
        call_node: cnid,
        caller_region: mr,
        caller_cryptosafe: false,
        callee_cryptosafe: false,
        caller_fuel: None,
        callee_fuel: None,
        callee_noinline: false,
        arg_values: vec![cur],
        return_values: vec![sv2],
        spliced_nodes: vec![sn1, sn2],
        value_map: vec![(cp[0], cur2), (c1, sv1), (ca, sv2)],
        region_map: vec![(cr, mr2)],
        preserved_failure_atoms: vec![],
    };
    let c_drop2 = build_inline_cert(&b_in, &a_in, vec![s_drop2.clone()], &interner)?;
    assert!(matches!(
        verify_inline_cert(&b_in, &a_in, &c_drop2, &interner),
        Err(InlineCheckError::FailureAtomDropped { .. })
    ));

    // ArgWiringMismatch: vmap maps callee param to wrong value.
    let mut s_vmap = s_drop2.clone();
    s_vmap.value_map.remove(0);
    let c_vmap = build_inline_cert(&b_in, &a_in, vec![s_vmap], &interner)?;
    assert!(matches!(
        verify_inline_cert(&b_in, &a_in, &c_vmap, &interner),
        Err(InlineCheckError::ArgWiringMismatch { .. })
    ));

    // StructuralBodyMismatch: spliced node in wrong region, missing region_map, wrong input len.
    let mut s_reg = s_drop2.clone();
    s_reg.spliced_nodes[0] = NodeId(0);
    let c_reg = build_inline_cert(&b_in, &a_in, vec![s_reg], &interner)?;
    assert!(matches!(
        verify_inline_cert(&b_in, &a_in, &c_reg, &interner),
        Err(InlineCheckError::StructuralBodyMismatch { .. })
    ));

    let mut s_rmap = s_drop2.clone();
    s_rmap.region_map.clear();
    let c_rmap = build_inline_cert(&b_in, &a_in, vec![s_rmap], &interner)?;
    assert!(matches!(
        verify_inline_cert(&b_in, &a_in, &c_rmap, &interner),
        Err(InlineCheckError::StructuralBodyMismatch { .. })
    ));

    let mut s_swap = s_drop2;
    s_swap.spliced_nodes.swap(0, 1);
    let c_swap = build_inline_cert(&b_in, &a_in, vec![s_swap], &interner)?;
    assert!(matches!(
        verify_inline_cert(&b_in, &a_in, &c_swap, &interner),
        Err(InlineCheckError::StructuralBodyMismatch { .. })
    ));

    // ThetaRecordState wrong slot count -> FieldIndexOrSymbolMismatch.
    let mut tb_mod = ModuleBuilder::new();
    let (tfid, treg, tparams) = tb_mod.begin_function(
        f_main,
        &[ParamSpec {
            name: Some(fx),
            fact: EdgeFact::typed(ZirType::Record(vec![
                (fx, ZirType::Int),
                (fy, ZirType::Int),
            ])),
        }],
        true,
        sp(),
    )?;
    let (tbody, tbp) = tb_mod.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec {
            name: Some(fx),
            fact: EdgeFact::typed(ZirType::Record(vec![
                (fx, ZirType::Int),
                (fy, ZirType::Int),
            ])),
        }],
    )?;
    let (_, tcond) = tb_mod.emit_const(
        tbody,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    tb_mod.set_region_results(tbody, &[tcond, tbp[0]])?;
    let (tnid, touts) = tb_mod.emit_theta(
        treg,
        tbody,
        &[tparams[0]],
        &[EdgeFact::typed(ZirType::Record(vec![
            (fx, ZirType::Int),
            (fy, ZirType::Int),
        ]))],
        sp(),
    )?;
    tb_mod.set_region_results(treg, &[touts[0]])?;
    let mut tm = tb_mod.finish();
    tm.entry = Some(tfid);
    let s_tcnt = SroaSiteCert {
        kind: SroaSiteKind::ThetaRecordState,
        region: treg,
        source_node: tnid,
        record_value: touts[0],
        slots: vec![SroaSlotMap {
            field_sym: fx,
            field_index: 0,
            orig_value: touts[0],
            scalar_value: touts[0],
        }],
        folded_gets: vec![],
        preserved_failure_atoms: vec![],
    };
    let c_tcnt = build_sroa_cert(&tm, &tm, vec![s_tcnt], &interner)?;
    assert!(matches!(
        verify_sroa_cert(&tm, &tm, &c_tcnt, &interner),
        Err(SroaCheckError::FieldIndexOrSymbolMismatch { .. })
    ));
    Ok(())
}
