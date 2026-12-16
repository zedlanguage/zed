//! Edge-case, codec-truncation, mutual-recursion SCC, and structural-replay
//! coverage tests for `InlineCert` and `SroaCert`.

use zed_intern::Interner;
use zed_span::Span;
use zed_verify::{InlineCheckError, InlineSiteCert, build_inline_cert, verify_inline_cert};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirType,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn sp() -> Span {
    Span::synthetic()
}

#[test]
fn inline_cert_mutual_recursion_scc_and_replay_mismatch_branches() -> TestRes {
    let mut interner = Interner::new();
    let f_a = interner.intern("fa");
    let f_b = interner.intern("fb");
    let f_m = interner.intern("main");
    let px = interner.intern("x");
    let atom = interner.intern("fail_x");

    // Build mutual recursion: fa -> fb -> fa, plus Gamma/Theta/ElseHandle in fb.
    let mut b = ModuleBuilder::new();
    let (fa, ra, pa) = b.begin_function(
        f_a,
        &[ParamSpec {
            name: Some(px),
            fact: EdgeFact::typed(ZirType::Int),
        }],
        false,
        sp(),
    )?;
    let (fb, rb, pb) = b.begin_function(
        f_b,
        &[ParamSpec {
            name: Some(px),
            fact: EdgeFact::typed(ZirType::Int),
        }],
        false,
        sp(),
    )?;
    let (_, c_ab) = b.emit_apply(
        ra,
        ApplyTarget::Direct(fb),
        &[pa[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;
    b.set_region_results(ra, &[c_ab[0]])?;

    // Put a Gamma + Theta + ElseHandle inside fb so push_child_regions covers all region kinds.
    let (br0, bp0) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec {
            name: Some(px),
            fact: EdgeFact::typed(ZirType::Int),
        }],
    )?;
    let (_, c_ba) = b.emit_apply(
        br0,
        ApplyTarget::Direct(fa),
        &[bp0[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;
    b.set_region_results(br0, &[c_ba[0]])?;
    let (br1, bp1) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec {
            name: Some(px),
            fact: EdgeFact::typed(ZirType::Int),
        }],
    )?;
    b.set_region_results(br1, &[bp1[0]])?;
    let (_, cond) = b.emit_const(
        rb,
        ConstVal::Bool(true),
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    let (_, g_out) = b.emit_gamma(
        rb,
        cond,
        &[pb[0]],
        &[br0, br1],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec {
            name: Some(px),
            fact: EdgeFact::typed(ZirType::Int),
        }],
    )?;
    let (_, tcond) = b.emit_const(
        tb,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        sp(),
    )?;
    b.set_region_results(tb, &[tcond, tp[0]])?;
    let (_, t_out) = b.emit_theta(rb, tb, &[g_out[0]], &[EdgeFact::typed(ZirType::Int)], sp())?;
    let (eb, ep) = b.create_region(
        RegionKind::ElseBody,
        &[ParamSpec {
            name: Some(px),
            fact: EdgeFact::typed(ZirType::Int),
        }],
    )?;
    b.set_region_results(eb, &[ep[0]])?;
    let (ea, eap) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec {
                name: Some(px),
                fact: EdgeFact::typed(ZirType::Int),
            },
            ParamSpec {
                name: None,
                fact: EdgeFact::typed(ZirType::Unknown),
            },
        ],
    )?;
    b.set_region_results(ea, &[eap[0]])?;
    let (ed, edp) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec {
                name: Some(px),
                fact: EdgeFact::typed(ZirType::Int),
            },
            ParamSpec {
                name: None,
                fact: EdgeFact::typed(ZirType::Unknown),
            },
        ],
    )?;
    b.set_region_results(ed, &[edp[0]])?;
    let (_, e_out) = b.emit_else_handle(
        rb,
        eb,
        &[ElseArm { atom, handler: ea }],
        Some(ed),
        &[t_out[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;
    b.set_region_results(rb, &[e_out[0]])?;

    let (fm, rm, pm) = b.begin_function(
        f_m,
        &[ParamSpec {
            name: Some(px),
            fact: EdgeFact::typed(ZirType::Int),
        }],
        true,
        sp(),
    )?;
    let (call_nid, cm) = b.emit_apply(
        rm,
        ApplyTarget::Direct(fa),
        &[pm[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;
    b.set_region_results(rm, &[cm[0]])?;
    let mut m = b.finish();
    m.entry = Some(fm);

    let site = InlineSiteCert {
        caller_func: fm,
        callee_func: fa,
        call_node: call_nid,
        caller_region: rm,
        caller_cryptosafe: false,
        callee_cryptosafe: false,
        caller_fuel: None,
        callee_fuel: None,
        callee_noinline: false,
        arg_values: vec![pm[0]],
        return_values: vec![cm[0]],
        spliced_nodes: vec![],
        value_map: vec![(pa[0], pm[0])],
        region_map: vec![(ra, rm)],
        preserved_failure_atoms: vec![],
    };
    let cert = build_inline_cert(&m, &m, vec![site], &interner)?;
    let got = verify_inline_cert(&m, &m, &cert, &interner);
    assert!(
        matches!(got, Err(InlineCheckError::RecursiveCallee { .. })),
        "got: {got:?}"
    );

    // Structural replay negative cases on a simple non-recursive 2-node callee.
    let mut b2 = ModuleBuilder::new();
    let (cf, cr, cp) = b2.begin_function(
        f_a,
        &[ParamSpec {
            name: Some(px),
            fact: EdgeFact::typed(ZirType::Int),
        }],
        false,
        sp(),
    )?;
    let (_, k1) = b2.emit_const(
        cr,
        ConstVal::Int(1i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, add1) = b2.emit_prim(
        cr,
        PrimOp::Add,
        &[cp[0], k1],
        EdgeFact::typed(ZirType::Unknown),
        sp(),
    )?;
    b2.set_region_results(cr, &[add1])?;
    let (mf, mr, mp) = b2.begin_function(
        f_m,
        &[ParamSpec {
            name: Some(px),
            fact: EdgeFact::typed(ZirType::Int),
        }],
        true,
        sp(),
    )?;
    let (cnid, couts) = b2.emit_apply(
        mr,
        ApplyTarget::Direct(cf),
        &[mp[0]],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;
    b2.set_region_results(mr, &[couts[0]])?;
    let mut bm = b2.finish();
    bm.entry = Some(mf);

    let mut ba = ModuleBuilder::new();
    let (cf2, cr2, cp2) = ba.begin_function(
        f_a,
        &[ParamSpec {
            name: Some(px),
            fact: EdgeFact::typed(ZirType::Int),
        }],
        false,
        sp(),
    )?;
    let (_, k1b) = ba.emit_const(
        cr2,
        ConstVal::Int(1i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, add1b) = ba.emit_prim(
        cr2,
        PrimOp::Add,
        &[cp2[0], k1b],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    ba.set_region_results(cr2, &[add1b])?;
    let (mf2, mr2, mp2) = ba.begin_function(
        f_m,
        &[ParamSpec {
            name: Some(px),
            fact: EdgeFact::typed(ZirType::Int),
        }],
        true,
        sp(),
    )?;
    let (sn1, sv1) = ba.emit_const(
        mr2,
        ConstVal::Int(1i64.into()),
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (sn2, sv2) = ba.emit_prim(
        mr2,
        PrimOp::Sub,
        &[mp2[0], sv1],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    ba.set_region_results(mr2, &[sv2])?;
    let mut am = ba.finish();
    am.entry = Some(mf2);
    let _ = (cf2, cr2);

    // 1. Out-of-bounds value_map / region_map -> InvalidSiteId.
    let base_site = InlineSiteCert {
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
        return_values: vec![sv2],
        spliced_nodes: vec![sn1, sn2],
        value_map: vec![(cp[0], mp2[0]), (k1, sv1), (add1, sv2)],
        region_map: vec![(cr, mr2)],
        preserved_failure_atoms: vec![],
    };
    let mut s = base_site.clone();
    s.value_map.push((ValueId(99), sv1));
    let c = build_inline_cert(&bm, &am, vec![s], &interner)?;
    assert!(matches!(
        verify_inline_cert(&bm, &am, &c, &interner),
        Err(InlineCheckError::InvalidSiteId { .. })
    ));

    let mut s = base_site.clone();
    s.region_map.push((RegionId(99), mr2));
    let c = build_inline_cert(&bm, &am, vec![s], &interner)?;
    assert!(matches!(
        verify_inline_cert(&bm, &am, &c, &interner),
        Err(InlineCheckError::InvalidSiteId { .. })
    ));

    // 2. Wrong opcode (Sub vs Add) -> StructuralBodyMismatch.
    let mut c = build_inline_cert(&bm, &am, vec![base_site.clone()], &interner)?;
    c.max_growth_num = 1000;
    c.cert_digest = zed_verify::InlineCert {
        sites: c.sites.clone(),
        ..c
    }
    .cert_digest;
    // Rebuild cleanly with large growth cap by adjusting am vs bm: here am.nodes.len() == 4, bm.nodes.len() == 3 (1.333x <= 1.35x!).
    let c = build_inline_cert(&bm, &am, vec![base_site.clone()], &interner)?;
    assert!(matches!(
        verify_inline_cert(&bm, &am, &c, &interner),
        Err(InlineCheckError::StructuralBodyMismatch { .. })
    ));

    // 3. Arg wiring mismatch.
    let mut s = base_site.clone();
    s.arg_values = vec![];
    let c = build_inline_cert(&bm, &am, vec![s], &interner)?;
    assert!(matches!(
        verify_inline_cert(&bm, &am, &c, &interner),
        Err(InlineCheckError::ArgWiringMismatch { .. })
    ));

    // 4. Spliced node count mismatch.
    let mut s = base_site.clone();
    s.spliced_nodes = vec![sn1];
    let c = build_inline_cert(&bm, &am, vec![s], &interner)?;
    assert!(matches!(
        verify_inline_cert(&bm, &am, &c, &interner),
        Err(InlineCheckError::StructuralBodyMismatch { .. })
    ));

    // 5. Unbound spliced input value (make opcode match and swap sn2 inputs).
    if let Some(n) = am.nodes.get_mut(sn2) {
        n.kind = zed_zir::NodeKind::Prim(PrimOp::Add);
        let st = n.inputs.start as usize;
        am.value_pool.swap(st, st + 1);
    }
    let s = base_site.clone();
    let c = build_inline_cert(&bm, &am, vec![s], &interner)?;
    assert!(matches!(
        verify_inline_cert(&bm, &am, &c, &interner),
        Err(InlineCheckError::UnboundSplicedValue { .. })
    ));
    Ok(())
}
