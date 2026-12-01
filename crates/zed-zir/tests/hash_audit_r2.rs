//! Regression tests for nested `alpha_hash_region` outer captures and
//! control-node (`Gamma`, `Theta`, `ElseHandle`) intra-region capture ordering.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, EdgeFact, ElseArm, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, OriginDescriptor, ParamSpec, PrimOp, RegionId, RegionKind, ValueKeyPath,
    ZirError, ZirModule, ZirType, alpha_hash_module, alpha_hash_region, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

struct DeepCaptureFixture {
    module: ZirModule,
    br0: RegionId,
    eh_body: RegionId,
    eh_handler: RegionId,
    th_body: RegionId,
    lam_body: RegionId,
}

fn build_deep_capture_fixture(
    interner: &mut Interner,
    const_val: i64,
    swap_xy: bool,
    rename_and_pad: bool,
) -> Result<DeepCaptureFixture, Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let atom_f = EdgeFact::typed(ZirType::Atom(None));
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let fn_name = interner.intern(if rename_and_pad { "outer_ren" } else { "outer" });
    let c_sym = interner.intern(if rename_and_pad { "flag_ren" } else { "cond" });
    let x_sym = interner.intern(if rename_and_pad { "p_a" } else { "x" });
    let y_sym = interner.intern(if rename_and_pad { "p_b" } else { "y" });
    let err_sym = interner.intern("err");

    let mut b = ModuleBuilder::new();
    let (r0, p0) = b.create_region(
        RegionKind::Function,
        &[
            ParamSpec::named(c_sym, bool_f.clone()),
            ParamSpec::named(x_sym, int_f.clone()),
            ParamSpec::named(y_sym, int_f.clone()),
        ],
    )?;
    if rename_and_pad {
        let _ = b.emit_const(r0, ConstVal::Int(Int::from(999)), int_f.clone(), sp)?;
    }
    let (_, c_outer) = b.emit_const(r0, ConstVal::Int(Int::from(const_val)), int_f.clone(), sp)?;
    let (_, br0_local) = b.emit_prim(r0, PrimOp::Add, &[p0[1], c_outer], int_f.clone(), sp)?;

    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (lhs, rhs) = if swap_xy {
        (p0[2], p0[1])
    } else {
        (p0[1], p0[2])
    };
    let (_, br0_diff) = b.emit_prim(br0, PrimOp::Sub, &[lhs, rhs], int_f.clone(), sp)?;

    let (eh_body, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, eb_sum) = b.emit_prim(
        eh_body,
        PrimOp::Add,
        &[br0_diff, br0_local],
        int_f.clone(),
        sp,
    )?;
    b.set_region_results(eh_body, &[eb_sum])?;

    let (eh_handler, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(atom_f)])?;
    let (th_body, th_p) =
        b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let th_fact = int_f.clone().with_alias(AliasClass::Region(r0));
    let (_, th_step) = b.emit_prim(th_body, PrimOp::Add, &[th_p[0], c_outer], th_fact, sp)?;
    let (_, th_done) = b.emit_const(th_body, ConstVal::Bool(false), bool_f, sp)?;
    b.set_region_results(th_body, &[th_done, th_step])?;
    let one_int = std::slice::from_ref(&int_f);
    let (_, th_out) = b.emit_theta(eh_handler, th_body, &[br0_diff], one_int, sp)?;
    b.set_region_results(eh_handler, &[th_out[0]])?;

    let arm = ElseArm {
        atom: err_sym,
        handler: eh_handler,
    };
    let (_, eh_out) = b.emit_else_handle(br0, eh_body, &[arm], None, &[], one_int, sp)?;
    b.set_region_results(br0, &[eh_out[0]])?;

    let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (lam_body, lam_p) =
        b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, lam_sum) = b.emit_prim(lam_body, PrimOp::Add, &[lam_p[0], p0[1]], int_f.clone(), sp)?;
    b.set_region_results(lam_body, &[lam_sum])?;
    let (_, lam_val) = b.emit_lambda(br1, lam_body, 1, 1, &[], fn_f, sp)?;
    let (_, app_out) =
        b.emit_apply(br1, ApplyTarget::Indirect, &[lam_val, c_outer], one_int, sp)?;
    b.set_region_results(br1, &[app_out[0]])?;

    let (_, g_out) = b.emit_gamma(r0, p0[0], &[], &[br0, br1], one_int, sp)?;
    b.set_region_results(r0, &[g_out[0]])?;
    let fid = b.add_function(fn_name, r0, true, sp)?;
    b.set_entry(fid);

    let module = b.finish();
    validate_module(&module)?;
    Ok(DeepCaptureFixture {
        module,
        br0,
        eh_body,
        eh_handler,
        th_body,
        lam_body,
    })
}

#[test]
fn alpha_hash_region_nested_captures_are_alpha_invariant_and_sensitive() -> TestRes {
    let mut i1 = Interner::new();
    let f1 = build_deep_capture_fixture(&mut i1, 10, false, false)?;

    let mut i2 = Interner::new();
    for k in 0..19 {
        let _ = i2.intern(&format!("pad_{k}"));
    }
    let f2 = build_deep_capture_fixture(&mut i2, 10, false, true)?;

    for (r1, r2) in [
        (f1.br0, f2.br0),
        (f1.eh_body, f2.eh_body),
        (f1.eh_handler, f2.eh_handler),
        (f1.th_body, f2.th_body),
        (f1.lam_body, f2.lam_body),
    ] {
        assert_eq!(
            alpha_hash_region(&f1.module, r1, &i1)?,
            alpha_hash_region(&f2.module, r2, &i2)?
        );
    }

    let f_diff = build_deep_capture_fixture(&mut i1, 20, false, false)?;
    assert_ne!(
        alpha_hash_region(&f1.module, f1.th_body, &i1)?,
        alpha_hash_region(&f_diff.module, f_diff.th_body, &i1)?
    );
    assert_ne!(
        alpha_hash_region(&f1.module, f1.br0, &i1)?,
        alpha_hash_region(&f_diff.module, f_diff.br0, &i1)?
    );

    let f_swap = build_deep_capture_fixture(&mut i1, 10, true, false)?;
    assert_ne!(
        alpha_hash_region(&f1.module, f1.br0, &i1)?,
        alpha_hash_region(&f_swap.module, f_swap.br0, &i1)?
    );
    assert_ne!(
        alpha_hash_region(&f1.module, f1.eh_body, &i1)?,
        alpha_hash_region(&f_swap.module, f_swap.eh_body, &i1)?
    );
    assert_ne!(
        alpha_hash_region(&f1.module, f1.eh_handler, &i1)?,
        alpha_hash_region(&f_swap.module, f_swap.eh_handler, &i1)?
    );
    assert_eq!(
        alpha_hash_region(&f1.module, f1.th_body, &i1)?,
        alpha_hash_region(&f_swap.module, f_swap.th_body, &i1)?
    );

    // Detached parent -> child region tree and detached 2-region cycle.
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let one_int = std::slice::from_ref(&int_f);

    let mut bd = ModuleBuilder::new();
    let (r_par, p_par) = bd.create_region(
        RegionKind::Function,
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
    )?;
    let (_, c7) = bd.emit_const(r_par, ConstVal::Int(Int::from(7)), int_f.clone(), sp)?;
    let (r_ch, _) = bd.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ch_sum) = bd.emit_prim(r_ch, PrimOp::Add, &[p_par[1], c7], int_f.clone(), sp)?;
    bd.set_region_results(r_ch, &[ch_sum])?;
    let (_, dg) = bd.emit_gamma(r_par, p_par[0], &[], &[r_ch], one_int, sp)?;
    bd.set_region_results(r_par, &[dg[0]])?;
    let m_det = bd.finish();
    assert_eq!(
        alpha_hash_region(&m_det, r_ch, &i1)?,
        alpha_hash_region(&m_det, r_ch, &i1)?
    );

    let mut bc = ModuleBuilder::new();
    let (rc0, pc0) = bc.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (rc1, pc1) = bc.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, o0) = bc.emit_theta(rc0, rc1, &[pc0[0]], one_int, sp)?;
    let (_, o1) = bc.emit_theta(rc1, rc0, &[pc1[0]], one_int, sp)?;
    bc.set_region_results(rc0, &[o0[0]])?;
    bc.set_region_results(rc1, &[o1[0]])?;
    assert!(matches!(
        alpha_hash_region(&bc.finish(), rc1, &i1),
        Err(ZirError::RegionCycle { .. })
    ));

    // Sibling branch value and keypath leaks from already-hashed br0 into br1 fail ScopeViolation.
    let mut bs = ModuleBuilder::new();
    let (_, rs0, ps0) = bs.begin_function(
        i1.intern("sib_leak"),
        &[ParamSpec::new(bool_f.clone())],
        true,
        sp,
    )?;
    let (sb0, _) = bs.create_region(RegionKind::GammaBranch, &[])?;
    let (_, v_sb0) = bs.emit_const(sb0, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    bs.set_region_results(sb0, &[v_sb0])?;
    let (sb1, _) = bs.create_region(RegionKind::GammaBranch, &[])?;
    let (_, bad_use) = bs.emit_prim(sb1, PrimOp::Neg, &[v_sb0], int_f.clone(), sp)?;
    bs.set_region_results(sb1, &[bad_use])?;
    let (_, sg) = bs.emit_gamma(rs0, ps0[0], &[], &[sb0, sb1], one_int, sp)?;
    bs.set_region_results(rs0, &[sg[0]])?;
    let m_sib = bs.finish();
    assert!(matches!(
        alpha_hash_module(&m_sib, &i1),
        Err(ZirError::ScopeViolation {
            use_node: Some(_),
            ..
        })
    ));
    assert!(matches!(
        alpha_hash_region(&m_sib, sb1, &i1),
        Err(ZirError::ScopeViolation {
            use_node: Some(_),
            ..
        })
    ));

    let mut bkp = ModuleBuilder::new();
    let (_, rk0, pk0) = bkp.begin_function(
        i1.intern("kp_leak"),
        &[ParamSpec::new(bool_f), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (kb0, _) = bkp.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, v_kb0) = bkp.emit_const(kb0, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    bkp.set_region_results(kb0, &[v_kb0])?;
    let (kb1, kbp1) =
        bkp.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, v_kb1) = bkp.emit_const(kb1, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    bkp.set_region_results(kb1, &[v_kb1])?;
    let (_, kg) = bkp.emit_gamma(rk0, pk0[0], &[pk0[1]], &[kb0, kb1], one_int, sp)?;
    bkp.set_region_results(rk0, &[kg[0]])?;
    let mut m_kp = bkp.finish();
    m_kp.keypaths.push(ValueKeyPath::derived(
        v_kb1,
        v_kb0,
        LineageTransform::Preserve,
        KeyPath::root(),
        OriginDescriptor::synthetic(),
    ));
    assert!(matches!(
        alpha_hash_module(&m_kp, &i1),
        Err(ZirError::ScopeViolation {
            use_node: Some(_),
            ..
        })
    ));
    m_kp.keypaths[0].value = kbp1[0];
    assert!(matches!(
        alpha_hash_module(&m_kp, &i1),
        Err(ZirError::ScopeViolation { use_node: None, .. })
    ));
    Ok(())
}

#[test]
fn control_node_child_captures_topo_sorted_and_cycles_caught() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let atom_f = EdgeFact::typed(ZirType::Atom(None));
    let one_int = std::slice::from_ref(&int_f);
    let err_sym = interner.intern("boom");

    let mut b = ModuleBuilder::new();
    let (fid, r0, p0) = b.begin_function(
        interner.intern("ctrl_captures"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, c_gam) = b.emit_const(r0, ConstVal::Int(Int::from(11)), int_f.clone(), sp)?;
    let (_, c_th) = b.emit_const(r0, ConstVal::Int(Int::from(22)), int_f.clone(), sp)?;
    let (_, c_eh) = b.emit_const(r0, ConstVal::Int(Int::from(33)), int_f.clone(), sp)?;

    // Gamma whose branches capture c_gam in inputs, results, and dynamic keypath steps.
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g_add) = b.emit_prim(br0, PrimOp::Add, &[c_gam, c_gam], int_f.clone(), sp)?;
    b.attach_keypath(ValueKeyPath::derived(
        g_add,
        c_gam,
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::DynamicKey(c_gam)]),
        OriginDescriptor::synthetic(),
    ))?;
    b.set_region_results(br0, &[g_add])?;
    let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br1, &[c_gam])?;
    let (_, g_out) = b.emit_gamma(r0, p0[0], &[], &[br0, br1], one_int, sp)?;

    // Theta capturing c_th directly.
    let (th_r, th_p) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, th_v) = b.emit_prim(th_r, PrimOp::Add, &[th_p[0], c_th], int_f.clone(), sp)?;
    let (_, th_c) = b.emit_const(th_r, ConstVal::Bool(false), bool_f.clone(), sp)?;
    b.set_region_results(th_r, &[th_c, th_v])?;
    let (_, th_out) = b.emit_theta(r0, th_r, &[g_out[0]], one_int, sp)?;

    // ElseHandle whose handler nests a Lambda capturing c_eh from r0.
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    b.set_region_results(eb, &[th_out[0]])?;
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(atom_f)])?;
    let (rl, _) = b.create_region(RegionKind::Lambda, &[])?;
    b.set_region_results(rl, &[c_eh])?;
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![],
        results: vec![ZirType::Int],
    });
    let (_, lam_v) = b.emit_lambda(eh, rl, 0, 1, &[], fn_f, sp)?;
    let (_, eh_call) = b.emit_apply(eh, ApplyTarget::Indirect, &[lam_v], one_int, sp)?;
    b.set_region_results(eh, &[eh_call[0]])?;
    let arm = ElseArm {
        atom: err_sym,
        handler: eh,
    };
    let (_, eh_out) = b.emit_else_handle(r0, eb, &[arm], None, &[], one_int, sp)?;
    b.set_region_results(r0, &[eh_out[0]])?;

    let m_fwd = b.finish();
    validate_module(&m_fwd)?;
    let h_fwd = alpha_hash_module(&m_fwd, &interner)?;
    let r_br0_fwd = alpha_hash_region(&m_fwd, br0, &interner)?;

    let mut m_rev = m_fwd;
    m_rev.regions.get_mut(r0).ok_or("r0")?.nodes.reverse();
    validate_module(&m_rev)?;
    assert_eq!(alpha_hash_module(&m_rev, &interner)?, h_fwd);
    assert_eq!(alpha_hash_region(&m_rev, br0, &interner)?, r_br0_fwd);

    // Genuine 2-node cycle via control-node capture: Gamma -> Add(g_out) -> br0 captures add_out.
    let mut b2 = ModuleBuilder::new();
    let (_, rc, pc) = b2.begin_function(
        interner.intern("cyc2"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        sp,
    )?;
    let (cb0, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (cb1, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    b2.set_region_results(cb1, &[pc[1]])?;
    let (_, cg_out) = b2.emit_gamma(rc, pc[0], &[], &[cb0, cb1], one_int, sp)?;
    let (_, use_g) = b2.emit_prim(rc, PrimOp::Add, &[cg_out[0], pc[1]], int_f.clone(), sp)?;
    b2.set_region_results(cb0, &[use_g])?;
    b2.set_region_results(rc, &[use_g])?;
    let m_cyc2 = b2.finish();
    assert!(matches!(
        validate_module(&m_cyc2),
        Err(ZirError::ValueCycle { .. })
    ));
    assert!(matches!(
        alpha_hash_module(&m_cyc2, &interner),
        Err(ZirError::ValueCycle { .. })
    ));

    // Single-node self-cycle: sole Gamma whose branch captures its own output.
    let mut b1 = ModuleBuilder::new();
    let (_, rs, ps) =
        b1.begin_function(interner.intern("cyc1"), &[ParamSpec::new(bool_f)], true, sp)?;
    let (sb0, _) = b1.create_region(RegionKind::GammaBranch, &[])?;
    let (_, sg_out) = b1.emit_gamma(rs, ps[0], &[], &[sb0], one_int, sp)?;
    b1.set_region_results(sb0, &[sg_out[0]])?;
    b1.set_region_results(rs, &[sg_out[0]])?;
    let m_cyc1 = b1.finish();
    assert!(matches!(
        validate_module(&m_cyc1),
        Err(ZirError::ValueCycle { .. })
    ));
    assert!(matches!(
        alpha_hash_module(&m_cyc1, &interner),
        Err(ZirError::ValueCycle { .. })
    ));
    Ok(())
}
