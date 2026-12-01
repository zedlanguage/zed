//! Regression tests for α-invariant hashing audit findings:
//! - Nested `LoadParam` de Bruijn disambiguation
//! - 1-WL color refinement on tied, symmetric, and multi-round mutually recursive SCCs
//! - Topological ordering of dataflow-chained `PortCall`s and `region_depths` pop cleanup

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeKind, ParamSpec,
    PortOp, PrimOp, RegionId, RegionKind, ZirError, ZirModule, ZirType, alpha_hash_func,
    alpha_hash_module, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn build_nested_load_param(
    interner: &mut Interner,
    return_outer: bool,
    rename: bool,
) -> Result<ZirModule, Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let fn_name = interner.intern(if rename { "outer_ren" } else { "outer" });
    let x_name = interner.intern(if rename { "a_param" } else { "x" });
    let y_name = interner.intern(if rename { "b_param" } else { "y" });

    let (r0, _) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::named(x_name, int_f.clone())],
    )?;
    let (_, v_x) = b.emit_load_param(r0, 0, int_f.clone(), span)?;

    let (r1, _) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::named(y_name, int_f.clone())],
    )?;
    let (_, v_y) = b.emit_load_param(r1, 0, int_f, span)?;
    b.set_region_results(r1, &[if return_outer { v_x } else { v_y }])?;

    let (_, lam_val) = b.emit_lambda(r0, r1, 1, 1, &[], fn_f, span)?;
    b.set_region_results(r0, &[lam_val])?;
    let fid = b.add_function(fn_name, r0, true, span)?;
    b.set_entry(fid);

    let m = b.finish();
    validate_module(&m)?;
    Ok(m)
}

#[test]
fn load_param_nested_regions_distinct_and_alpha_invariant() -> TestRes {
    let mut i1 = Interner::new();
    let m_outer = build_nested_load_param(&mut i1, true, false)?;
    let m_inner = build_nested_load_param(&mut i1, false, false)?;

    let h_outer = alpha_hash_module(&m_outer, &i1)?;
    let h_inner = alpha_hash_module(&m_inner, &i1)?;
    assert_ne!(
        h_outer, h_inner,
        "λx.λy.x and λx.λy.y via LoadParam(0) must produce distinct digests"
    );

    let mut i2 = Interner::new();
    for k in 0..11 {
        let _ = i2.intern(&format!("pad_{k}"));
    }
    let m_outer_ren = build_nested_load_param(&mut i2, true, true)?;
    let m_inner_ren = build_nested_load_param(&mut i2, false, true)?;
    assert_eq!(h_outer, alpha_hash_module(&m_outer_ren, &i2)?);
    assert_eq!(h_inner, alpha_hash_module(&m_inner_ren, &i2)?);

    // Out-of-bounds LoadParam in unvalidated module must fail cleanly during hashing.
    let mut bad = m_outer;
    let first_nid = bad.regions.get(RegionId(0)).ok_or("missing r0")?.nodes[0];
    if let Some(n) = bad.nodes.get_mut(first_nid) {
        n.kind = NodeKind::LoadParam { index: 5 };
    }
    assert!(matches!(
        alpha_hash_module(&bad, &i1),
        Err(ZirError::ParamIndexOutOfBounds { index: 5, .. })
    ));
    Ok(())
}

fn build_tied_asymmetric_scc(
    interner: &mut Interner,
    swap: bool,
) -> Result<(ZirModule, FuncId, FuncId), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let nf = interner.intern(if swap { "f_ren" } else { "f" });
    let ng = interner.intern(if swap { "g_ren" } else { "g" });
    let px = interner.intern(if swap { "u" } else { "x" });

    let (rf, pf) = b.create_region(RegionKind::Function, &[ParamSpec::named(px, int_f.clone())])?;
    let (rg, pg) = b.create_region(RegionKind::Function, &[ParamSpec::named(px, int_f.clone())])?;

    let (fid_f, fid_g) = if swap {
        let fg = b.add_function(ng, rg, false, span)?;
        let ff = b.add_function(nf, rf, false, span)?;
        (ff, fg)
    } else {
        let ff = b.add_function(nf, rf, false, span)?;
        let fg = b.add_function(ng, rg, false, span)?;
        (ff, fg)
    };

    // f(x) = add(f(x), g(x))
    let (_, cf1) = b.emit_apply(
        rf,
        ApplyTarget::Direct(fid_f),
        &[pf[0]],
        std::slice::from_ref(&int_f),
        span,
    )?;
    let (_, cf2) = b.emit_apply(
        rf,
        ApplyTarget::Direct(fid_g),
        &[pf[0]],
        std::slice::from_ref(&int_f),
        span,
    )?;
    let (_, f_sum) = b.emit_prim(rf, PrimOp::Add, &[cf1[0], cf2[0]], int_f.clone(), span)?;
    b.set_region_results(rf, &[f_sum])?;

    // g(x) = add(f(x), f(x))
    let (_, cg1) = b.emit_apply(
        rg,
        ApplyTarget::Direct(fid_f),
        &[pg[0]],
        std::slice::from_ref(&int_f),
        span,
    )?;
    let (_, cg2) = b.emit_apply(
        rg,
        ApplyTarget::Direct(fid_f),
        &[pg[0]],
        std::slice::from_ref(&int_f),
        span,
    )?;
    let (_, g_sum) = b.emit_prim(rg, PrimOp::Add, &[cg1[0], cg2[0]], int_f, span)?;
    b.set_region_results(rg, &[g_sum])?;

    let m = b.finish();
    validate_module(&m)?;
    Ok((m, fid_f, fid_g))
}

#[test]
fn mutual_scc_tied_asymmetric_swapped_alpha_invariant() -> TestRes {
    let mut i1 = Interner::new();
    let (m1, f1, g1) = build_tied_asymmetric_scc(&mut i1, false)?;
    let mut i2 = Interner::new();
    let _ = i2.intern("shift");
    let (m2, f2, g2) = build_tied_asymmetric_scc(&mut i2, true)?;

    assert_eq!(alpha_hash_module(&m1, &i1)?, alpha_hash_module(&m2, &i2)?);
    let hf1 = alpha_hash_func(&m1, f1, &i1)?;
    let hg1 = alpha_hash_func(&m1, g1, &i1)?;
    assert_ne!(hf1, hg1);
    assert_eq!(hf1, alpha_hash_func(&m2, f2, &i2)?);
    assert_eq!(hg1, alpha_hash_func(&m2, g2, &i2)?);
    Ok(())
}

fn build_symmetric_scc(
    interner: &mut Interner,
    swap: bool,
) -> Result<(ZirModule, FuncId, FuncId), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let nf = interner.intern(if swap { "f_sym" } else { "f" });
    let ng = interner.intern(if swap { "g_sym" } else { "g" });
    let px = interner.intern("x");

    let (rf, pf) = b.create_region(RegionKind::Function, &[ParamSpec::named(px, int_f.clone())])?;
    let (rg, pg) = b.create_region(RegionKind::Function, &[ParamSpec::named(px, int_f.clone())])?;

    let (fid_f, fid_g) = if swap {
        let fg = b.add_function(ng, rg, false, span)?;
        let ff = b.add_function(nf, rf, true, span)?;
        (ff, fg)
    } else {
        let ff = b.add_function(nf, rf, true, span)?;
        let fg = b.add_function(ng, rg, false, span)?;
        (ff, fg)
    };
    b.set_entry(fid_f);

    let (_, cf) = b.emit_apply(
        rf,
        ApplyTarget::Direct(fid_g),
        &[pf[0]],
        std::slice::from_ref(&int_f),
        span,
    )?;
    b.set_region_results(rf, &[cf[0]])?;

    let (_, cg) = b.emit_apply(
        rg,
        ApplyTarget::Direct(fid_f),
        &[pg[0]],
        std::slice::from_ref(&int_f),
        span,
    )?;
    b.set_region_results(rg, &[cg[0]])?;

    let m = b.finish();
    validate_module(&m)?;
    Ok((m, fid_f, fid_g))
}

#[test]
fn mutual_scc_symmetric_exported_entry_swapped_alpha_invariant() -> TestRes {
    let mut i1 = Interner::new();
    let (m1, f1, g1) = build_symmetric_scc(&mut i1, false)?;
    let mut i2 = Interner::new();
    let (m2, f2, g2) = build_symmetric_scc(&mut i2, true)?;

    assert_eq!(alpha_hash_module(&m1, &i1)?, alpha_hash_module(&m2, &i2)?);
    let hf1 = alpha_hash_func(&m1, f1, &i1)?;
    assert_eq!(hf1, alpha_hash_func(&m1, g1, &i1)?);
    assert_eq!(hf1, alpha_hash_func(&m2, f2, &i2)?);
    assert_eq!(hf1, alpha_hash_func(&m2, g2, &i2)?);
    Ok(())
}

fn build_three_cycle_scc(
    interner: &mut Interner,
    order: [usize; 3],
) -> Result<(ZirModule, [FuncId; 3]), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let names = [
        interner.intern("f0"),
        interner.intern("f1"),
        interner.intern("f2"),
    ];
    let px = interner.intern("x");
    let (r0, p0) = b.create_region(RegionKind::Function, &[ParamSpec::named(px, int_f.clone())])?;
    let (r1, p1) = b.create_region(RegionKind::Function, &[ParamSpec::named(px, int_f.clone())])?;
    let (r2, p2) = b.create_region(RegionKind::Function, &[ParamSpec::named(px, int_f.clone())])?;
    let regs = [r0, r1, r2];

    let mut fids = [FuncId(0); 3];
    for &idx in &order {
        fids[idx] = b.add_function(names[idx], regs[idx], idx == 0, span)?;
    }
    b.set_entry(fids[0]);

    // f0(x) = add(f1(x), 1), f1(x) = f2(x), f2(x) = f0(x)
    let (_, c01) = b.emit_apply(
        r0,
        ApplyTarget::Direct(fids[1]),
        &[p0[0]],
        std::slice::from_ref(&int_f),
        span,
    )?;
    let (_, one) = b.emit_const(r0, ConstVal::Int(Int::from(1)), int_f.clone(), span)?;
    let (_, sum) = b.emit_prim(r0, PrimOp::Add, &[c01[0], one], int_f.clone(), span)?;
    b.set_region_results(r0, &[sum])?;

    let (_, c12) = b.emit_apply(
        r1,
        ApplyTarget::Direct(fids[2]),
        &[p1[0]],
        std::slice::from_ref(&int_f),
        span,
    )?;
    b.set_region_results(r1, &[c12[0]])?;

    let (_, c20) = b.emit_apply(
        r2,
        ApplyTarget::Direct(fids[0]),
        &[p2[0]],
        std::slice::from_ref(&int_f),
        span,
    )?;
    b.set_region_results(r2, &[c20[0]])?;

    let m = b.finish();
    validate_module(&m)?;
    Ok((m, fids))
}

#[test]
fn mutual_scc_three_cycle_multi_round_refinement() -> TestRes {
    let mut interner = Interner::new();
    let (m_abc, f_abc) = build_three_cycle_scc(&mut interner, [0, 1, 2])?;
    let (m_bca, f_bca) = build_three_cycle_scc(&mut interner, [1, 2, 0])?;
    let (m_cba, f_cba) = build_three_cycle_scc(&mut interner, [2, 1, 0])?;

    let h_abc = alpha_hash_module(&m_abc, &interner)?;
    assert_eq!(h_abc, alpha_hash_module(&m_bca, &interner)?);
    assert_eq!(h_abc, alpha_hash_module(&m_cba, &interner)?);

    let d0 = alpha_hash_func(&m_abc, f_abc[0], &interner)?;
    let d1 = alpha_hash_func(&m_abc, f_abc[1], &interner)?;
    let d2 = alpha_hash_func(&m_abc, f_abc[2], &interner)?;
    assert_ne!(d0, d1);
    assert_ne!(d1, d2);
    assert_ne!(d0, d2);
    for slot in 0..3 {
        let base = alpha_hash_func(&m_abc, f_abc[slot], &interner)?;
        assert_eq!(base, alpha_hash_func(&m_bca, f_bca[slot], &interner)?);
        assert_eq!(base, alpha_hash_func(&m_cba, f_cba[slot], &interner)?);
    }
    Ok(())
}

#[test]
fn chained_port_calls_reversed_hash_identically() -> TestRes {
    let mut interner = Interner::new();
    let span = Span::synthetic();
    let io_sym = interner.intern("io");
    let st_f = EdgeFact::typed(ZirType::State(io_sym));
    let int_f = EdgeFact::typed(ZirType::Int);

    let mut b = ModuleBuilder::new();
    let (r0, params) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(st_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, out1) = b.emit_port_call(
        r0,
        io_sym,
        PortOp::Read,
        &[params[0]],
        &[int_f, st_f.clone()],
        span,
    )?;
    let (_, out2) = b.emit_port_call(
        r0,
        io_sym,
        PortOp::Push,
        &[out1[1], params[1]],
        std::slice::from_ref(&st_f),
        span,
    )?;
    b.set_region_results(r0, &[out2[0]])?;
    let name = interner.intern("chain_io");
    let fid = b.add_function(name, r0, true, span)?;
    b.set_entry(fid);
    let m_fwd = b.finish();
    validate_module(&m_fwd)?;

    let mut m_rev = m_fwd.clone();
    m_rev
        .regions
        .get_mut(r0)
        .ok_or("missing r0")?
        .nodes
        .reverse();
    validate_module(&m_rev)?;

    assert_eq!(
        alpha_hash_module(&m_fwd, &interner)?,
        alpha_hash_module(&m_rev, &interner)?
    );
    Ok(())
}

fn build_sibling_alias_module(
    interner: &mut Interner,
    swap_funcs: bool,
) -> Result<(ZirModule, FuncId, FuncId), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let n0 = interner.intern("with_inner");
    let n1 = interner.intern("sibling_alias");

    let (r0, _) = b.create_region(RegionKind::Function, &[])?;
    let (r_inner, p_in) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b.set_region_results(r_inner, &[p_in[0]])?;
    let (_, lam) = b.emit_lambda(r0, r_inner, 1, 1, &[], fn_f, span)?;
    b.set_region_results(r0, &[lam])?;

    let mut aliased_fact = int_f;
    aliased_fact.alias = AliasClass::Region(r_inner);
    let (r1, p1) = b.create_region(RegionKind::Function, &[ParamSpec::new(aliased_fact)])?;
    b.set_region_results(r1, &[p1[0]])?;

    let (f0, f1) = if swap_funcs {
        let a1 = b.add_function(n1, r1, false, span)?;
        let a0 = b.add_function(n0, r0, true, span)?;
        (a0, a1)
    } else {
        let a0 = b.add_function(n0, r0, true, span)?;
        let a1 = b.add_function(n1, r1, false, span)?;
        (a0, a1)
    };
    b.set_entry(f0);

    let m = b.finish();
    validate_module(&m)?;
    Ok((m, f0, f1))
}

#[test]
fn region_depths_do_not_leak_across_sibling_functions() -> TestRes {
    let mut interner = Interner::new();
    let (m1, f0_1, f1_1) = build_sibling_alias_module(&mut interner, false)?;
    let (m2, f0_2, f1_2) = build_sibling_alias_module(&mut interner, true)?;

    assert_eq!(
        alpha_hash_module(&m1, &interner)?,
        alpha_hash_module(&m2, &interner)?
    );
    assert_eq!(
        alpha_hash_func(&m1, f0_1, &interner)?,
        alpha_hash_func(&m2, f0_2, &interner)?
    );
    assert_eq!(
        alpha_hash_func(&m1, f1_1, &interner)?,
        alpha_hash_func(&m2, f1_2, &interner)?
    );
    Ok(())
}
