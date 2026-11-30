//! α-invariance for mutual recursion, effect order sensitivity, and deep shared diamond DAGs.

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF32, CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, CostHint, EdgeFact, FuncId, ModuleBuilder, ParamSpec,
    PortOp, PrimOp, Purity, RegionId, RegionKind, ZirError, ZirModule, ZirType, alpha_hash_func,
    alpha_hash_module, alpha_hash_region, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn build_mutual_scc(interner: &mut Interner, swap: bool) -> Result<ZirModule, Box<dyn Error>> {
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let n1 = interner.intern(if swap { "m_even" } else { "even" });
    let n2 = interner.intern(if swap { "m_odd" } else { "odd" });

    let mut b = ModuleBuilder::new();
    let (r_e, pe) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (r_o, po) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::typed(None, ZirType::Int)],
    )?;
    let (fe, fo) = if swap {
        let fo = b.add_function(n2, r_o, true, span)?;
        let fe = b.add_function(n1, r_e, true, span)?;
        (fe, fo)
    } else {
        let fe = b.add_function(n1, r_e, true, span)?;
        let fo = b.add_function(n2, r_o, true, span)?;
        (fe, fo)
    };

    let (_, ce) = b.emit_const(r_e, ConstVal::Int(Int::from(1)), int_f.clone(), span)?;
    let (_, se) = b.emit_prim(r_e, PrimOp::Sub, &[pe[0], ce], int_f.clone(), span)?;
    let (_, re) = b.emit_apply(
        r_e,
        ApplyTarget::Direct(fo),
        &[se],
        std::slice::from_ref(&bool_f),
        span,
    )?;
    b.set_region_results(r_e, &[re[0]])?;

    let (_, co) = b.emit_const(r_o, ConstVal::Int(Int::from(2)), int_f.clone(), span)?;
    let (_, so) = b.emit_prim(r_o, PrimOp::Sub, &[po[0], co], int_f, span)?;
    let (_, ro) = b.emit_apply(r_o, ApplyTarget::Direct(fe), &[so], &[bool_f], span)?;
    b.set_region_results(r_o, &[ro[0]])?;
    b.set_entry(fe);

    let m = b.finish();
    validate_module(&m)?;
    Ok(m)
}

#[test]
fn alpha_hash_invariant_for_mutual_recursion() -> TestRes {
    let mut interner = Interner::new();
    let mr1 = build_mutual_scc(&mut interner, false)?;
    let mr2 = build_mutual_scc(&mut interner, true)?;
    assert_eq!(
        alpha_hash_module(&mr1, &interner)?,
        alpha_hash_module(&mr2, &interner)?
    );
    Ok(())
}

fn build_effect_pair(
    interner: &mut Interner,
    swap_ports: bool,
) -> Result<ZirModule, Box<dyn Error>> {
    let p_a = interner.intern("port_a");
    let p_b = interner.intern("port_b");
    let f_name = interner.intern("eff");
    let span = Span::synthetic();

    let mut b = ModuleBuilder::new();
    let (fid, r0, params) = b.begin_function(
        f_name,
        &[
            ParamSpec::typed(None, ZirType::State(p_a)),
            ParamSpec::typed(None, ZirType::State(p_b)),
        ],
        true,
        span,
    )?;
    b.set_entry(fid);
    let fa = [
        EdgeFact::typed(ZirType::Str),
        EdgeFact::typed(ZirType::State(p_a)),
    ];
    let fb = [
        EdgeFact::typed(ZirType::Str),
        EdgeFact::typed(ZirType::State(p_b)),
    ];
    let (s1, s2) = if swap_ports {
        let (_, o2) = b.emit_port_call(r0, p_b, PortOp::Read, &[params[1]], &fb, span)?;
        let (_, o1) = b.emit_port_call(r0, p_a, PortOp::Read, &[params[0]], &fa, span)?;
        (o1[1], o2[1])
    } else {
        let (_, o1) = b.emit_port_call(r0, p_a, PortOp::Read, &[params[0]], &fa, span)?;
        let (_, o2) = b.emit_port_call(r0, p_b, PortOp::Read, &[params[1]], &fb, span)?;
        (o1[1], o2[1])
    };
    b.set_region_results(r0, &[s1, s2])?;
    Ok(b.finish())
}

fn single_const_module(
    interner: &mut Interner,
    c: ConstVal,
    fact: EdgeFact,
) -> Result<ZirModule, Box<dyn Error>> {
    let f_name = interner.intern("c");
    let span = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (fid, r0, _) = b.begin_function(f_name, &[], true, span)?;
    b.set_entry(fid);
    let (_, v) = b.emit_const(r0, c, fact, span)?;
    b.set_region_results(r0, &[v])?;
    Ok(b.finish())
}

#[test]
fn alpha_hash_distinguishes_effects_facts_signs_and_memoizes_deep_dag() -> TestRes {
    let mut interner = Interner::new();
    let e1 = build_effect_pair(&mut interner, false)?;
    let e2 = build_effect_pair(&mut interner, true)?;
    assert_ne!(
        alpha_hash_module(&e1, &interner)?,
        alpha_hash_module(&e2, &interner)?
    );

    let m_pos0 = single_const_module(
        &mut interner,
        ConstVal::F64(CanonF64::new(0.0)),
        EdgeFact::typed(ZirType::F64),
    )?;
    let m_neg0 = single_const_module(
        &mut interner,
        ConstVal::F64(CanonF64::new(-0.0)),
        EdgeFact::typed(ZirType::F64),
    )?;
    let m_f32 = single_const_module(
        &mut interner,
        ConstVal::F32(CanonF32::new(0.0)),
        EdgeFact::typed(ZirType::F32),
    )?;
    let m_alias = single_const_module(
        &mut interner,
        ConstVal::F64(CanonF64::new(0.0)),
        EdgeFact::typed(ZirType::F64)
            .with_alias(AliasClass::Region(RegionId(0)))
            .with_purity(Purity::ReadOnly)
            .with_cost(CostHint::Linear),
    )?;
    let h_pos0 = alpha_hash_module(&m_pos0, &interner)?;
    assert_ne!(h_pos0, alpha_hash_module(&m_neg0, &interner)?);
    assert_ne!(h_pos0, alpha_hash_module(&m_f32, &interner)?);
    assert_ne!(h_pos0, alpha_hash_module(&m_alias, &interner)?);

    // Deep shared diamond DAG (2^2000 paths!) hashes in O(V + E).
    let f_name = interner.intern("diamond");
    let span = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let (fid, r0, p0) =
        b.begin_function(f_name, &[ParamSpec::typed(None, ZirType::Int)], true, span)?;
    b.set_entry(fid);
    let mut cur = p0[0];
    for _ in 0..2_000 {
        let (_, next) = b.emit_prim(
            r0,
            PrimOp::Add,
            &[cur, cur],
            EdgeFact::typed(ZirType::Int),
            span,
        )?;
        cur = next;
    }
    b.set_region_results(r0, &[cur])?;
    let diamond = b.finish();
    validate_module(&diamond)?;
    assert_eq!(
        alpha_hash_module(&diamond, &interner)?,
        alpha_hash_module(&diamond, &interner)?
    );

    let _ = alpha_hash_module(&ZirModule::new(), &interner)?;
    assert!(matches!(
        alpha_hash_func(&ZirModule::new(), FuncId(0), &interner),
        Err(ZirError::FuncOutOfBounds { .. })
    ));
    assert!(matches!(
        alpha_hash_region(&ZirModule::new(), RegionId(0), &interner),
        Err(ZirError::RegionOutOfBounds { .. })
    ));
    Ok(())
}

fn build_peer_edit_scc(
    interner: &mut Interner,
    peer_const: i64,
    swap_order: bool,
) -> Result<(ZirModule, FuncId, FuncId, FuncId), Box<dyn Error>> {
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let nf = interner.intern(if swap_order { "alpha_f" } else { "f" });
    let ng = interner.intern(if swap_order { "alpha_g" } else { "g" });
    let nh = interner.intern(if swap_order { "alpha_h" } else { "h" });

    let mut b = ModuleBuilder::new();
    let (rf, pf) = b.create_region(RegionKind::Function, &[ParamSpec::new(int_f.clone())])?;
    let (rg, pg) = b.create_region(RegionKind::Function, &[ParamSpec::new(int_f.clone())])?;
    let (rh, ph) = b.create_region(RegionKind::Function, &[ParamSpec::new(int_f.clone())])?;

    let (ff, fg) = if swap_order {
        let fg = b.add_function(ng, rg, false, span)?;
        let ff = b.add_function(nf, rf, false, span)?;
        (ff, fg)
    } else {
        let ff = b.add_function(nf, rf, false, span)?;
        let fg = b.add_function(ng, rg, false, span)?;
        (ff, fg)
    };
    let fh = b.add_function(nh, rh, true, span)?;
    b.set_entry(fh);

    // f(x) = g(x) + 100
    let (_, call_g) = b.emit_apply(
        rf,
        ApplyTarget::Direct(fg),
        &[pf[0]],
        std::slice::from_ref(&int_f),
        span,
    )?;
    let (_, c100) = b.emit_const(rf, ConstVal::Int(Int::from(100)), int_f.clone(), span)?;
    let (_, f_out) = b.emit_prim(rf, PrimOp::Add, &[call_g[0], c100], int_f.clone(), span)?;
    b.set_region_results(rf, &[f_out])?;

    // g(x) = f(x) + peer_const
    let (_, call_f) = b.emit_apply(
        rg,
        ApplyTarget::Direct(ff),
        &[pg[0]],
        std::slice::from_ref(&int_f),
        span,
    )?;
    let (_, cg) = b.emit_const(
        rg,
        ConstVal::Int(Int::from(peer_const)),
        int_f.clone(),
        span,
    )?;
    let (_, g_out) = b.emit_prim(rg, PrimOp::Add, &[call_f[0], cg], int_f.clone(), span)?;
    b.set_region_results(rg, &[g_out])?;

    // h(x) = f(x)
    let (_, h_out) = b.emit_apply(rh, ApplyTarget::Direct(ff), &[ph[0]], &[int_f], span)?;
    b.set_region_results(rh, &[h_out[0]])?;

    let m = b.finish();
    validate_module(&m)?;
    Ok((m, ff, fg, fh))
}

#[test]
fn alpha_hash_recursive_scc_binds_peer_edits_and_preserves_symmetry() -> TestRes {
    let mut interner = Interner::new();
    let mut f_digests = Vec::new();
    let mut g_digests = Vec::new();
    let mut h_digests = Vec::new();

    for c in [1, 2, 3] {
        let (m1, f1, g1, h1) = build_peer_edit_scc(&mut interner, c, false)?;
        let (m2, f2, g2, h2) = build_peer_edit_scc(&mut interner, c, true)?;
        let df1 = alpha_hash_func(&m1, f1, &interner)?;
        let dg1 = alpha_hash_func(&m1, g1, &interner)?;
        let dh1 = alpha_hash_func(&m1, h1, &interner)?;
        // α-invariance holds when FuncId declaration order and names swap.
        assert_eq!(df1, alpha_hash_func(&m2, f2, &interner)?);
        assert_eq!(dg1, alpha_hash_func(&m2, g2, &interner)?);
        assert_eq!(dh1, alpha_hash_func(&m2, h2, &interner)?);
        assert_eq!(
            alpha_hash_module(&m1, &interner)?,
            alpha_hash_module(&m2, &interner)?
        );
        f_digests.push(df1);
        g_digests.push(dg1);
        h_digests.push(dh1);
    }

    // Editing peer `g` (c = 1, 2, 3) MUST change `f`, `g`, AND caller `h` every time!
    for i in 0..3 {
        for j in (i + 1)..3 {
            assert_ne!(f_digests[i], f_digests[j]);
            assert_ne!(g_digests[i], g_digests[j]);
            assert_ne!(h_digests[i], h_digests[j]);
        }
    }
    Ok(())
}

#[test]
fn alpha_hash_and_scope_validator_cover_malformed_entry_call_cycle_and_scope_errors() -> TestRes {
    let mut interner = Interner::new();
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let fn_sym = interner.intern("f");

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(fn_sym, &[ParamSpec::new(int_f.clone())], true, span)?;
    b.set_entry(fid);
    let (n_c, v_c) = b.emit_const(r0, ConstVal::Int(Int::from(5)), int_f.clone(), span)?;
    let (n_add, v_add) = b.emit_prim(r0, PrimOp::Add, &[ps[0], v_c], int_f.clone(), span)?;
    b.set_region_results(r0, &[v_add])?;
    let base = b.finish();

    // 1. Out-of-bounds module.entry -> FuncOutOfBounds.
    let mut bad_entry = base.clone();
    bad_entry.entry = Some(FuncId(99));
    assert!(matches!(
        alpha_hash_module(&bad_entry, &interner),
        Err(ZirError::FuncOutOfBounds {
            func: FuncId(99),
            ..
        })
    ));

    // 2. Out-of-bounds func.body -> RegionOutOfBounds.
    let mut bad_body = base.clone();
    bad_body.funcs.get_mut(fid).ok_or("f")?.body = RegionId(99);
    assert!(matches!(
        alpha_hash_module(&bad_body, &interner),
        Err(ZirError::RegionOutOfBounds {
            region: RegionId(99),
            ..
        })
    ));

    // 3. Out-of-bounds node in region -> NodeOutOfBounds.
    let mut bad_node = base.clone();
    bad_node
        .regions
        .get_mut(r0)
        .ok_or("r0")?
        .nodes
        .push(zed_zir::NodeId(99));
    assert!(matches!(
        alpha_hash_module(&bad_node, &interner),
        Err(ZirError::NodeOutOfBounds {
            node: zed_zir::NodeId(99),
            ..
        })
    ));

    // 4. Direct call to out-of-bounds FuncId -> FuncOutOfBounds.
    let mut bad_call = base.clone();
    bad_call.nodes.get_mut(n_add).ok_or("n_add")?.kind = zed_zir::NodeKind::Apply {
        target: ApplyTarget::Direct(FuncId(99)),
    };
    assert!(matches!(
        alpha_hash_module(&bad_call, &interner),
        Err(ZirError::FuncOutOfBounds {
            func: FuncId(99),
            ..
        })
    ));

    // 5. Intra-region value cycle -> ValueCycle in region_topo_order.
    let mut cyc = base.clone();
    let idx = u32::try_from(cyc.value_pool.len()).map_err(|_| "u32")?;
    cyc.value_pool.push(v_add);
    cyc.nodes.get_mut(n_c).ok_or("n_c")?.inputs = zed_zir::IdSpan::new(idx, 1);
    assert!(matches!(
        alpha_hash_module(&cyc, &interner),
        Err(ZirError::ValueCycle { .. })
    ));

    // 6. Unbound value in node input & region result -> ScopeViolation.
    let mut b2 = ModuleBuilder::new();
    let (_, r_a, pa) = b2.begin_function(
        interner.intern("a"),
        &[ParamSpec::new(int_f.clone())],
        false,
        span,
    )?;
    b2.set_region_results(r_a, &[pa[0]])?;
    let (_, r_b, pb) = b2.begin_function(
        interner.intern("b"),
        &[ParamSpec::new(int_f.clone())],
        true,
        span,
    )?;
    let (_, v_bad) = b2.emit_prim(r_b, PrimOp::Add, &[pa[0], pb[0]], int_f.clone(), span)?;
    b2.set_region_results(r_b, &[v_bad])?;
    let m_scope_in = b2.finish();
    assert!(matches!(
        alpha_hash_region(&m_scope_in, r_b, &interner),
        Err(ZirError::ScopeViolation {
            use_node: Some(_),
            ..
        })
    ));

    let mut b3 = ModuleBuilder::new();
    let (_, r_a3, pa3) = b3.begin_function(
        interner.intern("a3"),
        &[ParamSpec::new(int_f.clone())],
        false,
        span,
    )?;
    b3.set_region_results(r_a3, &[pa3[0]])?;
    let (_, r_b3, _) =
        b3.begin_function(interner.intern("b3"), &[ParamSpec::new(int_f)], true, span)?;
    b3.set_region_results(r_b3, &[pa3[0]])?;
    let m_scope_res = b3.finish();
    assert!(matches!(
        alpha_hash_region(&m_scope_res, r_b3, &interner),
        Err(ZirError::ScopeViolation { use_node: None, .. })
    ));
    // Also exercise validate_scope RegionParam keypath cross-region ScopeViolation.
    let mut m_kp_scope = m_scope_res;
    m_kp_scope
        .regions
        .get_mut(r_b3)
        .ok_or("r_b3")?
        .results
        .clear();
    m_kp_scope.keypaths.push(zed_zir::ValueKeyPath::derived(
        m_kp_scope.regions.get(r_b3).ok_or("r_b3")?.params[0],
        pa3[0],
        zed_zir::LineageTransform::Preserve,
        zed_zir::KeyPath::root(),
        zed_zir::OriginDescriptor::synthetic(),
    ));
    assert!(matches!(
        validate_module(&m_kp_scope),
        Err(ZirError::ScopeViolation { use_node: None, .. })
    ));
    Ok(())
}
