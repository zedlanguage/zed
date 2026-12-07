//! `#1077` regressions for `PB10 P0-3`: `infer_aliases` ignores untrusted input
//! `AliasClass::Unique` annotations and classifies `NodeKind::Const` as `AliasClass::Shared`
//! so Perceus RC planning never emits unsound `TryReuse` or `DismantleTake` on aliased/const values.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, ModuleBuilder, NodeId, ParamSpec, PrimOp, RcOp, RegionId,
    RegionKind, ValueId, ZirError, ZirType, analyze_liveness, plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn b10_p0_3_untrusted_unique_param_and_const_never_classify_as_unique() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let tup2_ty = ZirType::Tuple(vec![ZirType::Str, ZirType::Str]);
    let fake_unique_tup = EdgeFact::typed(tup2_ty.clone()).with_alias(AliasClass::Unique);
    let str_f = EdgeFact::typed(ZirType::Str);
    let fake_unique_str = EdgeFact::typed(ZirType::Str).with_alias(AliasClass::Unique);

    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(
        interner.intern("alias_check"),
        &[ParamSpec::new(fake_unique_tup)],
        true,
        syn,
    )?;
    // Static string constant forged with `AliasClass::Unique`.
    let (_, c_str) = b.emit_const(r0, ConstVal::Str("static".to_owned()), fake_unique_str, syn)?;
    let (_, f0) = b.emit_prim(r0, PrimOp::TupleGet(0), &[p0[0]], str_f.clone(), syn)?;
    let (_, f1) = b.emit_prim(r0, PrimOp::TupleGet(1), &[p0[0]], str_f, syn)?;
    let (_, rebuilt) = b.emit_prim(
        r0,
        PrimOp::TupleMake,
        &[f0, c_str],
        EdgeFact::typed(tup2_ty),
        syn,
    )?;
    let (_, out_pair) = b.emit_prim(
        r0,
        PrimOp::TupleMake,
        &[rebuilt, f1],
        EdgeFact::typed(ZirType::Tuple(vec![
            ZirType::Tuple(vec![ZirType::Str, ZirType::Str]),
            ZirType::Str,
        ])),
        syn,
    )?;
    b.set_region_results(r0, &[out_pair])?;
    let module = b.finish();

    let plan = plan_module_rc(&module)?;
    assert_ne!(
        plan.inferred_alias.get(p0[0]).copied(),
        Some(AliasClass::Unique),
        "untrusted input EdgeFact::alias = Unique must be ignored"
    );
    assert_eq!(
        plan.inferred_alias.get(c_str).copied(),
        Some(AliasClass::Shared),
        "NodeKind::Const must be classified as Shared, never Unique"
    );

    verify_rc_balance(&module, &plan)?;
    for (_, nops) in plan.node_ops.iter() {
        for op in &nops.pre {
            assert!(
                !matches!(op, RcOp::TryReuse { from, .. } if *from == c_str),
                "static Const value must never be reused in-place"
            );
        }
    }
    Ok(())
}

#[test]
fn b10_p1_1_demand_index_rmq_table_over_16_regions() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let str_f = EdgeFact::typed(ZirType::Str);
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str, ZirType::Str]));
    let mut b = ModuleBuilder::new();
    let (_, root, rps) = b.begin_function(
        interner.intern("rmq_many_gammas"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(str_f.clone()),
        ],
        true,
        syn,
    )?;
    // Create 20 sequential gammas whose branches demand `rps[1]` owned (>16 triggers RMQ table)
    // plus duplicate owned uses in one branch (`tins.last() == Some(&t)`).
    let mut last_out = rps[1];
    for i in 0..20usize {
        let (bt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, t) = if i == 0 {
            let (_, pair) =
                b.emit_prim(bt, PrimOp::TupleMake, &[rps[1], rps[1]], tup_f.clone(), syn)?;
            let (_, f0) = b.emit_prim(bt, PrimOp::TupleGet(0), &[pair], str_f.clone(), syn)?;
            (NodeId(0), f0)
        } else {
            b.emit_prim(
                bt,
                PrimOp::TupleMake,
                &[rps[1], last_out],
                tup_f.clone(),
                syn,
            )
            .and_then(|(_, p)| b.emit_prim(bt, PrimOp::TupleGet(0), &[p], str_f.clone(), syn))?
        };
        b.set_region_results(bt, &[t])?;
        let (be, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(be, &[last_out])?;
        let (_, go) = b.emit_gamma(
            root,
            rps[0],
            &[],
            &[bt, be],
            std::slice::from_ref(&str_f),
            syn,
        )?;
        last_out = go[0];
    }
    b.set_region_results(root, &[last_out])?;
    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    Ok(())
}

#[test]
fn b10_p1_1_liveness_cycle_orphan_and_oob_guards() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);

    // 1. Orphan root region (not owned by any function or structural node).
    let mut b_orph = ModuleBuilder::new();
    let (_, r0, p0) = b_orph.begin_function(
        interner.intern("with_orphan"),
        &[ParamSpec::new(int_f.clone())],
        true,
        syn,
    )?;
    b_orph.set_region_results(r0, &[p0[0]])?;
    let (r_orphan, p_orph) =
        b_orph.create_region(RegionKind::Function, &[ParamSpec::new(int_f.clone())])?;
    b_orph.set_region_results(r_orphan, &[p_orph[0]])?;
    let m_orph = b_orph.finish();
    let live_orph = analyze_liveness(&m_orph)?;
    assert!(live_orph.region(r_orphan).is_some());

    // 2. Out-of-bounds node id in region triggers `NodeOutOfBounds`.
    let mut m_oob = m_orph.clone();
    if let Some(reg) = m_oob.regions.get_mut(r0) {
        reg.nodes.push(NodeId(9999));
    }
    assert!(matches!(
        analyze_liveness(&m_oob),
        Err(ZirError::NodeOutOfBounds { .. })
    ));

    // 3. Value cycle inside region triggers `ZirError::ValueCycle`.
    let mut b_cyc = ModuleBuilder::new();
    let (_, rc, pc) = b_cyc.begin_function(
        interner.intern("cyc"),
        &[ParamSpec::new(int_f.clone())],
        true,
        syn,
    )?;
    let (n1, v1) = b_cyc.emit_prim(rc, PrimOp::Add, &[pc[0], pc[0]], int_f.clone(), syn)?;
    let (n2, v2) = b_cyc.emit_prim(rc, PrimOp::Add, &[v1, v1], int_f, syn)?;
    b_cyc.set_region_results(rc, &[v2])?;
    let mut m_cyc = b_cyc.finish();
    // Point n1's first input at v2 to synthesize a 2-node value cycle.
    if let Some(node1) = m_cyc.nodes.get(n1) {
        let idx = node1.inputs.start as usize;
        if let Some(slot) = m_cyc.value_pool.get_mut(idx) {
            *slot = v2;
        }
    }
    let _ = n2;
    assert!(matches!(
        analyze_liveness(&m_cyc),
        Err(ZirError::ValueCycle { .. })
    ));
    Ok(())
}

#[test]
fn b10_p1_1_liveness_value_and_region_oob_guards() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // 1. Out-of-bounds ValueId in results triggers `ValueOutOfBounds`.
    let mut b_v = ModuleBuilder::new();
    let (_, rv, pv) =
        b_v.begin_function(interner.intern("voob"), &[ParamSpec::new(int_f)], true, syn)?;
    b_v.set_region_results(rv, &[pv[0]])?;
    let mut m_voob = b_v.finish();
    if let Some(reg) = m_voob.regions.get_mut(rv) {
        reg.results.push(ValueId(9999));
    }
    assert!(matches!(
        analyze_liveness(&m_voob),
        Err(ZirError::ValueOutOfBounds { .. })
    ));

    // 2. Out-of-bounds child RegionId in Gamma triggers `RegionOutOfBounds`.
    let mut b_roob = ModuleBuilder::new();
    let (_, rr, pr) = b_roob.begin_function(
        interner.intern("roob"),
        &[ParamSpec::new(bool_f.clone())],
        true,
        syn,
    )?;
    let (rb0, _) = b_roob.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c0) = b_roob.emit_const(rb0, ConstVal::Bool(true), bool_f.clone(), syn)?;
    b_roob.set_region_results(rb0, &[c0])?;
    let (rb1, _) = b_roob.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = b_roob.emit_const(rb1, ConstVal::Bool(false), bool_f.clone(), syn)?;
    b_roob.set_region_results(rb1, &[c1])?;
    let (_, go) = b_roob.emit_gamma(
        rr,
        pr[0],
        &[],
        &[rb0, rb1],
        std::slice::from_ref(&bool_f),
        syn,
    )?;
    b_roob.set_region_results(rr, &[go[0]])?;
    let mut m_roob = b_roob.finish();
    if let Some(slot) = m_roob.region_pool.first_mut() {
        *slot = RegionId(9999);
    }
    assert!(matches!(
        analyze_liveness(&m_roob),
        Err(ZirError::RegionOutOfBounds { .. })
    ));
    Ok(())
}
