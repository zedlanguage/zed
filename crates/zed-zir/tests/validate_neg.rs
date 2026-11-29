//! Negative validation tests for table lengths, bounds, cycles, ownership, and scoping.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, Congruence, ConstId, ConstVal, DomainSummary, EdgeFact, FuncDef, FuncId, IdSpan,
    IntInterval, ModuleBuilder, NodeId, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind, ValueId,
    ZirError, ZirModule, ZirType, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn simple_module(interner: &mut Interner) -> Result<ZirModule, Box<dyn Error>> {
    let f = interner.intern("f");
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (fid, r0, p0) = b.begin_function(f, &[ParamSpec::new(int_f.clone())], true, span)?;
    b.set_entry(fid);
    let (_, c) = b.emit_const(r0, ConstVal::Int(Int::from(1)), int_f.clone(), span)?;
    let (_, sum) = b.emit_prim(r0, PrimOp::Add, &[p0[0], c], int_f, span)?;
    b.set_region_results(r0, &[sum])?;
    Ok(b.finish())
}

#[test]
fn rejects_table_mismatches_edge_fact_invariants_and_oob_handles() -> TestRes {
    let mut interner = Interner::new();
    let base = simple_module(&mut interner)?;
    validate_module(&base)?;

    let mut bad_facts = base.clone();
    bad_facts.edge_facts.pop();
    assert!(matches!(
        validate_module(&bad_facts),
        Err(ZirError::EdgeFactTableMismatch { .. })
    ));

    let mut bad_spans = base.clone();
    bad_spans.node_spans.pop();
    assert!(matches!(
        validate_module(&bad_spans),
        Err(ZirError::NodeSpanTableMismatch { .. })
    ));

    let mut bad_entry = base.clone();
    bad_entry.entry = Some(FuncId(99));
    assert!(matches!(
        validate_module(&bad_entry),
        Err(ZirError::FuncOutOfBounds { .. })
    ));

    let mut bad_alias_reg = base.clone();
    bad_alias_reg.edge_facts[0].alias = AliasClass::Region(RegionId(77));
    assert!(matches!(
        validate_module(&bad_alias_reg),
        Err(ZirError::RegionOutOfBounds { .. })
    ));

    let mut bad_iv = base.clone();
    bad_iv.edge_facts[0].domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::from(9),
        Int::from(1),
    )));
    assert!(matches!(
        validate_module(&bad_iv),
        Err(ZirError::InvalidEdgeFact { .. })
    ));

    let mut bad_cong = base.clone();
    bad_cong.edge_facts[0].domain = Some(DomainSummary {
        congruence: Some(Congruence {
            rem: Int::from(5),
            modulus: Int::from(3),
        }),
        ..DomainSummary::default()
    });
    assert!(matches!(
        validate_module(&bad_cong),
        Err(ZirError::InvalidEdgeFact { .. })
    ));

    let mut bad_const = base.clone();
    bad_const.nodes.get_mut(NodeId(0)).ok_or("n0")?.kind = NodeKind::Const(ConstId(42));
    assert!(matches!(
        validate_module(&bad_const),
        Err(ZirError::ConstOutOfBounds { .. })
    ));

    let mut bad_pool = base.clone();
    bad_pool.nodes.get_mut(NodeId(1)).ok_or("n1")?.inputs = IdSpan::new(0, 999);
    assert!(matches!(
        validate_module(&bad_pool),
        Err(ZirError::PoolRangeOutOfBounds { .. })
    ));

    let mut bad_node = base.clone();
    bad_node
        .regions
        .get_mut(RegionId(0))
        .ok_or("r0")?
        .nodes
        .push(NodeId(99));
    assert!(matches!(
        validate_module(&bad_node),
        Err(ZirError::NodeOutOfBounds { .. })
    ));

    let mut bad_val = base.clone();
    bad_val.regions.get_mut(RegionId(0)).ok_or("r0")?.results = vec![ValueId(99)];
    assert!(matches!(
        validate_module(&bad_val),
        Err(ZirError::ValueOutOfBounds { .. })
    ));
    Ok(())
}

#[test]
fn rejects_cycles_ownership_errors_and_scoping_violations() -> TestRes {
    let mut interner = Interner::new();
    let f = interner.intern("f");
    let g = interner.intern("g");
    let span = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);

    // 1. Intra-region value cycle (n0 <-> n1) caught by zed_ds::topo_sort.
    let mut m = simple_module(&mut interner)?;
    let idx = m.value_pool.len() as u32;
    m.value_pool.push(ValueId(2));
    let n0 = m.nodes.get_mut(NodeId(0)).ok_or("n0")?;
    n0.kind = NodeKind::Prim(PrimOp::Neg);
    n0.inputs = IdSpan::new(idx, 1);
    assert!(matches!(
        validate_module(&m),
        Err(ZirError::ValueCycle { .. })
    ));

    // 2. Duplicate node ownership.
    let mut dup_node = simple_module(&mut interner)?;
    dup_node
        .regions
        .get_mut(RegionId(0))
        .ok_or("r0")?
        .nodes
        .push(NodeId(0));
    assert!(matches!(
        validate_module(&dup_node),
        Err(ZirError::DuplicateNodeOwnership { .. })
    ));

    // 3. Duplicate region ownership.
    let mut dup_reg = simple_module(&mut interner)?;
    dup_reg.funcs.push(FuncDef {
        name: g,
        body: RegionId(0),
        exported: false,
        span,
    });
    assert!(matches!(
        validate_module(&dup_reg),
        Err(ZirError::DuplicateRegionOwnership { .. })
    ));

    // 4. Region cycle (r0 owns r0 as Theta body).
    let mut b = ModuleBuilder::new();
    let (r_loop, p_loop) =
        b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, outs) = b.emit_theta(
        r_loop,
        r_loop,
        &[p_loop[0]],
        std::slice::from_ref(&int_f),
        span,
    )?;
    let (_, c_false) = b.emit_const(
        r_loop,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        span,
    )?;
    b.set_region_results(r_loop, &[c_false, outs[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::RegionCycle { .. })
    ));

    // 5. Sibling Gamma branch value leak.
    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(f, &[ParamSpec::typed(None, ZirType::Bool)], true, span)?;
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, v_br0) = b.emit_const(br0, ConstVal::Int(Int::from(1)), int_f.clone(), span)?;
    b.set_region_results(br0, &[v_br0])?;
    let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, bad_use) = b.emit_prim(br1, PrimOp::Neg, &[v_br0], int_f.clone(), span)?;
    b.set_region_results(br1, &[bad_use])?;
    let (_, g_out) = b.emit_gamma(
        r0,
        p0[0],
        &[],
        &[br0, br1],
        std::slice::from_ref(&int_f),
        span,
    )?;
    b.set_region_results(r0, &[g_out[0]])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::ScopeViolation { .. })
    ));

    // 6. Forward lexical capture from child Lambda to later node in parent region.
    let mut b = ModuleBuilder::new();
    let (_, r0, _) = b.begin_function(f, &[], true, span)?;
    let (r_lam, _) = b.create_region(RegionKind::Lambda, &[])?;
    let (_, lam_val) = b.emit_lambda(r0, r_lam, 0, 1, &[], EdgeFact::unknown(), span)?;
    let (_, v_later) = b.emit_const(r0, ConstVal::Int(Int::from(9)), int_f, span)?;
    b.set_region_results(r_lam, &[v_later])?;
    b.set_region_results(r0, &[lam_val])?;
    assert!(matches!(
        validate_module(&b.finish()),
        Err(ZirError::ScopeViolation { .. })
    ));
    Ok(())
}
