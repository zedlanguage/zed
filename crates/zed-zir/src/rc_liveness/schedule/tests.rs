//! Unit tests for Perceus liveness schedule tightening and error paths.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;

use crate::{
    ConstVal, EdgeFact, ModuleBuilder, NodeId, ParamSpec, PrimOp, RegionKind, ValueId, ZirError,
    ZirType, analyze_liveness,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn schedule_hoists_borrow_read_with_local_dep_and_covers_region_exit() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let f_sym = interner.intern("hoist_dep");
    let (_, body, params) = b.begin_function(
        f_sym,
        &[ParamSpec::new(EdgeFact::typed(arr_ty.clone()))],
        true,
        Span::synthetic(),
    )?;
    let arr = params[0];
    let (_, c0) = b.emit_const(
        body,
        ConstVal::Int(Int::from(0)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let (_, c1) = b.emit_const(
        body,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let (set_node, arr2) = b.emit_prim(
        body,
        PrimOp::ArraySet,
        &[arr, c0, c1],
        EdgeFact::typed(arr_ty.clone()),
        Span::synthetic(),
    )?;
    let (idx_node, idx) = b.emit_const(
        body,
        ConstVal::Int(Int::from(0)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let (elem_node, elem) = b.emit_prim(
        body,
        PrimOp::ArrayGet,
        &[arr, idx],
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let (_, unused) = b.emit_const(
        body,
        ConstVal::Int(Int::from(9)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let tup_ty = ZirType::Tuple(vec![arr_ty, ZirType::Int]);
    let (_, ret) = b.emit_prim(
        body,
        PrimOp::TupleMake,
        &[arr2, elem],
        EdgeFact::typed(tup_ty),
        Span::synthetic(),
    )?;
    b.set_region_results(body, &[ret])?;
    let m = b.finish();

    let lv = analyze_liveness(&m)?;
    let Some(reg_lv) = lv.region(body) else {
        return Err("missing body liveness".into());
    };
    let order = &reg_lv.node_order;
    let p_idx = order.iter().position(|&n| n == idx_node);
    let p_elem = order.iter().position(|&n| n == elem_node);
    let p_set = order.iter().position(|&n| n == set_node);
    assert!(p_idx < p_elem && p_elem < p_set);
    assert!(lv.is_live_after(ret, 0));
    assert!(!lv.is_live_after(unused, 0));
    Ok(())
}

#[test]
fn schedule_handles_else_param_result_write_hole_and_oob_error() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let f1 = interner.intern("else_param");
    let f2 = interner.intern("else_param_dup");
    let (_, body, params) = b.begin_function(
        f1,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
        true,
        Span::synthetic(),
    )?;
    let x = params[0];
    let (eb, ep) = b.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
    )?;
    let _ = b.emit_const(
        eb,
        ConstVal::Int(Int::from(10)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let _ = b.emit_const(
        eb,
        ConstVal::Int(Int::from(11)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    b.set_region_results(eb, &[ep[0]])?;
    let (eh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)))],
    )?;
    let (_, z) = b.emit_const(
        eh,
        ConstVal::Int(Int::from(0)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    b.set_region_results(eh, &[z])?;
    let (_, outs) = b.emit_else_handle(
        body,
        eb,
        &[],
        Some(eh),
        &[x],
        &[EdgeFact::typed(ZirType::Int)],
        Span::synthetic(),
    )?;
    let r = outs[0];
    let (_, hole) = b.emit_const(
        body,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let _ = b.emit_prim(
        body,
        PrimOp::WriteHoleSlot,
        &[hole, r],
        EdgeFact::typed(ZirType::Unit),
        Span::synthetic(),
    )?;
    b.set_region_results(body, &[r])?;
    b.add_function(f2, body, false, Span::synthetic())?;
    let mut m = b.finish();
    assert!(analyze_liveness(&m).is_ok());

    if let Some(reg) = m.regions.get_mut(body) {
        reg.nodes.push(NodeId(9999));
    }
    assert!(matches!(
        analyze_liveness(&m),
        Err(ZirError::NodeOutOfBounds { .. })
    ));
    Ok(())
}

#[test]
fn liveness_and_schedule_cover_anchored_dep_outer_else_result_and_value_oob() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let f = interner.intern("anchored_dep");
    let (_, body, params) = b.begin_function(
        f,
        &[ParamSpec::new(EdgeFact::typed(arr_ty.clone()))],
        true,
        Span::synthetic(),
    )?;
    let arr = params[0];
    let (_, c0) = b.emit_const(
        body,
        ConstVal::Int(Int::from(0)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let (_, c1) = b.emit_const(
        body,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    // Anchored local producer (ArraySet) producing `arr1`, then another ArraySet on `arr1`,
    // then a promoted ArrayGet reading `arr1` (its producer `arr1` is anchored!).
    let (_, arr1) = b.emit_prim(
        body,
        PrimOp::ArraySet,
        &[arr, c0, c1],
        EdgeFact::typed(arr_ty.clone()),
        Span::synthetic(),
    )?;
    let (_, arr2) = b.emit_prim(
        body,
        PrimOp::ArraySet,
        &[arr1, c0, c1],
        EdgeFact::typed(arr_ty.clone()),
        Span::synthetic(),
    )?;
    let (_, elem) = b.emit_prim(
        body,
        PrimOp::ArrayGet,
        &[arr1, c0],
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    // ElseBody with >= 2 nodes returning an outer value (`c0`) -> hits def.region != rid.
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let _ = b.emit_const(
        eb,
        ConstVal::Int(Int::from(1)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    let _ = b.emit_const(
        eb,
        ConstVal::Int(Int::from(2)),
        EdgeFact::typed(ZirType::Int),
        Span::synthetic(),
    )?;
    b.set_region_results(eb, &[c0])?;
    let (eh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)))],
    )?;
    b.set_region_results(eh, &[c1])?;
    let _ = b.emit_else_handle(
        body,
        eb,
        &[],
        Some(eh),
        &[],
        &[EdgeFact::typed(ZirType::Int)],
        Span::synthetic(),
    )?;
    let _ = b.emit_else_handle(
        body,
        eb,
        &[],
        Some(eh),
        &[],
        &[EdgeFact::typed(ZirType::Int)],
        Span::synthetic(),
    )?;
    let tup_ty = ZirType::Tuple(vec![arr_ty, ZirType::Int]);
    let (_, ret) = b.emit_prim(
        body,
        PrimOp::TupleMake,
        &[arr2, elem],
        EdgeFact::typed(tup_ty),
        Span::synthetic(),
    )?;
    b.set_region_results(body, &[ret])?;
    let mut m = b.finish();
    assert!(analyze_liveness(&m).is_ok());

    // ValueOutOfBounds in region results hits record_use error propagation in rc_liveness.
    let mut m_res_oob = m.clone();
    if let Some(reg) = m_res_oob.regions.get_mut(body) {
        reg.results.push(ValueId(9999));
    }
    assert!(matches!(
        analyze_liveness(&m_res_oob),
        Err(ZirError::ValueOutOfBounds { .. })
    ));

    // ValueOutOfBounds in node inputs hits record_node_uses error propagation in rc_liveness.
    if let Some(nid) = m.regions.get(body).and_then(|r| r.nodes.last().copied())
        && let Some(node) = m.nodes.get(nid)
        && node.inputs.len > 0
        && let Some(slot) = m.value_pool.get_mut(node.inputs.start as usize)
    {
        *slot = ValueId(9999);
    }
    assert!(matches!(
        analyze_liveness(&m),
        Err(ZirError::ValueOutOfBounds { .. })
    ));
    Ok(())
}
