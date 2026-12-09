//! Direct unit-coverage suite for `zed-stage::interval_set_pe` and
//! `zed-stage::interval_set_pe_rewrite` (both rebuild and in-place metadata paths).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_stage::fold_static_interval_sets;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, INTERVAL_SET_MAKE_MAGIC, KeyPath, ModuleBuilder,
    NodeKind, OriginDescriptor, ParamSpec, PrimOp, RegionKind, ValueKeyPath, ZirError, ZirModule,
    ZirType, validate_module,
};

fn build_helper_fn(
    mb: &mut ModuleBuilder,
    interner: &mut Interner,
    sp: Span,
) -> Result<FuncId, ZirError> {
    let int_f = EdgeFact::typed(ZirType::Int);
    let rng_f = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let (h_rid, _) = mb.create_region(RegionKind::Function, &[])?;
    let (_, c0) = mb.emit_const(h_rid, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, c10) = mb.emit_const(h_rid, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;
    let (_, r1) = mb.emit_prim(
        h_rid,
        PrimOp::RangeMake { inclusive: true },
        &[c0, c10],
        rng_f.clone(),
        sp,
    )?;
    let (_, c20) = mb.emit_const(h_rid, ConstVal::Int(Int::from(20)), int_f.clone(), sp)?;
    let (_, c31) = mb.emit_const(h_rid, ConstVal::Int(Int::from(31)), int_f, sp)?;
    let (_, r2) = mb.emit_prim(
        h_rid,
        PrimOp::RangeMake { inclusive: false },
        &[c20, c31],
        rng_f,
        sp,
    )?;
    let (_, arr) = mb.emit_prim(
        h_rid,
        PrimOp::ArrayMake,
        &[r1, r2],
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown))),
        sp,
    )?;
    let (_, mk) = mb.emit_const(
        h_rid,
        ConstVal::Bytes(INTERVAL_SET_MAKE_MAGIC.to_vec()),
        EdgeFact::typed(ZirType::Unit),
        sp,
    )?;
    let (_, iset) = mb.emit_prim(
        h_rid,
        PrimOp::SetMake,
        &[mk, arr],
        EdgeFact::typed(ZirType::Record(Vec::new())),
        sp,
    )?;
    mb.set_region_results(h_rid, &[iset])?;
    mb.add_function(interner.intern("helper"), h_rid, false, sp)
}

fn build_pe_test_module(with_meta: bool, ct_contains: bool) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let helper_fid = build_helper_fn(&mut mb, &mut interner, sp)?;

    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let is_f = EdgeFact::typed(ZirType::Record(Vec::new()));
    let (m_rid, params) = mb.create_region(
        RegionKind::Function,
        &[ParamSpec {
            name: None,
            fact: int_f.clone(),
        }],
    )?;
    let (_, s_vals) = mb.emit_apply(
        m_rid,
        ApplyTarget::Direct(helper_fid),
        &[],
        std::slice::from_ref(&is_f),
        sp,
    )?;
    let s = s_vals[0];
    let (_, c5) = mb.emit_const(m_rid, ConstVal::Int(Int::from(5)), int_f.clone(), sp)?;
    let (_, c25) = mb.emit_const(m_rid, ConstVal::Int(Int::from(25)), int_f.clone(), sp)?;
    let (_, r_sub) = mb.emit_prim(
        m_rid,
        PrimOp::RangeMake { inclusive: true },
        &[c5, c25],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp,
    )?;
    let (_, s_diff) = mb.emit_prim(m_rid, PrimOp::SetDiff, &[s, r_sub], is_f.clone(), sp)?;
    let (_, s_inter) = mb.emit_prim(m_rid, PrimOp::SetInter, &[s, r_sub], is_f.clone(), sp)?;
    let (_, s_union) = mb.emit_prim(m_rid, PrimOp::SetUnion, &[s_diff, s_inter], is_f, sp)?;
    let op = if ct_contains {
        PrimOp::RangeContains
    } else {
        PrimOp::SetContains
    };
    let (_, hit) = mb.emit_prim(m_rid, op, &[s_union, params[0]], bool_f.clone(), sp)?;
    let (_, not_hit) = mb.emit_prim(m_rid, PrimOp::Not, &[hit], bool_f.clone(), sp)?;
    let (_, static_hit) = mb.emit_prim(m_rid, op, &[s_union, c5], bool_f.clone(), sp)?;
    let (_, tot) = mb.emit_prim(m_rid, PrimOp::SetLen, &[s_union], int_f.clone(), sp)?;
    let (_, cnt) = mb.emit_prim(m_rid, PrimOp::RangeLen, &[s_union], int_f.clone(), sp)?;
    let (_, zero) = mb.emit_const(m_rid, ConstVal::Int(Int::zero()), int_f, sp)?;
    let (_, is_emp) = mb.emit_prim(m_rid, PrimOp::Eq, &[cnt, zero], bool_f, sp)?;
    let (_, tup) = mb.emit_prim(
        m_rid,
        PrimOp::TupleMake,
        &[not_hit, static_hit, tot, cnt, is_emp],
        EdgeFact::unknown(),
        sp,
    )?;
    mb.set_region_results(m_rid, &[tup])?;
    let main_fid = mb.add_function(interner.intern("main"), m_rid, true, sp)?;
    mb.set_entry(main_fid);
    let mut module = mb.finish();
    if with_meta {
        module.keypaths.push(ValueKeyPath::root(
            params[0],
            KeyPath::root(),
            OriginDescriptor::synthetic(),
        ));
    }
    Ok(module)
}

#[test]
fn fold_static_interval_sets_covers_rebuild_and_in_place_paths() -> Result<(), ZirError> {
    for with_meta in [false, true] {
        for ct in [false, true] {
            let m = build_pe_test_module(with_meta, ct)?;
            assert!(validate_module(&m).is_ok());
            let (folded, count) = fold_static_interval_sets(m)?;
            assert!(count >= 5, "expected >= 5 rewrites, got {count}");
            assert!(
                validate_module(&folded).is_ok(),
                "invalid folded ZIR (meta={with_meta}, ct={ct})"
            );
            let has_test = folded
                .nodes
                .iter_enumerated()
                .any(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::RangeContains)));
            assert!(has_test, "expected static TestIntervalSet node");
        }
    }
    // Also exercise direct static folding of TestIntervalSet on a constant int + non-pure helper.
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (h_rid, h_ps) = mb.create_region(
        RegionKind::Function,
        &[ParamSpec {
            name: None,
            fact: EdgeFact::typed(ZirType::Int),
        }],
    )?;
    let spec =
        zed_zir::TestIntervalSetSpec::new(vec![zed_zir::ZirInterval { lo: 0, hi: 10 }], false);
    let (_, c5) = mb.emit_const(
        h_rid,
        ConstVal::Int(Int::from(5)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, static_t) = zed_zir::emit_test_interval_set(&mut mb, h_rid, c5, &spec, sp)?;
    let (_, dyn_t) = zed_zir::emit_test_interval_set(&mut mb, h_rid, h_ps[0], &spec, sp)?;
    let (_, both) = mb.emit_prim(
        h_rid,
        PrimOp::And,
        &[static_t, dyn_t],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    mb.set_region_results(h_rid, &[both])?;
    let fid = mb.add_function(interner.intern("main"), h_rid, true, sp)?;
    mb.set_entry(fid);
    let (folded, cnt) = fold_static_interval_sets(mb.finish())?;
    assert_eq!(cnt, 1);
    assert!(validate_module(&folded).is_ok());
    Ok(())
}

#[test]
fn fold_static_interval_sets_skips_non_int_scrutinee_for_atom_safety() -> Result<(), ZirError> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let helper_fid = build_helper_fn(&mut mb, &mut interner, sp)?;
    let (m_rid, params) = mb.create_region(
        RegionKind::Function,
        &[ParamSpec {
            name: None,
            fact: EdgeFact::unknown(),
        }],
    )?;
    let is_f = EdgeFact::typed(ZirType::Record(Vec::new()));
    let (_, s_vals) = mb.emit_apply(
        m_rid,
        ApplyTarget::Direct(helper_fid),
        &[],
        std::slice::from_ref(&is_f),
        sp,
    )?;
    let (_, hit) = mb.emit_prim(
        m_rid,
        PrimOp::SetContains,
        &[s_vals[0], params[0]],
        EdgeFact::unknown(),
        sp,
    )?;
    mb.set_region_results(m_rid, &[hit])?;
    let main_fid = mb.add_function(interner.intern("main"), m_rid, true, sp)?;
    mb.set_entry(main_fid);
    let m = mb.finish();
    let (folded, count) = fold_static_interval_sets(m)?;
    assert_eq!(count, 0, "non-Int scrutinee must not fold SetContains");
    assert!(
        folded
            .nodes
            .iter_enumerated()
            .any(|(_, n)| matches!(n.kind, NodeKind::Prim(PrimOp::SetContains))),
        "expected SetContains preserved for boxed/union scrutinee"
    );
    assert!(validate_module(&folded).is_ok());
    Ok(())
}

#[test]
fn singleton_and_empty_range_fold_to_one_distinct_element() -> Result<(), ZirError> {
    let mut names = Interner::new();
    let mut builder = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (_, body, _) = builder.begin_function(names.intern("count"), &[], true, sp)?;
    let int = EdgeFact::typed(ZirType::Int);
    let (_, n) = builder.emit_const(body, ConstVal::Int(Int::from(7)), int.clone(), sp)?;
    let (_, empty) = builder.emit_prim(
        body,
        PrimOp::RangeMake { inclusive: false },
        &[n, n],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp,
    )?;
    let (_, marker) = builder.emit_const(
        body,
        ConstVal::Bytes(INTERVAL_SET_MAKE_MAGIC.to_vec()),
        EdgeFact::typed(ZirType::Unit),
        sp,
    )?;
    let (_, set) = builder.emit_prim(
        body,
        PrimOp::SetMake,
        &[marker, n, empty, n],
        EdgeFact::typed(ZirType::Record(Vec::new())),
        sp,
    )?;
    let (_, count) = builder.emit_prim(body, PrimOp::SetLen, &[set], int, sp)?;
    builder.set_region_results(body, &[count])?;
    let (folded, count) = fold_static_interval_sets(builder.finish())?;
    assert_eq!(count, 1);
    validate_module(&folded)?;
    let result = folded.regions.get(body).expect("retained body").results[0];
    let constant = folded.values.get(result).and_then(|value| {
        let zed_zir::ValueOrigin::NodeOutput { node, .. } = value.origin else {
            return None;
        };
        let NodeKind::Const(id) = folded.nodes.get(node)?.kind else {
            return None;
        };
        folded.const_val(id)
    });
    assert_eq!(constant, Some(&ConstVal::Int(Int::one())));
    Ok(())
}
