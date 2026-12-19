//! Regression tests for `leaf_inline` `ValueRepr` boundary preservation (Bug #13).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, NodeId, ParamSpec, PrimOp, ZirType,
    plan_module_rc, validate_module, verify_rc_balance,
};

use super::{breaks_boundary_repr, inline_small_leaf_calls, maybe_inline_leaf_calls};

#[test]
fn leaf_inline_skips_repr_narrowing_sites_and_preserves_valid_zir() -> Result<(), Box<dyn Error>> {
    let mut it = Interner::new();
    let (s_none, s_id, s_ret_none, s_sink, s_ok, s_main) = (
        it.intern("none"),
        it.intern("id_mixed"),
        it.intern("ret_none_as_mixed"),
        it.intern("sink_str"),
        it.intern("add_one"),
        it.intern("main"),
    );
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_str = EdgeFact::typed(ZirType::Str);
    let f_atom = EdgeFact::typed(ZirType::Atom(Some(s_none)));
    let f_mix = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Str,
        ZirType::Atom(Some(s_none)),
    ]));
    let mut b = ModuleBuilder::new();

    // Leaf 1: `id_mixed(x: Mixed) -> Mixed = x` (param repr differs when called with UnboxedScalar).
    let (f_id, r_id, p_id) = b.begin_function(s_id, &[ParamSpec::new(f_mix.clone())], false, sp)?;
    b.set_region_results(r_id, &[p_id[0]])?;

    // Leaf 2: `ret_none_as_mixed(x: Int) -> Mixed = #none` (result repr differs from call output).
    let (f_ret, r_ret, _) =
        b.begin_function(s_ret_none, &[ParamSpec::new(f_int.clone())], false, sp)?;
    let (_, v_none_inner) = b.emit_const(r_ret, ConstVal::Atom(s_none), f_atom.clone(), sp)?;
    b.set_region_results(r_ret, &[v_none_inner])?;

    // Leaf 3: `add_one(x: Int) -> Int = x + 1` (matching UnboxedScalar repr -> MUST inline).
    let (f_ok, r_ok, p_ok) = b.begin_function(s_ok, &[ParamSpec::new(f_int.clone())], false, sp)?;
    let (_, v_one) = b.emit_const(r_ok, ConstVal::Int(1.into()), f_int.clone(), sp)?;
    let (_, v_inc) = b.emit_prim(r_ok, PrimOp::Add, &[p_ok[0], v_one], f_int.clone(), sp)?;
    b.set_region_results(r_ok, &[v_inc])?;

    // Sink expecting `HeapRc` (`Str`) at slot 1 (non-leaf via recursion so it is not inlined).
    let (f_sink, r_sink, p_sink) = b.begin_function(
        s_sink,
        &[ParamSpec::new(f_int.clone()), ParamSpec::new(f_str.clone())],
        false,
        sp,
    )?;
    let (_, sink_rec) = b.emit_apply(
        r_sink,
        ApplyTarget::Direct(f_sink),
        &[p_sink[0], p_sink[1]],
        std::slice::from_ref(&f_int),
        sp,
    )?;
    b.set_region_results(r_sink, &[sink_rec[0]])?;

    // Entry calling all three leaves and passing both Mixed outputs into `sink_str` slot 1.
    let (f_main, r_main, _) = b.begin_function(s_main, &[], true, sp)?;
    let (_, v_zero) = b.emit_const(r_main, ConstVal::Int(0.into()), f_int.clone(), sp)?;
    let (_, v_none) = b.emit_const(r_main, ConstVal::Atom(s_none), f_atom, sp)?;
    let (_, o_id) = b.emit_apply(
        r_main,
        ApplyTarget::Direct(f_id),
        &[v_none],
        std::slice::from_ref(&f_mix),
        sp,
    )?;
    let (_, o_ret) = b.emit_apply(
        r_main,
        ApplyTarget::Direct(f_ret),
        &[v_zero],
        std::slice::from_ref(&f_mix),
        sp,
    )?;
    let (_, o_inc) = b.emit_apply(
        r_main,
        ApplyTarget::Direct(f_ok),
        &[v_zero],
        std::slice::from_ref(&f_int),
        sp,
    )?;
    let (_, o_s1) = b.emit_apply(
        r_main,
        ApplyTarget::Direct(f_sink),
        &[o_inc[0], o_id[0]],
        std::slice::from_ref(&f_int),
        sp,
    )?;
    let (_, o_s2) = b.emit_apply(
        r_main,
        ApplyTarget::Direct(f_sink),
        &[o_s1[0], o_ret[0]],
        std::slice::from_ref(&f_int),
        sp,
    )?;
    b.set_region_results(r_main, &[o_s2[0]])?;
    b.set_entry(f_main);
    let m = b.finish();
    validate_module(&m)?;

    // Fail-closed guard on invalid NodeId.
    let r_id_ref = m.regions.get(r_id).ok_or("missing r_id")?;
    assert!(breaks_boundary_repr(
        &m,
        NodeId(999_999),
        r_id_ref,
        &FastHashMap::default()
    ));

    // Only `add_one` (matching UnboxedScalar repr) may inline; `id_mixed` and `ret_none_as_mixed`
    // must be skipped so downstream `sink_str` never sees `UnboxedScalar -> HeapRc`.
    let mut inlined = m.clone();
    assert_eq!(inline_small_leaf_calls(&mut inlined), 1);
    validate_module(&inlined)?;
    let rc = plan_module_rc(&inlined)?;
    verify_rc_balance(&inlined, &rc)?;

    let (mut az, mut arc) = (None, None);
    maybe_inline_leaf_calls(true, &m, &mut az, &mut arc)?;
    let final_m = az.ok_or("expected inlined module")?;
    let final_rc = arc.ok_or("expected inlined rc")?;
    validate_module(&final_m)?;
    verify_rc_balance(&final_m, &final_rc)?;
    Ok(())
}
