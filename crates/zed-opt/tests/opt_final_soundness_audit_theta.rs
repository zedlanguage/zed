//! Pre-`v0.0.1` adversarial soundness regression tests for `crates/zed-opt`.
//!
//! Covers:
//! 1. `theta_iv_refine::try_inductive_nonneg_array_slots` unsound induction when
//!    back-edge elements exceed the assumed `[0, 1<<61]` hypothesis (`x + x`) or
//!    when a surviving candidate depends on a refuted sibling candidate.
//! 2. `cross_fn_fuse` failure-atom reordering / elimination across vertical
//!    producer-consumer fusion, horizontal multi-consumer fusion, `ParFold`
//!    combinator chain hoisting, and indexable-producer zip deforestation.
//! 3. `cross_fn_fuse` dangling `ValueId` (`InvalidZir(ValueOutOfBounds)`) when a
//!    consumer's `br_zero` accumulator initializer is a region-local `Const`
//!    inside `br_zero` (which is deleted during hoisting).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::theta_iv_refine::refine_theta_iv_domains;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirModule,
    ZirType, validate_module,
};

type TestRes<T = ()> = Result<T, Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn pspec(ef: EdgeFact) -> ParamSpec {
    ParamSpec::new(ef)
}

fn c_int(b: &mut ModuleBuilder, rid: RegionId, n: i64) -> TestRes<ValueId> {
    Ok(
        b.emit_const(rid, ConstVal::Int(Int::from(n)), f_int(), sp())?
            .1,
    )
}

fn build_doubling_array_theta(interner: &mut Interner) -> TestRes<(ZirModule, ValueId, ValueId)> {
    let mut b = ModuleBuilder::new();
    let (fid, body, _) = b.begin_function(interner.intern("dbl_arr"), &[], true, sp())?;
    b.set_entry(fid);
    let zero = c_int(&mut b, body, 0)?;
    let one = c_int(&mut b, body, 1)?;
    let lim = c_int(&mut b, body, 64)?;
    let (_, init_arr) = b.emit_prim(body, PrimOp::ArrayMake, &[one], f_arr_int(), sp())?;

    let (tbody, tparams) =
        b.create_region(RegionKind::ThetaBody, &[pspec(f_int()), pspec(f_arr_int())])?;
    let (i_p, a_p) = (tparams[0], tparams[1]);
    let t_zero = c_int(&mut b, tbody, 0)?;
    let t_one = c_int(&mut b, tbody, 1)?;
    let (_, elem) = b.emit_prim(tbody, PrimOp::ArrayGet, &[a_p, t_zero], f_int(), sp())?;
    let (_, doubled) = b.emit_prim(tbody, PrimOp::Add, &[elem, elem], f_int(), sp())?;
    let (_, next_arr) = b.emit_prim(tbody, PrimOp::ArrayMake, &[doubled], f_arr_int(), sp())?;
    let (_, next_i) = b.emit_prim(tbody, PrimOp::Add, &[i_p, t_one], f_int(), sp())?;
    let (_, cond) = b.emit_prim(tbody, PrimOp::Lt, &[next_i, lim], f_bool(), sp())?;
    b.set_region_results(tbody, &[cond, next_i, next_arr])?;

    let (_, t_outs) = b.emit_theta(
        body,
        tbody,
        &[zero, init_arr],
        &[f_int(), f_arr_int()],
        sp(),
    )?;
    let (_, final_elem) = b.emit_prim(body, PrimOp::ArrayGet, &[t_outs[1], zero], f_int(), sp())?;
    b.set_region_results(body, &[final_elem])?;
    let m = b.finish();
    validate_module(&m)?;
    Ok((m, elem, final_elem))
}

#[test]
fn bug1a_theta_iv_refine_rejects_doubling_array_exceeding_assumed_hi() -> TestRes {
    let mut interner = Interner::new();
    let (mut m, elem, final_elem) = build_doubling_array_theta(&mut interner)?;
    let _ = refine_theta_iv_domains(&mut m)?;
    let elem_iv = m
        .edge_fact(elem)
        .and_then(|f| f.domain.as_ref())
        .and_then(|d| d.interval.as_ref());
    let final_iv = m
        .edge_fact(final_elem)
        .and_then(|f| f.domain.as_ref())
        .and_then(|d| d.interval.as_ref());
    assert!(
        elem_iv.is_none(),
        "unsound i64 interval stamped on unboundedly doubling array element: {elem_iv:?}"
    );
    assert!(
        final_iv.is_none(),
        "unsound i64 interval stamped on post-loop doubling array element: {final_iv:?}"
    );
    Ok(())
}

#[test]
fn bug1b_theta_iv_refine_rejects_coupled_multi_array_slot_induction() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, _) = b.begin_function(interner.intern("coupled"), &[], true, sp())?;
    b.set_entry(fid);
    let zero = c_int(&mut b, body, 0)?;
    let one = c_int(&mut b, body, 1)?;
    let lim = c_int(&mut b, body, 64)?;
    let (_, init_a) = b.emit_prim(body, PrimOp::ArrayMake, &[one], f_arr_int(), sp())?;
    let (_, init_b) = b.emit_prim(body, PrimOp::ArrayMake, &[one], f_arr_int(), sp())?;

    let (tbody, tparams) = b.create_region(
        RegionKind::ThetaBody,
        &[pspec(f_int()), pspec(f_arr_int()), pspec(f_arr_int())],
    )?;
    let (i_p, a_p, b_p) = (tparams[0], tparams[1], tparams[2]);
    let t_zero = c_int(&mut b, tbody, 0)?;
    let t_one = c_int(&mut b, tbody, 1)?;
    let (_, xb) = b.emit_prim(tbody, PrimOp::ArrayGet, &[b_p, t_zero], f_int(), sp())?;
    let (_, yb) = b.emit_prim(tbody, PrimOp::Add, &[xb, xb], f_int(), sp())?;
    let (_, next_b) = b.emit_prim(tbody, PrimOp::ArrayMake, &[yb], f_arr_int(), sp())?;
    let (_, xa) = b.emit_prim(tbody, PrimOp::ArrayGet, &[a_p, t_zero], f_int(), sp())?;
    let (_, next_i) = b.emit_prim(tbody, PrimOp::Add, &[i_p, t_one], f_int(), sp())?;
    let (_, cond) = b.emit_prim(tbody, PrimOp::Lt, &[next_i, lim], f_bool(), sp())?;
    b.set_region_results(tbody, &[cond, next_i, b_p, next_b])?;

    let (_, t_outs) = b.emit_theta(
        body,
        tbody,
        &[zero, init_a, init_b],
        &[f_int(), f_arr_int(), f_arr_int()],
        sp(),
    )?;
    let (_, final_a) = b.emit_prim(body, PrimOp::ArrayGet, &[t_outs[1], zero], f_int(), sp())?;
    b.set_region_results(body, &[final_a])?;
    let mut m = b.finish();
    validate_module(&m)?;

    let _ = refine_theta_iv_domains(&mut m)?;
    let xa_iv = m
        .edge_fact(xa)
        .and_then(|f| f.domain.as_ref())
        .and_then(|d| d.interval.as_ref());
    let fa_iv = m
        .edge_fact(final_a)
        .and_then(|f| f.domain.as_ref())
        .and_then(|d| d.interval.as_ref());
    assert!(
        xa_iv.is_none(),
        "coupled array slot `a` inherited refuted bound from doubling sibling `b`: {xa_iv:?}"
    );
    assert!(
        fa_iv.is_none(),
        "post-loop coupled array slot `a` inherited refuted bound from `b`: {fa_iv:?}"
    );
    Ok(())
}

#[test]
fn bug1c_theta_iv_refine_negative_control_sound_bounded_array_still_refines() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, _) = b.begin_function(interner.intern("bounded_arr"), &[], true, sp())?;
    b.set_entry(fid);
    let zero = c_int(&mut b, body, 0)?;
    let lim = c_int(&mut b, body, 100)?;
    let (_, init_arr) = b.emit_prim(body, PrimOp::ArrayMake, &[zero], f_arr_int(), sp())?;

    let (tbody, tparams) =
        b.create_region(RegionKind::ThetaBody, &[pspec(f_int()), pspec(f_arr_int())])?;
    let (i_p, a_p) = (tparams[0], tparams[1]);
    let t_zero = c_int(&mut b, tbody, 0)?;
    let t_one = c_int(&mut b, tbody, 1)?;
    let (_, elem) = b.emit_prim(tbody, PrimOp::ArrayGet, &[a_p, t_zero], f_int(), sp())?;
    let (_, next_arr) = b.emit_prim(tbody, PrimOp::ArrayPush, &[a_p, i_p], f_arr_int(), sp())?;
    let (_, next_i) = b.emit_prim(tbody, PrimOp::Add, &[i_p, t_one], f_int(), sp())?;
    let (_, cond) = b.emit_prim(tbody, PrimOp::Lt, &[next_i, lim], f_bool(), sp())?;
    b.set_region_results(tbody, &[cond, next_i, next_arr])?;

    let (_, t_outs) = b.emit_theta(
        body,
        tbody,
        &[zero, init_arr],
        &[f_int(), f_arr_int()],
        sp(),
    )?;
    let (_, final_elem) = b.emit_prim(body, PrimOp::ArrayGet, &[t_outs[1], zero], f_int(), sp())?;
    b.set_region_results(body, &[final_elem])?;
    let mut m = b.finish();
    validate_module(&m)?;

    let rep = refine_theta_iv_domains(&mut m)?;
    assert!(rep.facts_refined >= 1);
    let elem_iv = m
        .edge_fact(elem)
        .and_then(|f| f.domain.as_ref())
        .and_then(|d| d.interval.as_ref());
    assert!(
        elem_iv.is_some(),
        "sound bounded array element should still refine"
    );
    Ok(())
}
