//! Regressions for nested `Gamma` consume trees and arbitrary-depth borrowed-read
//! ordering in `zed_verify::find_multi_use_unique_values_with_rc` and
//! `verify_memory_plan_cert`, including fail-closed negative tamper controls.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    Grade, MemoryPlanCertError, build_memory_plan_cert, find_multi_use_unique_values,
    verify_memory_plan_cert,
};
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind,
    ZirModule, ZirType, plan_module_rc, plan_static_memory,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn f_arr_unique() -> EdgeFact {
    EdgeFact {
        alias: AliasClass::Unique,
        ..EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
    }
}

fn f_arr() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

/// Builds a 3-level nested `if / else if / else` chain where each mutually exclusive
/// leaf branch consumes `v` once via `ArrayPush`, preceded by `ArrayLen` borrowed reads
/// at outer depths 0 and 1.
fn build_nested_gamma_module(
    inject_conflict: bool,
) -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut it = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (fid, r0, ps) = mb.begin_function(
        it.intern("nested_gamma_unique"),
        &[
            ParamSpec::new(f_bool()),
            ParamSpec::new(f_bool()),
            ParamSpec::new(f_int()),
        ],
        true,
        sp(),
    )?;
    mb.set_entry(fid);

    let (_, v) = mb.emit_prim(r0, PrimOp::ArrayMake, &[ps[2]], f_arr_unique(), sp())?;
    let (_, _rd0) = mb.emit_prim(r0, PrimOp::ArrayLen, &[v], f_int(), sp())?;

    // Outer gamma: branch 0 consumes v directly; branch 1 nests an inner gamma.
    let b0 = mb.create_region(RegionKind::GammaBranch, &[])?.0;
    let (_, c1) = mb.emit_const(b0, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, o0) = mb.emit_prim(b0, PrimOp::ArrayPush, &[v, c1], f_arr(), sp())?;
    mb.set_region_results(b0, &[o0])?;

    let b1 = mb.create_region(RegionKind::GammaBranch, &[])?.0;
    let (_, _rd1) = mb.emit_prim(b1, PrimOp::ArrayLen, &[v], f_int(), sp())?;

    let b1_0 = mb.create_region(RegionKind::GammaBranch, &[])?.0;
    let (_, c2) = mb.emit_const(b1_0, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, o10) = mb.emit_prim(b1_0, PrimOp::ArrayPush, &[v, c2], f_arr(), sp())?;
    if inject_conflict {
        let (_, o10_dup) = mb.emit_prim(b1_0, PrimOp::ArrayPush, &[v, c2], f_arr(), sp())?;
        mb.set_region_results(b1_0, &[o10_dup])?;
    } else {
        mb.set_region_results(b1_0, &[o10])?;
    }

    let b1_1 = mb.create_region(RegionKind::GammaBranch, &[])?.0;
    let (_, c3) = mb.emit_const(b1_1, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, o11) = mb.emit_prim(b1_1, PrimOp::ArrayPush, &[v, c3], f_arr(), sp())?;
    mb.set_region_results(b1_1, &[o11])?;

    let (_, g_inner) = mb.emit_gamma(b1, ps[1], &[], &[b1_0, b1_1], &[f_arr()], sp())?;
    mb.set_region_results(b1, &[g_inner[0]])?;

    let (_, g_outer) = mb.emit_gamma(r0, ps[0], &[], &[b0, b1], &[f_arr()], sp())?;
    mb.set_region_results(r0, &[g_outer[0]])?;
    Ok((mb.finish(), it))
}

#[test]
fn nested_gamma_mutually_exclusive_consumes_certify_and_same_branch_conflict_rejects() -> TestRes {
    let (m_ok, it_ok) = build_nested_gamma_module(false)?;
    assert!(find_multi_use_unique_values(&m_ok).is_empty());
    let rc_ok = plan_module_rc(&m_ok)?;
    let plan_ok = plan_static_memory(&m_ok, &rc_ok)?;
    let cert_ok = build_memory_plan_cert(&m_ok, &it_ok, &plan_ok)?;
    let rep = verify_memory_plan_cert(&m_ok, &it_ok, &rc_ok, &plan_ok, &cert_ok)?;
    assert_eq!(rep.grade, Grade::Proved);

    // Negative control: two consumes in the same nested branch MUST fail closed!
    let (m_bad, it_bad) = build_nested_gamma_module(true)?;
    assert!(!find_multi_use_unique_values(&m_bad).is_empty());
    let rc_bad = plan_module_rc(&m_bad)?;
    let plan_bad = plan_static_memory(&m_bad, &rc_bad)?;
    let cert_bad = build_memory_plan_cert(&m_bad, &it_bad, &plan_bad)?;
    let err = verify_memory_plan_cert(&m_bad, &it_bad, &rc_bad, &plan_bad, &cert_bad)
        .expect_err("multi-use Unique conflict inside nested branch must fail closed");
    assert!(matches!(
        err,
        MemoryPlanCertError::MultiUseUniqueConflict { .. }
    ));
    Ok(())
}

#[test]
fn single_consume_in_deep_nested_gamma_with_preceding_and_trailing_reads() -> TestRes {
    let build = |trailing_read: bool| -> Result<ZirModule, Box<dyn Error>> {
        let mut it = Interner::new();
        let mut mb = ModuleBuilder::new();
        let (fid, r0, ps) = mb.begin_function(
            it.intern("deep_single_consume"),
            &[
                ParamSpec::new(f_bool()),
                ParamSpec::new(f_bool()),
                ParamSpec::new(f_int()),
            ],
            true,
            sp(),
        )?;
        mb.set_entry(fid);
        let (_, v) = mb.emit_prim(r0, PrimOp::ArrayMake, &[ps[2]], f_arr_unique(), sp())?;
        let (_, _rd0) = mb.emit_prim(r0, PrimOp::ArrayLen, &[v], f_int(), sp())?;

        let b0 = mb.create_region(RegionKind::GammaBranch, &[])?.0;
        let (_, empty0) = mb.emit_prim(b0, PrimOp::ArrayMake, &[ps[2]], f_arr(), sp())?;
        mb.set_region_results(b0, &[empty0])?;

        let b1 = mb.create_region(RegionKind::GammaBranch, &[])?.0;
        let (_, _rd1) = mb.emit_prim(b1, PrimOp::ArrayLen, &[v], f_int(), sp())?;
        let b1_0 = mb.create_region(RegionKind::GammaBranch, &[])?.0;
        let (_, _rd10) = mb.emit_prim(b1_0, PrimOp::ArrayLen, &[v], f_int(), sp())?;
        let (_, empty10) = mb.emit_prim(b1_0, PrimOp::ArrayMake, &[ps[2]], f_arr(), sp())?;
        mb.set_region_results(b1_0, &[empty10])?;

        let b1_1 = mb.create_region(RegionKind::GammaBranch, &[])?.0;
        let (_, out) = mb.emit_prim(b1_1, PrimOp::ArrayPush, &[v, ps[2]], f_arr(), sp())?;
        mb.set_region_results(b1_1, &[out])?;

        let (_, g_in) = mb.emit_gamma(b1, ps[1], &[], &[b1_0, b1_1], &[f_arr()], sp())?;
        mb.set_region_results(b1, &[g_in[0]])?;

        let (_, g_out) = mb.emit_gamma(r0, ps[0], &[], &[b0, b1], &[f_arr()], sp())?;
        if trailing_read {
            let (_, _bad_rd) = mb.emit_prim(r0, PrimOp::ArrayLen, &[v], f_int(), sp())?;
        }
        mb.set_region_results(r0, &[g_out[0]])?;
        Ok(mb.finish())
    };

    assert!(find_multi_use_unique_values(&build(false)?).is_empty());
    assert!(!find_multi_use_unique_values(&build(true)?).is_empty());
    Ok(())
}

#[test]
fn single_consume_in_else_handle_with_outer_read_and_sequential_gamma_conflict() -> TestRes {
    // 1. Single consume inside ElseHandle body preceded by outer borrowed read -> OK.
    let mut it = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (fid, r0, ps) = mb.begin_function(
        it.intern("else_single_consume"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    mb.set_entry(fid);
    let (_, v) = mb.emit_prim(r0, PrimOp::ArrayMake, &[ps[0]], f_arr_unique(), sp())?;
    let (_, _rd0) = mb.emit_prim(r0, PrimOp::ArrayLen, &[v], f_int(), sp())?;
    let eb = mb.create_region(RegionKind::ElseBody, &[])?.0;
    let (_, pushed) = mb.emit_prim(eb, PrimOp::ArrayPush, &[v, ps[0]], f_arr(), sp())?;
    mb.set_region_results(eb, &[pushed])?;
    let def_arm: RegionId = mb.create_region(RegionKind::ElseHandler, &[])?.0;
    let (_, fb) = mb.emit_prim(def_arm, PrimOp::ArrayMake, &[ps[0]], f_arr(), sp())?;
    mb.set_region_results(def_arm, &[fb])?;
    let (_, eh) = mb.emit_else_handle(r0, eb, &[], Some(def_arm), &[], &[f_arr()], sp())?;
    mb.set_region_results(r0, &[eh[0]])?;
    let m_eh = mb.finish();
    assert!(find_multi_use_unique_values(&m_eh).is_empty());

    // 2. Two consumes in DIFFERENT sequential Gammas in the same region -> CONFLICT!
    let mut mb2 = ModuleBuilder::new();
    let (fid2, r2, ps2) = mb2.begin_function(
        it.intern("seq_gamma_conflict"),
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    mb2.set_entry(fid2);
    let (_, v2) = mb2.emit_prim(r2, PrimOp::ArrayMake, &[ps2[1]], f_arr_unique(), sp())?;
    let ga0 = mb2.create_region(RegionKind::GammaBranch, &[])?.0;
    let (_, ga0_o) = mb2.emit_prim(ga0, PrimOp::ArrayPush, &[v2, ps2[1]], f_arr(), sp())?;
    mb2.set_region_results(ga0, &[ga0_o])?;
    let ga1 = mb2.create_region(RegionKind::GammaBranch, &[])?.0;
    let (_, ga1_o) = mb2.emit_prim(ga1, PrimOp::ArrayMake, &[ps2[1]], f_arr(), sp())?;
    mb2.set_region_results(ga1, &[ga1_o])?;
    let (_, _) = mb2.emit_gamma(r2, ps2[0], &[], &[ga0, ga1], &[f_arr()], sp())?;
    let gb0 = mb2.create_region(RegionKind::GammaBranch, &[])?.0;
    let (_, gb0_o) = mb2.emit_prim(gb0, PrimOp::ArrayPush, &[v2, ps2[1]], f_arr(), sp())?;
    mb2.set_region_results(gb0, &[gb0_o])?;
    let gb1 = mb2.create_region(RegionKind::GammaBranch, &[])?.0;
    let (_, gb1_o) = mb2.emit_prim(gb1, PrimOp::ArrayMake, &[ps2[1]], f_arr(), sp())?;
    mb2.set_region_results(gb1, &[gb1_o])?;
    let (_, gb) = mb2.emit_gamma(r2, ps2[0], &[], &[gb0, gb1], &[f_arr()], sp())?;
    mb2.set_region_results(r2, &[gb[0]])?;
    let m_seq = mb2.finish();
    assert!(!find_multi_use_unique_values(&m_seq).is_empty());
    Ok(())
}

#[test]
fn else_handle_single_consume_ordering_matrix_across_nested_depths() -> TestRes {
    let mut it = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (fid, r0, ps) = mb.begin_function(
        it.intern("else_ordering_matrix"),
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    mb.set_entry(fid);
    let (_, v) = mb.emit_prim(r0, PrimOp::ArrayMake, &[ps[1]], f_arr_unique(), sp())?;

    // Earlier Gamma in r0 reading `v` before the outer Gamma containing ElseBody -> OK.
    let pre0 = mb.create_region(RegionKind::GammaBranch, &[])?.0;
    let (_, pre_l0) = mb.emit_prim(pre0, PrimOp::ArrayLen, &[v], f_int(), sp())?;
    mb.set_region_results(pre0, &[pre_l0])?;
    let pre1 = mb.create_region(RegionKind::GammaBranch, &[])?.0;
    let (_, pre_l1) = mb.emit_prim(pre1, PrimOp::ArrayLen, &[v], f_int(), sp())?;
    mb.set_region_results(pre1, &[pre_l1])?;
    let (_, _) = mb.emit_gamma(r0, ps[0], &[], &[pre0, pre1], &[f_int()], sp())?;

    // Outer Gamma: branch 0 reads `v` (sibling branch); branch 1 nests ElseBody consuming `v`.
    let b0 = mb.create_region(RegionKind::GammaBranch, &[])?.0;
    let (_, _sib_rd) = mb.emit_prim(b0, PrimOp::ArrayLen, &[v], f_int(), sp())?;
    let (_, b0_out) = mb.emit_prim(b0, PrimOp::ArrayMake, &[ps[1]], f_arr(), sp())?;
    mb.set_region_results(b0, &[b0_out])?;

    let b1 = mb.create_region(RegionKind::GammaBranch, &[])?.0;
    let eb = mb.create_region(RegionKind::ElseBody, &[])?.0;
    let (_, _same_reg_rd) = mb.emit_prim(eb, PrimOp::ArrayLen, &[v], f_int(), sp())?;
    // Nested child Gamma inside ElseBody reading `v` strictly before the consume -> OK.
    let cg0 = mb.create_region(RegionKind::GammaBranch, &[])?.0;
    let (_, cgl0) = mb.emit_prim(cg0, PrimOp::ArrayLen, &[v], f_int(), sp())?;
    mb.set_region_results(cg0, &[cgl0])?;
    let cg1 = mb.create_region(RegionKind::GammaBranch, &[])?.0;
    let (_, cgl1) = mb.emit_prim(cg1, PrimOp::ArrayLen, &[v], f_int(), sp())?;
    mb.set_region_results(cg1, &[cgl1])?;
    let (_, _) = mb.emit_gamma(eb, ps[0], &[], &[cg0, cg1], &[f_int()], sp())?;
    let (_, pushed) = mb.emit_prim(eb, PrimOp::ArrayPush, &[v, ps[1]], f_arr(), sp())?;
    mb.set_region_results(eb, &[pushed])?;

    let def_arm = mb.create_region(RegionKind::ElseHandler, &[])?.0;
    let (_, fb) = mb.emit_prim(def_arm, PrimOp::ArrayMake, &[ps[1]], f_arr(), sp())?;
    mb.set_region_results(def_arm, &[fb])?;
    let (_, eh) = mb.emit_else_handle(b1, eb, &[], Some(def_arm), &[], &[f_arr()], sp())?;
    mb.set_region_results(b1, &[eh[0]])?;

    let (_, g_out) = mb.emit_gamma(r0, ps[0], &[], &[b0, b1], &[f_arr()], sp())?;
    mb.set_region_results(r0, &[g_out[0]])?;
    let m = mb.finish();
    assert!(find_multi_use_unique_values(&m).is_empty());
    Ok(())
}

#[test]
fn consume_in_outer_region_plus_child_gamma_rejected() -> TestRes {
    let mut it = Interner::new();
    let mut mb = ModuleBuilder::new();
    let (fid, r0, ps) = mb.begin_function(
        it.intern("outer_plus_gamma"),
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    mb.set_entry(fid);
    let (_, v) = mb.emit_prim(r0, PrimOp::ArrayMake, &[ps[1]], f_arr_unique(), sp())?;
    let (_, _outer_c) = mb.emit_prim(r0, PrimOp::ArrayPush, &[v, ps[1]], f_arr(), sp())?;
    let b0 = mb.create_region(RegionKind::GammaBranch, &[])?.0;
    let (_, o0) = mb.emit_prim(b0, PrimOp::ArrayPush, &[v, ps[1]], f_arr(), sp())?;
    mb.set_region_results(b0, &[o0])?;
    let b1 = mb.create_region(RegionKind::GammaBranch, &[])?.0;
    let (_, o1) = mb.emit_prim(b1, PrimOp::ArrayMake, &[ps[1]], f_arr(), sp())?;
    mb.set_region_results(b1, &[o1])?;
    let (_, g) = mb.emit_gamma(r0, ps[0], &[], &[b0, b1], &[f_arr()], sp())?;
    mb.set_region_results(r0, &[g[0]])?;
    assert!(!find_multi_use_unique_values(&mb.finish()).is_empty());
    Ok(())
}
