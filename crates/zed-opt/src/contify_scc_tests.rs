//! Targeted unit tests sealing `>= 95.0%` R/F/L coverage across `contify_scc*.rs`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType,
};

use super::{ContifySccConfig, contify_scc_module};
use crate::contify_scc_slots::unify_result_facts;

type Res = Result<(), Box<dyn Error>>;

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

#[test]
fn contify_deterministic_chain_3way_and_budget_and_cryptosafe_guards() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let x = it.intern("x");
    let ps = [ParamSpec {
        name: Some(x),
        fact: f_int(),
    }];

    // 3-way deterministic chain: h(x) -> if x <= 0 { 0 } else { m1(x - 1) }, m1(x) -> m2(x + 1), m2(x) -> h(x - 2)
    let (fh, rh, ph) = b.begin_function(it.intern("h"), &ps, true, sp())?;
    let (fm1, rm1, pm1) = b.begin_function(it.intern("m1"), &ps, false, sp())?;
    let (fm2, rm2, pm2) = b.begin_function(it.intern("m2"), &ps, false, sp())?;
    b.set_entry(fh);

    let (_, z) = b.emit_const(rh, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, cond) = b.emit_prim(rh, PrimOp::Le, &[ph[0], z], f_bool(), sp())?;
    let p_anon = [ParamSpec {
        name: None,
        fact: f_int(),
    }];
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let (_, c0) = b.emit_const(br0, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    b.set_region_results(br0, &[c0])?;
    let (br1, br1_ps) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let b1p = br1_ps[0];
    let (_, one) = b.emit_const(br1, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, dec) = b.emit_prim(br1, PrimOp::Sub, &[b1p, one], f_int(), sp())?;
    let (_, call1) = b.emit_apply(br1, ApplyTarget::Direct(fm1), &[dec], &[f_int()], sp())?;
    b.set_region_results(br1, &call1)?;
    let (_, g_out) = b.emit_gamma(rh, cond, &[ph[0]], &[br0, br1], &[f_int()], sp())?;
    b.set_region_results(rh, &g_out)?;

    // m1 uses LoadParam + Add -> calls m2
    let (_, lp1) = b.emit_load_param(rm1, 0, f_int(), sp())?;
    let (_, one1) = b.emit_const(rm1, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, inc1) = b.emit_prim(rm1, PrimOp::Add, &[lp1, one1], f_int(), sp())?;
    let (_, call2) = b.emit_apply(rm1, ApplyTarget::Direct(fm2), &[inc1], &[f_int()], sp())?;
    b.set_region_results(rm1, &call2)?;
    let _ = pm1;

    // m2 calls h
    let (_, two) = b.emit_const(rm2, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, sub2) = b.emit_prim(rm2, PrimOp::Sub, &[pm2[0], two], f_int(), sp())?;
    let (_, callh) = b.emit_apply(rm2, ApplyTarget::Direct(fh), &[sub2], &[f_int()], sp())?;
    b.set_region_results(rm2, &callh)?;

    let m = b.finish();
    let res = contify_scc_module(&m, &it, &ContifySccConfig::default())?;
    assert_eq!(res.stats.sccs_contified, 1);
    assert_eq!(res.stats.chain_cycles_fused, 1);
    assert_eq!(res.stats.funcs_fused, 3);

    // Budget exceeded -> skipped cleanly
    let tiny = ContifySccConfig {
        max_scc_nodes: 2,
        verify_after: true,
    };
    let res_tiny = contify_scc_module(&m, &it, &tiny)?;
    assert_eq!(res_tiny.stats.sccs_contified, 0);

    // Cryptosafe member -> skipped cleanly
    let mut m_ct = m.clone();
    m_ct.cryptosafe_funcs.push(fh);
    let res_ct = contify_scc_module(&m_ct, &it, &ContifySccConfig::default())?;
    assert_eq!(res_ct.stats.sccs_contified, 0);
    Ok(())
}

#[test]
fn contify_state_machine_asymmetric_heap_slot_and_unify_result_facts() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let x = it.intern("x");
    let arr = it.intern("arr");
    // f0(x: int, arr: [int]) -> if x <= 0 { 1 } else { f1(x - 1) }
    // f1(x: int) -> if x <= 0 { 2 } else { f0(x - 1, []) }
    let (f0, r0, p0) = b.begin_function(
        it.intern("f0"),
        &[
            ParamSpec {
                name: Some(x),
                fact: f_int(),
            },
            ParamSpec {
                name: Some(arr),
                fact: f_arr_int(),
            },
        ],
        true,
        sp(),
    )?;
    let (f1, r1, p1) = b.begin_function(
        it.intern("f1"),
        &[ParamSpec {
            name: Some(x),
            fact: f_int(),
        }],
        true,
        sp(),
    )?;
    b.set_entry(f0);

    let p_anon = [ParamSpec {
        name: None,
        fact: f_int(),
    }];
    let (_, z0) = b.emit_const(r0, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, c0) = b.emit_prim(r0, PrimOp::Le, &[p0[0], z0], f_bool(), sp())?;
    let (b0a, _) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let (_, v1) = b.emit_const(b0a, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    b.set_region_results(b0a, &[v1])?;
    let (b0b, b0b_ps) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let p0b = b0b_ps[0];
    let (_, o0) = b.emit_const(b0b, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, d0) = b.emit_prim(b0b, PrimOp::Sub, &[p0b, o0], f_int(), sp())?;
    let (_, k1) = b.emit_apply(b0b, ApplyTarget::Direct(f1), &[d0], &[f_int()], sp())?;
    b.set_region_results(b0b, &k1)?;
    let (_, g0) = b.emit_gamma(r0, c0, &[p0[0]], &[b0a, b0b], &[f_int()], sp())?;
    b.set_region_results(r0, &g0)?;

    let (_, z1) = b.emit_const(r1, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (_, c1) = b.emit_prim(r1, PrimOp::Le, &[p1[0], z1], f_bool(), sp())?;
    let (b1a, _) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let (_, v2) = b.emit_const(b1a, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    b.set_region_results(b1a, &[v2])?;
    let (b1b, b1b_ps) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let p1b = b1b_ps[0];
    let (_, o1) = b.emit_const(b1b, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, d1) = b.emit_prim(b1b, PrimOp::Sub, &[p1b, o1], f_int(), sp())?;
    let (_, empty_arr) = b.emit_prim(b1b, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (_, k0) = b.emit_apply(
        b1b,
        ApplyTarget::Direct(f0),
        &[d1, empty_arr],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(b1b, &k0)?;
    let (_, g1) = b.emit_gamma(r1, c1, &[p1[0]], &[b1a, b1b], &[f_int()], sp())?;
    b.set_region_results(r1, &g1)?;

    let m = b.finish();
    let res = contify_scc_module(&m, &it, &ContifySccConfig::default())?;
    assert_eq!(res.stats.sccs_contified, 1);
    assert_eq!(res.stats.state_machines_fused, 1);

    // unify_result_facts: incompatible HeapRc vs UnboxedScalar returns None; Int vs Bool widens to Unknown
    let mut b2 = ModuleBuilder::new();
    let (fa, ra, _) = b2.begin_function(it.intern("fa"), &[], false, sp())?;
    let (_, ca) = b2.emit_const(ra, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    b2.set_region_results(ra, &[ca])?;
    let (fb, rb, _) = b2.begin_function(it.intern("fb"), &[], false, sp())?;
    let (_, cb) = b2.emit_const(rb, ConstVal::Bool(true), f_bool(), sp())?;
    b2.set_region_results(rb, &[cb])?;
    let (fc, rc, _) = b2.begin_function(it.intern("fc"), &[], false, sp())?;
    let (_, cc) = b2.emit_prim(rc, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    b2.set_region_results(rc, &[cc])?;
    let m2 = b2.finish();
    let uni_ib = unify_result_facts(&m2, &[fa, fb], 1).expect("int+bool widens");
    assert_eq!(uni_ib[0].ty, ZirType::Unknown);
    assert!(unify_result_facts(&m2, &[fb, fc], 1).is_none());
    assert!(unify_result_facts(&m2, &[fc, fb], 1).is_none());
    Ok(())
}
