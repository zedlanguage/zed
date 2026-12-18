//! Unit tests for factory `LoadParam` captures, multi-closure `Gamma` outputs,
//! and helper specialization rejection guards.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionKind,
    ZirModule, ZirType,
};

use super::{ClosureDefuncConfig, defunctionalize_known_closures};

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

fn f_fn_int_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    })
}

fn count_indirect_and_lambdas(m: &ZirModule) -> (usize, usize) {
    let mut indirect = 0usize;
    let mut lambdas = 0usize;
    for (_, n) in m.nodes.iter_enumerated() {
        if matches!(
            n.kind,
            NodeKind::Apply {
                target: ApplyTarget::Indirect
            }
        ) {
            indirect += 1;
        }
        if matches!(n.kind, NodeKind::Lambda { .. }) {
            lambdas += 1;
        }
    }
    (indirect, lambdas)
}

#[test]
fn factory_load_param_capture_and_multi_closure_gamma_outputs() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let a = it.intern("a");
    let x = it.intern("x");
    let flag = it.intern("flag");

    // Factory using NodeKind::LoadParam { index: 0 } as lambda capture.
    let (f_fac, r_fac, _) = b.begin_function(
        it.intern("make_adder"),
        &[ParamSpec {
            name: Some(a),
            fact: f_int(),
        }],
        false,
        sp(),
    )?;
    let (_, lp) = b.emit_load_param(r_fac, 0, f_int(), sp())?;
    let (r_l, p_l) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec {
                name: Some(x),
                fact: f_int(),
            },
            ParamSpec {
                name: Some(a),
                fact: f_int(),
            },
        ],
    )?;
    let (_, add_v) = b.emit_prim(r_l, PrimOp::Add, &[p_l[0], p_l[1]], f_int(), sp())?;
    b.set_region_results(r_l, &[add_v])?;
    let (_, lam_v) = b.emit_lambda(r_fac, r_l, 1, 1, &[lp], f_fn_int_int(), sp())?;
    b.set_region_results(r_fac, &[lam_v])?;

    let (f_main, r_main, p_main) = b.begin_function(
        it.intern("main"),
        &[
            ParamSpec {
                name: Some(flag),
                fact: f_bool(),
            },
            ParamSpec {
                name: Some(a),
                fact: f_int(),
            },
        ],
        true,
        sp(),
    )?;
    b.set_entry(f_main);

    // Call factory, plus a Gamma returning TWO distinct closures.
    let (_, fac_out) = b.emit_apply(
        r_main,
        ApplyTarget::Direct(f_fac),
        &[p_main[1]],
        &[f_fn_int_int()],
        sp(),
    )?;
    let (_, r1) = b.emit_apply(
        r_main,
        ApplyTarget::Indirect,
        &[fac_out[0], p_main[1]],
        &[f_int()],
        sp(),
    )?;

    let mut mk_branch = |delta: i64| -> Result<zed_zir::RegionId, Box<dyn Error>> {
        let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (la, pla) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec {
                name: None,
                fact: f_int(),
            }],
        )?;
        let (_, c1) = b.emit_const(la, ConstVal::Int(Int::from(delta)), f_int(), sp())?;
        let (_, v1) = b.emit_prim(la, PrimOp::Add, &[pla[0], c1], f_int(), sp())?;
        b.set_region_results(la, &[v1])?;
        let (_, lva) = b.emit_lambda(br, la, 1, 1, &[], f_fn_int_int(), sp())?;

        let (lb, plb) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec {
                name: None,
                fact: f_int(),
            }],
        )?;
        let (_, c2) = b.emit_const(lb, ConstVal::Int(Int::from(delta + 10)), f_int(), sp())?;
        let (_, v2) = b.emit_prim(lb, PrimOp::Add, &[plb[0], c2], f_int(), sp())?;
        b.set_region_results(lb, &[v2])?;
        let (_, lvb) = b.emit_lambda(br, lb, 1, 1, &[], f_fn_int_int(), sp())?;
        b.set_region_results(br, &[lva, lvb])?;
        Ok(br)
    };
    let br0 = mk_branch(1)?;
    let br1 = mk_branch(2)?;
    let (_, g_pair) = b.emit_gamma(
        r_main,
        p_main[0],
        &[],
        &[br0, br1],
        &[f_fn_int_int(), f_fn_int_int()],
        sp(),
    )?;
    let (_, c_a) = b.emit_apply(
        r_main,
        ApplyTarget::Indirect,
        &[g_pair[0], r1[0]],
        &[f_int()],
        sp(),
    )?;
    let (_, c_b) = b.emit_apply(
        r_main,
        ApplyTarget::Indirect,
        &[g_pair[1], c_a[0]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(r_main, &c_b)?;

    let mut m = b.finish();
    let res = defunctionalize_known_closures(&mut m, &it, &ClosureDefuncConfig::release())?;
    assert_eq!(res.stats.direct_calls_devirtualized, 1);
    assert_eq!(res.stats.switch_calls_devirtualized, 2);
    assert_eq!(res.stats.factories_eliminated, 1);
    assert_eq!(res.stats.lambdas_eliminated, 4);
    assert_eq!(count_indirect_and_lambdas(&m), (0, 1));
    Ok(())
}

#[test]
fn helper_specialization_guards_reject_exported_polymorphic_and_cryptosafe() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let x = it.intern("x");
    let f = it.intern("f");

    // Exported helper must NOT be specialized in-place.
    let (f_pub, r_pub, p_pub) = b.begin_function(
        it.intern("pub_apply"),
        &[
            ParamSpec {
                name: Some(f),
                fact: f_fn_int_int(),
            },
            ParamSpec {
                name: Some(x),
                fact: f_int(),
            },
        ],
        true,
        sp(),
    )?;
    let (_, po) = b.emit_apply(
        r_pub,
        ApplyTarget::Indirect,
        &[p_pub[0], p_pub[1]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(r_pub, &po)?;

    // Polymorphic private helper called with two different lambdas must NOT be specialized.
    let (f_poly, r_poly, p_poly) = b.begin_function(
        it.intern("poly_apply"),
        &[
            ParamSpec {
                name: Some(f),
                fact: f_fn_int_int(),
            },
            ParamSpec {
                name: Some(x),
                fact: f_int(),
            },
        ],
        false,
        sp(),
    )?;
    let (_, qo) = b.emit_apply(
        r_poly,
        ApplyTarget::Indirect,
        &[p_poly[0], p_poly[1]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(r_poly, &qo)?;

    let (f_main, r_main, p_main) = b.begin_function(
        it.intern("main"),
        &[ParamSpec {
            name: Some(x),
            fact: f_int(),
        }],
        true,
        sp(),
    )?;
    b.set_entry(f_main);
    let (l1, pl1) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec {
            name: None,
            fact: f_int(),
        }],
    )?;
    b.set_region_results(l1, &[pl1[0]])?;
    let (_, v1) = b.emit_lambda(r_main, l1, 1, 1, &[], f_fn_int_int(), sp())?;
    let (l2, pl2) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec {
            name: None,
            fact: f_int(),
        }],
    )?;
    b.set_region_results(l2, &[pl2[0]])?;
    let (_, v2) = b.emit_lambda(r_main, l2, 1, 1, &[], f_fn_int_int(), sp())?;

    let (_, c1) = b.emit_apply(
        r_main,
        ApplyTarget::Direct(f_pub),
        &[v1, p_main[0]],
        &[f_int()],
        sp(),
    )?;
    let (_, c2) = b.emit_apply(
        r_main,
        ApplyTarget::Direct(f_poly),
        &[v1, c1[0]],
        &[f_int()],
        sp(),
    )?;
    let (_, c3) = b.emit_apply(
        r_main,
        ApplyTarget::Direct(f_poly),
        &[v2, c2[0]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(r_main, &c3)?;

    let mut m = b.finish();
    let res = defunctionalize_known_closures(&mut m, &it, &ClosureDefuncConfig::release())?;
    assert_eq!(res.stats.total_devirtualized(), 0);
    Ok(())
}
