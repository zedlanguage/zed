//! Self-recursive, mutually-tail-recursive SCC (`even`/`odd`, guarded multi-entry),
//! and adversarial negative/kept-closure tests for `contify-zir`.

mod common;

use std::error::Error;

use common::{EvalVal, assert_contify_contract, count_kind};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionKind,
    ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn self_tail_recursive_lambda_lowers_to_single_theta_loop() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let self_f = EdgeFact::typed(ZirType::Unknown);

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("sum"),
        &[ParamSpec::new(int_f.clone())],
        true,
        syn,
    )?;
    b.set_entry(fid);

    let (lr, lp) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(self_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
    )?;
    let (_, z0) = b.emit_const(lr, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, is_z) = b.emit_prim(lr, PrimOp::Eq, &[lp[1], z0], bool_f, syn)?;

    let (br_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, one) = b.emit_const(br_rec, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, n1) = b.emit_prim(br_rec, PrimOp::Sub, &[lp[1], one], int_f.clone(), syn)?;
    let (_, acc1) = b.emit_prim(br_rec, PrimOp::Add, &[lp[2], lp[1]], int_f.clone(), syn)?;
    let (_, rec_call) = b.emit_apply(
        br_rec,
        ApplyTarget::Indirect,
        &[lp[0], lp[0], n1, acc1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(br_rec, &rec_call)?;

    let (br_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_base, &[lp[2]])?;

    let (_, g) = b.emit_gamma(
        lr,
        is_z,
        &[],
        &[br_rec, br_base],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(lr, &g)?;
    let (_, lam_v) = b.emit_lambda(r0, lr, 3, 1, &[], self_f, syn)?;

    let (_, zero) = b.emit_const(r0, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, top_call) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[lam_v, lam_v, ps[0], zero],
        &[int_f],
        syn,
    )?;
    b.set_region_results(r0, &top_call)?;
    let module = b.finish();

    let (after, stats) = assert_contify_contract(
        &module,
        &interner,
        0,
        &[
            vec![EvalVal::Int(0)],
            vec![EvalVal::Int(1)],
            vec![EvalVal::Int(10)],
            vec![EvalVal::Int(50)],
        ],
    )?;
    assert_eq!(stats.recursive_lambdas_lowered, 1);
    assert_eq!(stats.theta_loops_created, 1);
    assert_eq!(stats.tail_calls_eliminated, 2);
    assert_eq!(
        count_kind(&after, |k| matches!(k, NodeKind::Apply { .. })),
        0
    );
    assert_eq!(
        count_kind(&after, |k| matches!(k, NodeKind::Theta { .. })),
        1
    );
    Ok(())
}

#[test]
fn mutually_tail_recursive_even_odd_and_guarded_multi_entry_loop() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::typed(ZirType::Unknown);

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("even_odd_guarded"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);

    let (odd_r, op) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, oz) = b.emit_const(odd_r, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, o_eq) = b.emit_prim(odd_r, PrimOp::Eq, &[op[1], oz], bool_f.clone(), syn)?;
    let (o_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, o1) = b.emit_const(o_rec, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, ok1) = b.emit_prim(o_rec, PrimOp::Sub, &[op[1], o1], int_f.clone(), syn)?;
    let (_, o_call) = b.emit_apply(
        o_rec,
        ApplyTarget::Indirect,
        &[op[0], op[0], ok1],
        std::slice::from_ref(&bool_f),
        syn,
    )?;
    b.set_region_results(o_rec, &o_call)?;
    let (o_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, fls) = b.emit_const(o_base, ConstVal::Bool(false), bool_f.clone(), syn)?;
    b.set_region_results(o_base, &[fls])?;
    let (_, og) = b.emit_gamma(
        odd_r,
        o_eq,
        &[],
        &[o_rec, o_base],
        std::slice::from_ref(&bool_f),
        syn,
    )?;
    b.set_region_results(odd_r, &og)?;
    let (_, odd_v) = b.emit_lambda(r0, odd_r, 2, 1, &[], unk_f.clone(), syn)?;

    let (even_r, ep) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(unk_f.clone()),
        ],
    )?;
    let (_, ez) = b.emit_const(even_r, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, e_eq) = b.emit_prim(even_r, PrimOp::Eq, &[ep[1], ez], bool_f.clone(), syn)?;
    let (e_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, e1) = b.emit_const(e_rec, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, ek1) = b.emit_prim(e_rec, PrimOp::Sub, &[ep[1], e1], int_f.clone(), syn)?;
    let (_, e_call) = b.emit_apply(
        e_rec,
        ApplyTarget::Indirect,
        &[ep[2], ep[0], ek1],
        std::slice::from_ref(&bool_f),
        syn,
    )?;
    b.set_region_results(e_rec, &e_call)?;
    let (e_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, tru) = b.emit_const(e_base, ConstVal::Bool(true), bool_f.clone(), syn)?;
    b.set_region_results(e_base, &[tru])?;
    let (_, eg) = b.emit_gamma(
        even_r,
        e_eq,
        &[],
        &[e_rec, e_base],
        std::slice::from_ref(&bool_f),
        syn,
    )?;
    b.set_region_results(even_r, &eg)?;
    let (_, even_v) = b.emit_lambda(r0, even_r, 2, 1, &[odd_v], unk_f, syn)?;

    let (_, z_top) = b.emit_const(r0, ConstVal::Int(Int::from(0)), int_f, syn)?;
    let (_, is_neg) = b.emit_prim(r0, PrimOp::Lt, &[ps[1], z_top], bool_f.clone(), syn)?;
    let (br_nonneg, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (br_even, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ce) = b.emit_apply(
        br_even,
        ApplyTarget::Indirect,
        &[even_v, even_v, ps[1]],
        std::slice::from_ref(&bool_f),
        syn,
    )?;
    b.set_region_results(br_even, &ce)?;
    let (br_odd, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, co) = b.emit_apply(
        br_odd,
        ApplyTarget::Indirect,
        &[odd_v, even_v, ps[1]],
        std::slice::from_ref(&bool_f),
        syn,
    )?;
    b.set_region_results(br_odd, &co)?;
    let (_, inner_g) = b.emit_gamma(
        br_nonneg,
        ps[0],
        &[],
        &[br_even, br_odd],
        std::slice::from_ref(&bool_f),
        syn,
    )?;
    b.set_region_results(br_nonneg, &inner_g)?;

    let (br_neg, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, fls_top) = b.emit_const(br_neg, ConstVal::Bool(false), bool_f.clone(), syn)?;
    b.set_region_results(br_neg, &[fls_top])?;

    let (_, outer_g) = b.emit_gamma(r0, is_neg, &[], &[br_nonneg, br_neg], &[bool_f], syn)?;
    b.set_region_results(r0, &outer_g)?;
    let module = b.finish();

    let mut inputs = Vec::new();
    for start_odd in [false, true] {
        for n in [-3, 0, 1, 2, 5, 8, 11] {
            inputs.push(vec![EvalVal::Bool(start_odd), EvalVal::Int(n)]);
        }
    }
    let (after, stats) = assert_contify_contract(&module, &interner, 0, &inputs)?;
    assert_eq!(stats.recursive_lambdas_lowered, 2);
    assert_eq!(stats.theta_loops_created, 1);
    assert_eq!(stats.tail_calls_eliminated, 4);
    assert_eq!(
        count_kind(&after, |k| matches!(k, NodeKind::Apply { .. })),
        0
    );
    assert_eq!(
        count_kind(&after, |k| matches!(k, NodeKind::Theta { .. })),
        1
    );
    Ok(())
}
