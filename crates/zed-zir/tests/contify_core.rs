//! Core correctness, semantic-oracle equivalence, Perceus RC balance,
//! α-invariant hash, and lossless codec round-trip tests for `contify-zir`.

mod common;

use std::error::Error;

use common::{EvalVal, assert_contify_contract, count_kind};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, ContifyDecision, EdgeFact, ModuleBuilder, NodeKind,
    ParamSpec, PrimOp, RegionKind, ZirError, ZirType, analyze_contification,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn single_tail_call_and_guarded_arm_eliminate_closure() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });

    // Guarded arm: `let k = \a [z] -> a * 2 + z; if c { k(x + 1) } else { x }`
    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("guarded"),
        &[
            ParamSpec::new(bool_f),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);

    let (lam_r, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, c2) = b.emit_const(lam_r, ConstVal::Int(Int::from(2)), int_f.clone(), syn)?;
    let (_, prod) = b.emit_prim(lam_r, PrimOp::Mul, &[lp[0], c2], int_f.clone(), syn)?;
    let (_, res) = b.emit_prim(lam_r, PrimOp::Add, &[prod, lp[1]], int_f.clone(), syn)?;
    b.set_region_results(lam_r, &[res])?;
    let (lam_n, lam_v) = b.emit_lambda(r0, lam_r, 1, 1, &[ps[2]], fn_f, syn)?;

    let (br_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_f, &[ps[1]])?;

    let (br_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = b.emit_const(br_t, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, inc) = b.emit_prim(br_t, PrimOp::Add, &[ps[1], c1], int_f.clone(), syn)?;
    let (call_n, call_out) = b.emit_apply(
        br_t,
        ApplyTarget::Indirect,
        &[lam_v, inc],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(br_t, &call_out)?;

    let (_, gam) = b.emit_gamma(r0, ps[0], &[], &[br_f, br_t], &[int_f], syn)?;
    b.set_region_results(r0, &gam)?;
    let module = b.finish();

    let plan = analyze_contification(&module)?;
    assert_eq!(
        plan.decision(lam_n),
        Some(ContifyDecision::SingleCall { call_site: call_n })
    );
    assert_eq!(plan.lambda_count(), 1);
    assert_eq!(plan.contifiable_count(), 1);
    assert_eq!(plan.scc_count(), 1);
    assert_eq!(plan.decisions().len(), 1);

    let (_, stats) = assert_contify_contract(
        &module,
        &interner,
        0,
        &[
            vec![EvalVal::Bool(false), EvalVal::Int(7), EvalVal::Int(10)],
            vec![EvalVal::Bool(true), EvalVal::Int(7), EvalVal::Int(10)],
        ],
    )?;
    assert_eq!(stats.single_call_inlined, 1);
    assert_eq!(stats.tail_calls_eliminated, 1);
    Ok(())
}

#[test]
fn multi_arm_gamma_join_point_emits_body_once_without_duplication() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("uniform_join"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        syn,
    )?;
    b.set_entry(fid);

    let (lam_r, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, c3) = b.emit_const(lam_r, ConstVal::Int(Int::from(3)), int_f.clone(), syn)?;
    let (_, m1) = b.emit_prim(lam_r, PrimOp::Mul, &[lp[0], c3], int_f.clone(), syn)?;
    let (_, m2) = b.emit_prim(lam_r, PrimOp::Add, &[m1, lp[0]], int_f.clone(), syn)?;
    b.set_region_results(lam_r, &[m2])?;
    let (lam_n, lam_v) = b.emit_lambda(r0, lam_r, 1, 1, &[], fn_f, syn)?;

    let mut brs = Vec::new();
    for arm in 0..4i64 {
        let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, ca) = b.emit_const(br, ConstVal::Int(Int::from(arm + 1)), int_f.clone(), syn)?;
        let (_, arg) = b.emit_prim(br, PrimOp::Add, &[ps[1], ca], int_f.clone(), syn)?;
        let (_, out) = b.emit_apply(
            br,
            ApplyTarget::Indirect,
            &[lam_v, arg],
            std::slice::from_ref(&int_f),
            syn,
        )?;
        b.set_region_results(br, &out)?;
        brs.push(br);
    }
    let (_, gam) = b.emit_gamma(r0, ps[0], &[], &brs, &[int_f], syn)?;
    b.set_region_results(r0, &gam)?;
    let module = b.finish();

    let (after, stats) = assert_contify_contract(
        &module,
        &interner,
        0,
        &[
            vec![EvalVal::Int(0), EvalVal::Int(5)],
            vec![EvalVal::Int(1), EvalVal::Int(5)],
            vec![EvalVal::Int(2), EvalVal::Int(5)],
            vec![EvalVal::Int(3), EvalVal::Int(5)],
        ],
    )?;
    assert_eq!(stats.join_points_lowered, 1);
    assert_eq!(stats.tail_calls_eliminated, 4);
    assert_eq!(
        analyze_contification(&module)?.decision(lam_n),
        Some(ContifyDecision::JoinPoint { host_region: r0 })
    );
    assert_eq!(
        count_kind(&after, |k| matches!(k, NodeKind::Prim(PrimOp::Mul))),
        1
    );
    Ok(())
}

#[test]
fn multi_target_partial_join_and_cross_calling_joins() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("multi_join"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        syn,
    )?;
    b.set_entry(fid);

    let (k2_r, k2p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, c10) = b.emit_const(k2_r, ConstVal::Int(Int::from(10)), int_f.clone(), syn)?;
    let (_, k2_out) = b.emit_prim(k2_r, PrimOp::Mul, &[k2p[0], c10], int_f.clone(), syn)?;
    b.set_region_results(k2_r, &[k2_out])?;
    let (_, k2_v) = b.emit_lambda(r0, k2_r, 1, 1, &[], fn_f.clone(), syn)?;

    let (k1_r, k1p) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(fn_f.clone())],
    )?;
    let (_, ten) = b.emit_const(k1_r, ConstVal::Int(Int::from(10)), int_f.clone(), syn)?;
    let (_, gt) = b.emit_prim(k1_r, PrimOp::Gt, &[k1p[0], ten], bool_f, syn)?;
    let (k1_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c100) = b.emit_const(k1_f, ConstVal::Int(Int::from(100)), int_f.clone(), syn)?;
    let (_, f_val) = b.emit_prim(k1_f, PrimOp::Add, &[k1p[0], c100], int_f.clone(), syn)?;
    b.set_region_results(k1_f, &[f_val])?;
    let (k1_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, call_k2) = b.emit_apply(
        k1_t,
        ApplyTarget::Indirect,
        &[k1p[1], k1p[0]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(k1_t, &call_k2)?;
    let (_, k1_g) = b.emit_gamma(
        k1_r,
        gt,
        &[],
        &[k1_f, k1_t],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(k1_r, &k1_g)?;
    let (_, k1_v) = b.emit_lambda(r0, k1_r, 1, 1, &[k2_v], fn_f, syn)?;

    let mut brs = Vec::new();
    for (idx, callee) in [Some(k1_v), Some(k1_v), Some(k2_v), Some(k2_v), None]
        .into_iter()
        .enumerate()
    {
        let (br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        if let Some(cv) = callee {
            let (_, d) = b.emit_const(
                br,
                ConstVal::Int(Int::from(idx as i64 + 1)),
                int_f.clone(),
                syn,
            )?;
            let (_, arg) = b.emit_prim(br, PrimOp::Add, &[ps[1], d], int_f.clone(), syn)?;
            let (_, out) = b.emit_apply(
                br,
                ApplyTarget::Indirect,
                &[cv, arg],
                std::slice::from_ref(&int_f),
                syn,
            )?;
            b.set_region_results(br, &out)?;
        } else {
            b.set_region_results(br, &[ps[1]])?;
        }
        brs.push(br);
    }
    let (_, gam) = b.emit_gamma(r0, ps[0], &[], &brs, &[int_f], syn)?;
    b.set_region_results(r0, &gam)?;
    let module = b.finish();

    let (_, stats) = assert_contify_contract(
        &module,
        &interner,
        0,
        &[
            vec![EvalVal::Int(0), EvalVal::Int(2)],
            vec![EvalVal::Int(1), EvalVal::Int(15)],
            vec![EvalVal::Int(2), EvalVal::Int(4)],
            vec![EvalVal::Int(3), EvalVal::Int(4)],
            vec![EvalVal::Int(4), EvalVal::Int(9)],
        ],
    )?;
    assert_eq!(stats.lambdas_contified, 2);
    assert_eq!(stats.join_points_lowered, 2);
    assert_eq!(stats.tail_calls_eliminated, 5);
    Ok(())
}

#[test]
fn deep_chain_load_param_return_out_of_order_and_heap_rc() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let pair_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str, ZirType::Str]));
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Str],
        results: vec![ZirType::Tuple(vec![ZirType::Str, ZirType::Str])],
    });

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("heap_chain"),
        &[ParamSpec::new(str_f.clone()), ParamSpec::new(str_f.clone())],
        true,
        syn,
    )?;
    b.set_entry(fid);

    let (base_r, _bp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(str_f.clone()), ParamSpec::new(str_f.clone())],
    )?;
    let (_, lp0) = b.emit_load_param(
        base_r,
        0,
        str_f.clone().with_alias(AliasClass::Region(base_r)),
        syn,
    )?;
    let (_, lp1) = b.emit_load_param(base_r, 1, str_f.clone(), syn)?;
    let (_, tup) = b.emit_prim(base_r, PrimOp::TupleMake, &[lp0, lp1], pair_f.clone(), syn)?;
    let _ = b.emit_return(base_r, &[tup], syn)?;
    b.set_region_results(base_r, &[tup])?;
    let (_, mut prev_v) = b.emit_lambda(r0, base_r, 1, 1, &[ps[1]], fn_f.clone(), syn)?;

    for _ in 0..7 {
        let (lr, lp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(str_f.clone()), ParamSpec::new(fn_f.clone())],
        )?;
        let (_, out) = b.emit_apply(
            lr,
            ApplyTarget::Indirect,
            &[lp[1], lp[0]],
            std::slice::from_ref(&pair_f),
            syn,
        )?;
        b.set_region_results(lr, &out)?;
        let (_, lv) = b.emit_lambda(r0, lr, 1, 1, &[prev_v], fn_f.clone(), syn)?;
        prev_v = lv;
    }
    let (_, call) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[prev_v, ps[0]],
        std::slice::from_ref(&pair_f),
        syn,
    )?;
    let _ = b.emit_return(r0, &call, syn)?;
    b.set_region_results(r0, &call)?;
    let mut module = b.finish();
    module
        .regions
        .get_mut(r0)
        .ok_or(ZirError::EmptyGraph)?
        .nodes
        .reverse();

    let (_, stats) = assert_contify_contract(
        &module,
        &interner,
        0,
        &[vec![
            EvalVal::Str("hello".to_string()),
            EvalVal::Str("world".to_string()),
        ]],
    )?;
    assert_eq!(stats.lambdas_contified, 8);
    assert_eq!(stats.single_call_inlined, 8);
    assert_eq!(stats.tail_calls_eliminated, 8);
    Ok(())
}
