//! Self-recursive, mutually-tail-recursive SCC (`even`/`odd`, guarded multi-entry),
//! and adversarial negative/kept-closure tests for `contify-zir`.

mod common;

use std::error::Error;

use common::{EvalVal, assert_contify_contract};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, ContifyDecision, ContifySkipReason, EdgeFact, ElseArm, ModuleBuilder,
    ParamSpec, PortOp, PrimOp, RegionId, RegionKind, ValueId, ZirError, ZirType, alpha_hash_module,
    analyze_contification, contify_module, contify_module_in_place,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn non_tail_escaping_merged_uncalled_and_else_body_stay_closures() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let err_sym = interner.intern("err");
    let port_sym = interner.intern("io");
    let state_f = EdgeFact::typed(ZirType::State(port_sym));

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("non_tail"),
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f),
            ParamSpec::new(fn_f.clone()),
            ParamSpec::new(state_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);

    let make_id_lam =
        |b: &mut ModuleBuilder, parent: RegionId| -> Result<(zed_zir::NodeId, ValueId), ZirError> {
            let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
            b.set_region_results(lr, &[lp[0]])?;
            b.emit_lambda(parent, lr, 1, 1, &[], fn_f.clone(), syn)
        };

    let (n_nontail, v_nontail) = make_id_lam(&mut b, r0)?;
    let (_, nt_out) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[v_nontail, ps[0]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    let (_, c2) = b.emit_const(r0, ConstVal::Int(Int::from(2)), int_f.clone(), syn)?;
    let (_, sum1) = b.emit_prim(r0, PrimOp::Add, &[nt_out[0], c2], int_f.clone(), syn)?;

    let (n_tup, v_tup) = make_id_lam(&mut b, r0)?;
    let (_, _) = b.emit_prim(r0, PrimOp::TupleMake, &[v_tup], EdgeFact::unknown(), syn)?;

    let (n_arg, v_arg) = make_id_lam(&mut b, r0)?;
    let (_, _) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[ps[2], v_arg],
        std::slice::from_ref(&int_f),
        syn,
    )?;

    let (n_m1, v_m1) = make_id_lam(&mut b, r0)?;
    let (n_m2, v_m2) = make_id_lam(&mut b, r0)?;
    let (mb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(mb0, &[v_m1])?;
    let (mb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(mb1, &[v_m2])?;
    let (_, merged) = b.emit_gamma(
        r0,
        ps[1],
        &[],
        &[mb0, mb1],
        std::slice::from_ref(&fn_f),
        syn,
    )?;
    let (_, _) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[merged[0], sum1],
        std::slice::from_ref(&int_f),
        syn,
    )?;

    let (n_port, v_port) = make_id_lam(&mut b, r0)?;
    let (_, _) = b.emit_port_call(
        r0,
        port_sym,
        PortOp::Push,
        &[ps[3], v_port],
        std::slice::from_ref(&state_f),
        syn,
    )?;

    let (n_dead, _) = make_id_lam(&mut b, r0)?;

    let (n_else, v_else) = make_id_lam(&mut b, r0)?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, e_call) = b.emit_apply(
        eb,
        ApplyTarget::Indirect,
        &[v_else, sum1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(eb, &e_call)?;
    let (eh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(
            err_sym,
        ))))],
    )?;
    let (_, fallback) = b.emit_const(eh, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    b.set_region_results(eh, &[fallback])?;
    let (_, eh_out) = b.emit_else_handle(
        r0,
        eb,
        &[ElseArm {
            atom: err_sym,
            handler: eh,
        }],
        None,
        &[],
        &[int_f],
        syn,
    )?;
    b.set_region_results(r0, &eh_out)?;
    let module = b.finish();

    let plan = analyze_contification(&module)?;
    assert_eq!(plan.contifiable_count(), 0);
    assert_eq!(
        plan.decision(n_nontail),
        Some(ContifyDecision::Kept(ContifySkipReason::NonTailCall))
    );
    assert_eq!(
        plan.decision(n_tup),
        Some(ContifyDecision::Kept(ContifySkipReason::Escapes))
    );
    assert_eq!(
        plan.decision(n_arg),
        Some(ContifyDecision::Kept(ContifySkipReason::Escapes))
    );
    assert_eq!(
        plan.decision(n_m1),
        Some(ContifyDecision::Kept(ContifySkipReason::Escapes))
    );
    assert_eq!(
        plan.decision(n_m2),
        Some(ContifyDecision::Kept(ContifySkipReason::Escapes))
    );
    assert_eq!(
        plan.decision(n_port),
        Some(ContifyDecision::Kept(ContifySkipReason::Escapes))
    );
    assert_eq!(
        plan.decision(n_dead),
        Some(ContifyDecision::Kept(ContifySkipReason::Uncalled))
    );
    assert_eq!(
        plan.decision(n_else),
        Some(ContifyDecision::Kept(ContifySkipReason::NonTailCall))
    );

    let h_before = alpha_hash_module(&module, &interner)?;
    let (after, stats) = contify_module(&module)?;
    assert_eq!(stats.lambdas_contified, 0);
    assert_eq!(stats.lambdas_kept, 8);
    assert_eq!(alpha_hash_module(&after, &interner)?, h_before);

    let mut inplace = module;
    let in_stats = contify_module_in_place(&mut inplace)?;
    assert_eq!(in_stats, stats);
    assert_eq!(alpha_hash_module(&inplace, &interner)?, h_before);
    Ok(())
}

#[test]
fn else_handler_tail_call_contifies_while_preserving_body_atom_dispatch() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let err_a = interner.intern("err_a");
    let err_b = interner.intern("err_b");
    let atom_a_f = EdgeFact::typed(ZirType::Atom(Some(err_a)));
    let atom_b_f = EdgeFact::typed(ZirType::Atom(Some(err_b)));
    let body_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Int,
        ZirType::Atom(Some(err_a)),
        ZirType::Atom(Some(err_b)),
    ]));
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("else_handler_join"),
        &[ParamSpec::new(bool_f), ParamSpec::new(int_f.clone())],
        true,
        syn,
    )?;
    b.set_entry(fid);

    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, c100) = b.emit_const(lr, ConstVal::Int(Int::from(100)), int_f.clone(), syn)?;
    let (_, sum) = b.emit_prim(lr, PrimOp::Add, &[lp[0], c100], int_f.clone(), syn)?;
    b.set_region_results(lr, &[sum])?;
    let (_, rec_v) = b.emit_lambda(r0, lr, 1, 1, &[], fn_f, syn)?;

    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (eb_ok, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb_ok, &[ps[1]])?;
    let (eb_err, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ea) = b.emit_const(eb_err, ConstVal::Atom(err_a), atom_a_f.clone(), syn)?;
    b.set_region_results(eb_err, &[ea])?;
    let (_, eb_g) = b.emit_gamma(
        eb,
        ps[0],
        &[],
        &[eb_ok, eb_err],
        std::slice::from_ref(&body_f),
        syn,
    )?;
    b.set_region_results(eb, &eb_g)?;

    let (h1, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(atom_a_f)])?;
    let (_, c1) = b.emit_const(h1, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, r1) = b.emit_apply(
        h1,
        ApplyTarget::Indirect,
        &[rec_v, c1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(h1, &r1)?;

    let (hdef, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(atom_b_f)])?;
    let (_, c2) = b.emit_const(hdef, ConstVal::Int(Int::from(2)), int_f.clone(), syn)?;
    let (_, r2) = b.emit_apply(
        hdef,
        ApplyTarget::Indirect,
        &[rec_v, c2],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(hdef, &r2)?;

    let (_, eh_out) = b.emit_else_handle(
        r0,
        eb,
        &[ElseArm {
            atom: err_a,
            handler: h1,
        }],
        Some(hdef),
        &[],
        &[int_f],
        syn,
    )?;
    b.set_region_results(r0, &eh_out)?;
    let module = b.finish();

    let (_, stats) = assert_contify_contract(
        &module,
        &interner,
        0,
        &[
            vec![EvalVal::Bool(false), EvalVal::Int(7)],
            vec![EvalVal::Bool(true), EvalVal::Int(7)],
        ],
    )?;
    assert_eq!(stats.join_points_lowered, 1);
    assert_eq!(stats.tail_calls_eliminated, 2);
    Ok(())
}
