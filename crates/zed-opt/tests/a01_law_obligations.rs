#![forbid(unsafe_code)]
//! Non-vacuous `#1077` regression tests for `P01 / P0-1`:
//! multi-witness law steps (`StepJustification::LawMulti`) batch all distinct
//! linear obligations into a single rewrite step instead of deferring `O(N)`
//! full module rebuilds.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{LawConfig, PortCommutativity, optimize_laws};
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, Grade, LawReplayContext, PortCommutePolicy, StepJustification,
    decode_verify_cert, encode_verify_cert, linear_witness_digest, replay_law_cert,
    validate_verify_cert,
};
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PortOp, PrimOp, Purity, ZirType, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

#[test]
fn dead_pruning_three_distinct_divisors_emits_single_law_multi_step() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("div_prune"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    for d in [2i64, 3, 4] {
        let (_, cd) = b.emit_const(root, ConstVal::Int(Int::from(d)), f_int(), sp())?;
        let _ = b.emit_prim(root, PrimOp::Div, &[ps[0], cd], f_int(), sp())?;
    }
    b.set_region_results(root, &[ps[0]])?;
    let before = b.finish();
    validate_module(&before)?;

    let cfg = LawConfig::release().only_law(AlgebraLawId::DeadPruning);
    let res = optimize_laws(&before, &interner, &cfg)?;
    validate_module(&res.module)?;
    validate_verify_cert(&res.cert)?;

    assert_eq!(res.stats.cert_steps, 1);
    assert_eq!(res.cert.steps.len(), 1);
    match &res.cert.steps[0].justification {
        StepJustification::LawMulti { law, sides } => {
            assert_eq!(*law, AlgebraLawId::DeadPruning);
            assert_eq!(sides.len(), 3);
            assert!(
                sides
                    .windows(2)
                    .all(|w| linear_witness_digest(&w[0]) < linear_witness_digest(&w[1]))
            );
        }
        other => return Err(format!("expected LawMulti, got {other:?}").into()),
    }

    let decoded = decode_verify_cert(&encode_verify_cert(&res.cert))?;
    assert_eq!(decoded, res.cert);
    assert_eq!(
        replay_law_cert(
            &before,
            &res.module,
            &decoded,
            &interner,
            &LawReplayContext::default()
        )?,
        Grade::Proved
    );
    Ok(())
}

#[test]
fn port_commutation_distinct_keys_two_pairs_emits_single_law_multi_step() -> TestRes {
    let mut interner = Interner::new();
    let port = interner.intern("kv");
    let st_fact = EdgeFact::typed(ZirType::State(port));
    let st_imp = EdgeFact {
        purity: Purity::Impure,
        ..st_fact.clone()
    };

    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("port_pairs"),
        &[ParamSpec::new(st_fact)],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, k1) = b.emit_const(root, ConstVal::Int(Int::from(20)), f_int(), sp())?;
    let (_, k2) = b.emit_const(root, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, k3) = b.emit_const(root, ConstVal::Int(Int::from(45)), f_int(), sp())?;
    let (_, k4) = b.emit_const(root, ConstVal::Int(Int::from(30)), f_int(), sp())?;
    let (_, o1) = b.emit_port_call(
        root,
        port,
        PortOp::Push,
        &[ps[0], k1],
        std::slice::from_ref(&st_imp),
        sp(),
    )?;
    let (_, o2) = b.emit_port_call(
        root,
        port,
        PortOp::Push,
        &[o1[0], k2],
        std::slice::from_ref(&st_imp),
        sp(),
    )?;
    let (_, o3) = b.emit_port_call(
        root,
        port,
        PortOp::Push,
        &[o2[0], k3],
        std::slice::from_ref(&st_imp),
        sp(),
    )?;
    let (_, o4) = b.emit_port_call(root, port, PortOp::Push, &[o3[0], k4], &[st_imp], sp())?;
    b.set_region_results(root, &[o4[0]])?;
    let before = b.finish();
    validate_module(&before)?;

    let mut cfg = LawConfig::release().only_law(AlgebraLawId::PortCommutationBarrier);
    cfg.port_commutativity
        .insert(port, PortCommutativity::DistinctKeys);
    let res = optimize_laws(&before, &interner, &cfg)?;
    validate_module(&res.module)?;
    validate_verify_cert(&res.cert)?;

    assert_eq!(res.stats.cert_steps, 1);
    match &res.cert.steps[0].justification {
        StepJustification::LawMulti { law, sides } => {
            assert_eq!(*law, AlgebraLawId::PortCommutationBarrier);
            assert_eq!(sides.len(), 2);
        }
        other => return Err(format!("expected LawMulti, got {other:?}").into()),
    }

    let mut ctx = LawReplayContext::default();
    ctx.port_commutativity
        .insert(port, PortCommutePolicy::DistinctKeys);
    assert_eq!(
        replay_law_cert(&before, &res.module, &res.cert, &interner, &ctx)?,
        Grade::Proved
    );
    Ok(())
}
