//! Law-replay Group D1/D2 and incremental effects coverage split from `verify_audit_cov_e`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, LawReplayContext, PortCommutePolicy, RewriteStep, StepJustification, VerifyCert,
    replay_law_cert, replay_law_step,
};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, ModuleBuilder, ParamSpec, PortOp, PrimOp, RegionKind,
    ZirType, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn arr_int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn map_int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

#[test]
fn t06_law_replay_d2_and_incremental_many_effects() -> TestRes {
    let mut interner = Interner::new();
    let p_a = interner.intern("io_a");
    let p_b = interner.intern("io_b");
    let st_a = EdgeFact::typed(ZirType::State(p_a));
    let st_b = EdgeFact::typed(ZirType::State(p_b));

    let mut b = ModuleBuilder::new();
    let (fid, er, ps) = b.begin_function(
        interner.intern("many_ports"),
        &[
            ParamSpec::new(st_a.clone()),
            ParamSpec::new(st_b.clone()),
            ParamSpec::new(int_f()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let mut sa = ps[0];
    let mut sb = ps[1];
    let mut acc = ps[2];
    let mut port_nids = Vec::new();
    for i in 0..18 {
        if i % 2 == 0 {
            let (pn, outs) =
                b.emit_port_call(er, p_b, PortOp::Read, &[sb], &[int_f(), st_b.clone()], sp())?;
            acc = outs[0];
            sb = outs[1];
            port_nids.push(pn.0);
        } else {
            let (pn, outs) = b.emit_port_call(
                er,
                p_a,
                PortOp::Push,
                &[sa, acc],
                std::slice::from_ref(&st_a),
                sp(),
            )?;
            sa = outs[0];
            port_nids.push(pn.0);
        }
    }
    b.set_region_results(er, &[sa, sb, acc])?;
    let m = b.finish();

    let d = alpha_hash_module(&m, &interner)?;
    let mut ctx = LawReplayContext::strict();
    ctx.port_commutativity.insert(p_a, PortCommutePolicy::All);
    ctx.port_commutativity.insert(p_b, PortCommutePolicy::All);
    let step = RewriteStep {
        before: d,
        after: d,
        matched: port_nids,
        justification: StepJustification::Law {
            law: AlgebraLawId::PortCommutationBarrier,
            side: None,
        },
    };
    let _ = replay_law_step(&m, &m, &step, &interner, &ctx);
    let cert = VerifyCert {
        initial: d,
        final_addr: d,
        steps: vec![step.clone(), step],
    };
    let _ = replay_law_cert(&m, &m, &cert, &interner, &ctx);
    Ok(())
}

#[test]
fn t07_law_replay_group_d1_const_pred_array_make() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, er, _) = b.begin_function(interner.intern("d1_const_pred"), &[], true, sp())?;
    b.set_entry(fid);
    let (_, c1) = b.emit_const(er, ConstVal::Int(Int::from(10)), int_f(), sp())?;
    let (_, c2) = b.emit_const(er, ConstVal::Int(Int::from(20)), int_f(), sp())?;
    let (arr_nid, arr) = b.emit_prim(er, PrimOp::ArrayMake, &[c1, c2], arr_int_f(), sp())?;
    let (pr, _pp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f()), ParamSpec::new(int_f())],
    )?;
    let (_, bt) = b.emit_const(pr, ConstVal::Bool(true), bool_f(), sp())?;
    b.set_region_results(pr, &[bt])?;
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int, ZirType::Int],
        results: vec![ZirType::Bool],
    });
    let (_, pred) = b.emit_lambda(er, pr, 2, 1, &[], fn_f, sp())?;
    let (filt_nid, filt) = b.emit_discard(
        er,
        arr,
        pred,
        false,
        EmptyLevelPolicy::PreserveEmpty,
        None,
        map_int_f(),
        sp(),
    )?;
    b.set_region_results(er, &[filt])?;
    let m = b.finish();

    let d = alpha_hash_module(&m, &interner)?;
    let step = RewriteStep {
        before: d,
        after: d,
        matched: vec![arr_nid.0, filt_nid.0],
        justification: StepJustification::Law {
            law: AlgebraLawId::DiscardFamFusion,
            side: None,
        },
    };
    zed_zir::validate_module(&m)?;
    let _ = replay_law_step(&m, &m, &step, &interner, &LawReplayContext::strict());
    Ok(())
}
