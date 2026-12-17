//! Split UMP-2 coverage tests for unauthorized `Apply` target edits and
//! whole-module `PortCall`/`ParBool`/`DagSchedule`/`ElseHandle` verification.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::rc_specialize::{RcSpecConfig, specialize_rc_ownership};
use zed_span::Span;
use zed_verify::{Grade, RcSpecCertError, build_rc_spec_cert, verify_rc_spec_cert};
use zed_zir::{
    ApplyTarget, ConstVal, DagChunkMeta, DagScheduleEmitSpec, DomainSummary, EdgeFact, ElseArm,
    ForkMode, IntInterval, ModuleBuilder, ParBoolOp, ParamSpec, PortOp, PrimOp, RegionKind,
    WorkQuantum, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

fn i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(1000),
    )))
}

fn arr_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

#[test]
fn rejects_unauthorized_apply_rewrite_and_verifies_port_parbool_dag_else() -> TestRes {
    let sp = Span::synthetic();

    // 1. Unauthorized Apply target change in original function (`fc` calling `fb` of same arity).
    let mut it_u = Interner::new();
    let f_a = it_u.intern("fa");
    let f_b = it_u.intern("fb");
    let f_c = it_u.intern("fc");
    let mut mbu = ModuleBuilder::new();
    let (fa, ra, aps) = mbu.begin_function(
        f_a,
        &[ParamSpec::new(arr_f()), ParamSpec::new(i64_f())],
        false,
        sp,
    )?;
    let (_, ap) = mbu.emit_prim(ra, PrimOp::ArrayPush, &[aps[0], aps[1]], arr_f(), sp)?;
    mbu.set_region_results(ra, &[ap])?;
    let (fb, rb, bps) = mbu.begin_function(
        f_b,
        &[ParamSpec::new(arr_f()), ParamSpec::new(i64_f())],
        false,
        sp,
    )?;
    let (_, bp) = mbu.emit_prim(rb, PrimOp::ArrayPush, &[bps[0], bps[1]], arr_f(), sp)?;
    mbu.set_region_results(rb, &[bp])?;
    let (fc, rc, cps) = mbu.begin_function(f_c, &[ParamSpec::new(arr_f())], true, sp)?;
    mbu.set_entry(fc);
    let (_, ku) = mbu.emit_const(rc, ConstVal::Int(Int::from(7)), i64_f(), sp)?;
    let (_, fru) = mbu.emit_prim(rc, PrimOp::ArrayMake, &[ku], arr_f(), sp)?;
    let (_, o1) = mbu.emit_apply(rc, ApplyTarget::Direct(fa), &[fru, ku], &[arr_f()], sp)?;
    let (_, o2) = mbu.emit_apply(rc, ApplyTarget::Direct(fa), &[cps[0], ku], &[arr_f()], sp)?;
    let (_, lu1) = mbu.emit_prim(rc, PrimOp::ArrayLen, &[o1[0]], i64_f(), sp)?;
    let (_, lu2) = mbu.emit_prim(rc, PrimOp::ArrayLen, &[o2[0]], i64_f(), sp)?;
    let (_, su) = mbu.emit_prim(rc, PrimOp::Add, &[lu1, lu2], i64_f(), sp)?;
    mbu.set_region_results(rc, &[su])?;
    let mu = mbu.finish();
    let ru = specialize_rc_ownership(&mu, &it_u, &RcSpecConfig::release())?;
    let spec_u = ru.cert.clones[0].spec_func;
    let mut m_app = ru.module.clone();
    let mbody = m_app.funcs.get(fc).ok_or("missing fc")?.body;
    let mnodes = m_app.regions.get(mbody).ok_or("missing rc")?.nodes.clone();
    for nid in mnodes {
        if let Some(n) = m_app.nodes.get_mut(nid)
            && n.kind
                == (zed_zir::NodeKind::Apply {
                    target: ApplyTarget::Direct(spec_u),
                })
        {
            n.kind = zed_zir::NodeKind::Apply {
                target: ApplyTarget::Direct(fb),
            };
            break;
        }
    }
    let c_app = build_rc_spec_cert(&mu, &m_app, &it_u, ru.cert.clones.clone())?;
    assert!(matches!(
        verify_rc_spec_cert(&mu, &m_app, &it_u, &c_app),
        Err(RcSpecCertError::CloneBodyMismatch { .. })
    ));

    // 2. Whole-module verification covering PortCall, ParBool, DagSchedule, ElseHandle(default: None).
    let mut it3 = Interner::new();
    let f_main3 = it3.intern("main_kinds");
    let oob = it3.intern("oob");
    let p_clk = it3.intern("clock");
    let mut mb3 = ModuleBuilder::new();
    let (mf3, rm3, mps3) = mb3.begin_function(f_main3, &[ParamSpec::new(i64_f())], true, sp)?;
    mb3.set_entry(mf3);
    let (_, st0) = mb3.emit_const(rm3, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, _) = mb3.emit_port_call(
        rm3,
        p_clk,
        PortOp::Read,
        &[st0],
        &[i64_f(), EdgeFact::typed(ZirType::State(p_clk))],
        sp,
    )?;
    let (pbb0, _) = mb3.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, bt0) = mb3.emit_const(pbb0, ConstVal::Bool(true), bool_f(), sp)?;
    mb3.set_region_results(pbb0, &[bt0])?;
    let (pbb1, _) = mb3.create_region(RegionKind::ParBoolBranch, &[])?;
    let (_, bt1) = mb3.emit_const(pbb1, ConstVal::Bool(false), bool_f(), sp)?;
    mb3.set_region_results(pbb1, &[bt1])?;
    let (_, _) = mb3.emit_par_bool(rm3, ParBoolOp::Or, false, &[], &[pbb0, pbb1], bool_f(), sp)?;
    let (ds0, _) = mb3.create_region(RegionKind::DagChunk, &[])?;
    mb3.set_region_results(ds0, &[mps3[0]])?;
    let (ds1, _) = mb3.create_region(RegionKind::DagChunk, &[])?;
    mb3.set_region_results(ds1, &[mps3[0]])?;
    let (_, _) = mb3.emit_dag_schedule(
        rm3,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Always,
            guard: None,
            outer_inputs: &[],
            chunks: vec![
                DagChunkMeta {
                    region: ds0,
                    quantum: WorkQuantum::constant(10, 10, 0),
                    heft_rank: 10,
                    lpt_rank: 10,
                    heft_lane: 0,
                    input_sources: Vec::new(),
                    result_count: 1,
                },
                DagChunkMeta {
                    region: ds1,
                    quantum: WorkQuantum::constant(10, 10, 0),
                    heft_rank: 10,
                    lpt_rank: 10,
                    heft_lane: 1,
                    input_sources: Vec::new(),
                    result_count: 1,
                },
            ],
            edges: Vec::new(),
            output_sources: vec![(0, 0), (1, 0)],
            out_facts: &[i64_f(), i64_f()],
        },
        sp,
    )?;
    let (eb, _) = mb3.create_region(RegionKind::ElseBody, &[])?;
    mb3.set_region_results(eb, &[mps3[0]])?;
    let (eh, _) = mb3.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    mb3.set_region_results(eh, &[mps3[0]])?;
    let (_, eo) = mb3.emit_else_handle(
        rm3,
        eb,
        &[ElseArm {
            atom: oob,
            handler: eh,
        }],
        None,
        &[],
        &[i64_f()],
        sp,
    )?;
    mb3.set_region_results(rm3, &[eo[0]])?;
    let m3 = mb3.finish();
    let r3 = specialize_rc_ownership(&m3, &it3, &RcSpecConfig::release())?;
    assert_eq!(
        verify_rc_spec_cert(&m3, &r3.module, &it3, &r3.cert)?.grade,
        Grade::Proved
    );
    Ok(())
}
