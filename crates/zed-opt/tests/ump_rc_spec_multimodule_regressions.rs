//! Regressions for UMP-2 multi-module chained specialization (`f` calls `g` with
//! `g < f`, both specialized in the same batch) and fail-closed `Apply` tamper rejection.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::rc_specialize::{RcSpecConfig, specialize_rc_ownership};
use zed_span::Span;
use zed_verify::{Grade, RcSpecCertError, build_rc_spec_cert, verify_rc_spec_cert};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeKind, ParamSpec, PrimOp, ZirModule,
    ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn arr_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

/// Builds a module where `g` (`FuncId(0)`) is called by `f` (`FuncId(1)`), and both
/// `g` and `f` have mixed `Unique` + `Dynamic` callers so both are specialized in the
/// same batch (`g` before `f` in ascending `FuncId` order).
fn build_chained_caller_callee_module()
-> Result<(ZirModule, Interner, FuncId, FuncId), Box<dyn Error>> {
    let mut it = Interner::new();
    let f_g = it.intern("callee_g");
    let f_f = it.intern("caller_f");
    let f_main = it.intern("main");
    let mut mb = ModuleBuilder::new();

    // g(arr, x): arr.push(x) — benefits from Unique(arr)
    let (g_fid, r_g, gps) = mb.begin_function(
        f_g,
        &[ParamSpec::new(arr_f()), ParamSpec::new(i64_f())],
        false,
        sp(),
    )?;
    let (_, g_out) = mb.emit_prim(r_g, PrimOp::ArrayPush, &[gps[0], gps[1]], arr_f(), sp())?;
    mb.set_region_results(r_g, &[g_out])?;

    // f(arr, x): fresh = [x]; g_res = g(fresh, x); arr.push(g_res.len)
    // Calls `g` with a Unique fresh array AND itself benefits from Unique(arr).
    let (f_fid, r_f, fps) = mb.begin_function(
        f_f,
        &[ParamSpec::new(arr_f()), ParamSpec::new(i64_f())],
        false,
        sp(),
    )?;
    let (_, fresh_g) = mb.emit_prim(r_f, PrimOp::ArrayMake, &[fps[1]], arr_f(), sp())?;
    let (_, g_u) = mb.emit_apply(
        r_f,
        ApplyTarget::Direct(g_fid),
        &[fresh_g, fps[1]],
        &[arr_f()],
        sp(),
    )?;
    let (_, glen) = mb.emit_prim(r_f, PrimOp::ArrayLen, &[g_u[0]], i64_f(), sp())?;
    let (_, f_out) = mb.emit_prim(r_f, PrimOp::ArrayPush, &[fps[0], glen], arr_f(), sp())?;
    mb.set_region_results(r_f, &[f_out])?;

    // main(dyn_arr):
    //   calls g(dyn_arr, 1)  -> makes g mixed (Unique in f, Dynamic in main)
    //   calls f(fresh, 2)    -> Unique call to f
    //   calls f(dyn_arr2, 3) -> makes f mixed (Unique + Dynamic in main)
    let (m_fid, r_m, mps) = mb.begin_function(
        f_main,
        &[ParamSpec::new(arr_f()), ParamSpec::new(arr_f())],
        true,
        sp(),
    )?;
    mb.set_entry(m_fid);
    let (_, c1) = mb.emit_const(r_m, ConstVal::Int(Int::from(1)), i64_f(), sp())?;
    let (_, c2) = mb.emit_const(r_m, ConstVal::Int(Int::from(2)), i64_f(), sp())?;
    let (_, c3) = mb.emit_const(r_m, ConstVal::Int(Int::from(3)), i64_f(), sp())?;
    let (_, fresh_f) = mb.emit_prim(r_m, PrimOp::ArrayMake, &[c2], arr_f(), sp())?;
    let (_, r1) = mb.emit_apply(
        r_m,
        ApplyTarget::Direct(g_fid),
        &[mps[0], c1],
        &[arr_f()],
        sp(),
    )?;
    let (_, r2) = mb.emit_apply(
        r_m,
        ApplyTarget::Direct(f_fid),
        &[fresh_f, c2],
        &[arr_f()],
        sp(),
    )?;
    let (_, r3) = mb.emit_apply(
        r_m,
        ApplyTarget::Direct(f_fid),
        &[mps[1], c3],
        &[arr_f()],
        sp(),
    )?;
    let (_, l1) = mb.emit_prim(r_m, PrimOp::ArrayLen, &[r1[0]], i64_f(), sp())?;
    let (_, l2) = mb.emit_prim(r_m, PrimOp::ArrayLen, &[r2[0]], i64_f(), sp())?;
    let (_, l3) = mb.emit_prim(r_m, PrimOp::ArrayLen, &[r3[0]], i64_f(), sp())?;
    let (_, s1) = mb.emit_prim(r_m, PrimOp::Add, &[l1, l2], i64_f(), sp())?;
    let (_, s2) = mb.emit_prim(r_m, PrimOp::Add, &[s1, l3], i64_f(), sp())?;
    mb.set_region_results(r_m, &[s2])?;

    Ok((mb.finish(), it, g_fid, f_fid))
}

#[test]
fn chained_caller_callee_both_specialize_and_certify_cleanly() -> TestRes {
    let (before, interner, g_fid, f_fid) = build_chained_caller_callee_module()?;
    let res = specialize_rc_ownership(&before, &interner, &RcSpecConfig::release())?;
    assert_eq!(res.stats.functions_specialized, 2);

    let rep = verify_rc_spec_cert(&before, &res.module, &interner, &res.cert)?;
    assert_eq!(rep.grade, Grade::Proved);
    assert_eq!(rep.clones_verified, 2);

    // Negative control: forging `f_spec`'s inner call from `Direct(g)` to `Direct(g_spec)`
    // (the exact bug that occurred before two-phase cloning) MUST still be rejected fail-closed!
    let g_spec = res
        .cert
        .clones
        .iter()
        .find(|c| c.base_func == g_fid)
        .map(|c| c.spec_func)
        .ok_or("missing g_spec clone")?;
    let f_spec = res
        .cert
        .clones
        .iter()
        .find(|c| c.base_func == f_fid)
        .map(|c| c.spec_func)
        .ok_or("missing f_spec clone")?;

    let mut tampered = res.module.clone();
    let f_spec_body = tampered.funcs.get(f_spec).ok_or("missing f_spec def")?.body;
    let nodes = tampered
        .regions
        .get(f_spec_body)
        .ok_or("missing f_spec body")?
        .nodes
        .clone();
    let mut forged = false;
    for nid in nodes {
        if let Some(n) = tampered.nodes.get_mut(nid)
            && n.kind
                == (NodeKind::Apply {
                    target: ApplyTarget::Direct(g_fid),
                })
        {
            n.kind = NodeKind::Apply {
                target: ApplyTarget::Direct(g_spec),
            };
            forged = true;
        }
    }
    assert!(forged, "expected Direct(g) inside f_spec");
    let forged_cert = build_rc_spec_cert(&before, &tampered, &interner, res.cert.clones.clone())?;
    let err = verify_rc_spec_cert(&before, &tampered, &interner, &forged_cert)
        .expect_err("forged Apply rewrite inside clone must fail closed");
    assert!(
        matches!(
            err,
            RcSpecCertError::CloneBodyMismatch {
                reason: "Apply target changed outside certified specialization set",
                ..
            }
        ),
        "unexpected error: {err:?}"
    );
    Ok(())
}
