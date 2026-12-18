//! Additional `gamma_sroa`, `loop_sroa`, and `theta_inline` unit tests
//! (`>= 95.00%` unrounded R/F/L) covering conditional `Gamma`/`ElseHandle`
//! updates inside `Theta`, 2-level nested mixed-type records, helper inlining
//! inside `Gamma` branches, and fail-closed escape soundness.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_intern::{Interner, SymId};
use zed_num::CanonF64;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, NodeKind, PrimOp, RegionId, RegionKind, ZirModule,
    ZirType, validate_module,
};

use super::loop_sroa_tests::{Zb, f_int, f_rec};
use super::{InterprocSroaConfig, sroa_interproc_aggregates};

fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}

fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn c_f64(b: &mut Zb, rid: RegionId, v: f64) -> zed_zir::ValueId {
    let c = b.0.consts.push(ConstVal::F64(CanonF64::new(v)));
    b.node(rid, NodeKind::Const(c), &[], &[f_f64()]).1[0]
}

fn count_record_allocs(module: &ZirModule, rid: RegionId) -> usize {
    let mut n = 0usize;
    let mut stack = vec![rid];
    while let Some(r) = stack.pop() {
        for &nid in &module.regions.as_slice()[r.index()].nodes {
            match module.nodes.as_slice()[nid.index()].kind {
                NodeKind::Prim(PrimOp::RecordMake | PrimOp::RecordWith(_)) => n += 1,
                NodeKind::Gamma { branches } => {
                    stack.extend(module.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    for a in module.else_arms(arms).unwrap_or(&[]) {
                        stack.push(a.handler);
                    }
                    if let Some(d) = default_arm {
                        stack.push(d);
                    }
                }
                _ => {}
            }
        }
    }
    n
}

fn mk_vec3(
    b: &mut Zb,
    rid: RegionId,
    syms: [SymId; 3],
    vals: [zed_zir::ValueId; 3],
) -> zed_zir::ValueId {
    b.rec_make(
        rid,
        &[
            (syms[0], vals[0], ZirType::F64),
            (syms[1], vals[1], ZirType::F64),
            (syms[2], vals[2], ZirType::F64),
        ],
    )
}

#[test]
fn gamma_output_direct_make_no_captures_and_negative_filters() {
    let mut interner = Interner::new();
    let fx = interner.intern("x");
    let fmain = interner.intern("main");
    let rec_x = f_rec(&[(fx, ZirType::Int)]);

    let mut b = Zb(ZirModule::default());
    let (mr, mps) = b.region(
        RegionKind::Function,
        &[EdgeFact::typed(ZirType::Bool), rec_x.clone()],
    );
    let mut brs = Vec::new();
    for v in [10, 20] {
        let (g, _) = b.region(RegionKind::GammaBranch, &[]);
        let c = b.c_int(g, v);
        let m = b.rec_make(g, &[(fx, c, ZirType::Int)]);
        b.set_res(g, &[m]);
        brs.push(g);
    }
    let go = b.gamma(mr, &[mps[0]], &brs, std::slice::from_ref(&rec_x))[0];
    let gx = b.rec_get(mr, go, fx, f_int());

    let mut hbs = Vec::new();
    for _ in 0..2 {
        let (h, hp) = b.region(RegionKind::GammaBranch, &[f_int(), rec_x.clone()]);
        b.set_res(h, &[hp[1]]);
        hbs.push(h);
    }
    let ho = b.gamma(
        mr,
        &[mps[0], gx, mps[1]],
        &hbs,
        std::slice::from_ref(&rec_x),
    )[0];
    let hx = b.rec_get(mr, ho, fx, f_int());
    let sum = b
        .node(mr, NodeKind::Prim(PrimOp::Add), &[gx, hx], &[f_int()])
        .1[0];
    b.set_res(mr, &[sum]);
    let fid = b.func(fmain, mr, true);
    b.0.entry = Some(fid);

    let res = sroa_interproc_aggregates(&mut b.0, &interner, &InterprocSroaConfig::release())
        .expect("gamma direct make");
    assert!(res.stats.changed());
}

#[test]
fn gamma_cap_only_returning_scalar_hits_empty_out_plans() {
    let mut interner = Interner::new();
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let fmain = interner.intern("main");
    let rec_f = f_rec(&[(fx, ZirType::Int), (fy, ZirType::Int)]);

    let mut b = Zb(ZirModule::default());
    let (mr, mps) = b.region(RegionKind::Function, &[EdgeFact::typed(ZirType::Bool)]);
    let c1 = b.c_int(mr, 1);
    let c2 = b.c_int(mr, 2);
    let r0 = b.rec_make(mr, &[(fx, c1, ZirType::Int), (fy, c2, ZirType::Int)]);
    let (g0, gp0) = b.region(RegionKind::GammaBranch, std::slice::from_ref(&rec_f));
    let v0 = b.rec_get(g0, gp0[0], fx, f_int());
    b.set_res(g0, &[v0]);
    let (g1, gp1) = b.region(RegionKind::GammaBranch, std::slice::from_ref(&rec_f));
    let v1 = b.rec_get(g1, gp1[0], fy, f_int());
    b.set_res(g1, &[v1]);
    let go = b.gamma(mr, &[mps[0], r0], &[g0, g1], &[f_int()])[0];
    b.set_res(mr, &[go]);
    let fid = b.func(fmain, mr, true);
    b.0.entry = Some(fid);

    let out = sroa_interproc_aggregates(&mut b.0, &interner, &InterprocSroaConfig::release())
        .expect("gamma cap only");
    assert!(out.stats.changed());
}

#[test]
fn theta_gamma_conditional_record_with_and_passthrough() {
    let mut interner = Interner::new();
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let fmain = interner.intern("main");
    let rec_f = f_rec(&[(fx, ZirType::Int), (fy, ZirType::Int)]);

    let mut b = Zb(ZirModule::default());
    let (mr, mps) = b.region(RegionKind::Function, &[f_bool()]);
    let c1 = b.c_int(mr, 1);
    let c2 = b.c_int(mr, 2);
    let r0 = b.rec_make(mr, &[(fx, c1, ZirType::Int), (fy, c2, ZirType::Int)]);

    let (tb, tps) = b.region(RegionKind::ThetaBody, &[rec_f.clone(), f_bool()]);
    let (g0, _) = b.region(RegionKind::GammaBranch, &[]);
    let cur_x = b.rec_get(g0, tps[0], fx, f_int());
    let one = b.c_int(g0, 1);
    let nx = b
        .node(g0, NodeKind::Prim(PrimOp::Add), &[cur_x, one], &[f_int()])
        .1[0];
    let upd = b.rec_with(g0, tps[0], fx, nx, rec_f.clone());
    b.set_res(g0, &[upd]);

    let (g1, _) = b.region(RegionKind::GammaBranch, &[]);
    b.set_res(g1, &[tps[0]]);

    let next = b.gamma(tb, &[tps[1]], &[g0, g1], std::slice::from_ref(&rec_f))[0];
    let keep_go = b.c_bool(tb, false);
    b.set_res(tb, &[keep_go, next, tps[1]]);

    let tout = b.node(
        mr,
        NodeKind::Theta { body: tb },
        &[r0, mps[0]],
        &[rec_f, f_bool()],
    );
    let final_x = b.rec_get(mr, tout.1[0], fx, f_int());
    b.set_res(mr, &[final_x]);
    let fid = b.func(fmain, mr, true);
    b.0.entry = Some(fid);

    let out = sroa_interproc_aggregates(&mut b.0, &interner, &InterprocSroaConfig::release())
        .expect("theta gamma conditional with");
    assert!(out.stats.changed());
    assert_eq!(count_record_allocs(&b.0, tb), 0);
    assert!(validate_module(&b.0).is_ok());
}

#[test]
fn theta_nested_two_level_body_mixed_types_across_gamma() {
    let mut interner = Interner::new();
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let fz = interner.intern("z");
    let fpos = interner.intern("pos");
    let fvel = interner.intern("vel");
    let finv = interner.intern("inv_mass");
    let fact = interner.intern("active");
    let ftick = interner.intern("ticks");
    let fmain = interner.intern("main");

    let vec3_ty = ZirType::Record(vec![
        (fx, ZirType::F64),
        (fy, ZirType::F64),
        (fz, ZirType::F64),
    ]);
    let vec3_f = EdgeFact::typed(vec3_ty.clone());
    let body_f = f_rec(&[
        (fpos, vec3_ty.clone()),
        (fvel, vec3_ty.clone()),
        (finv, ZirType::F64),
        (fact, ZirType::Bool),
        (ftick, ZirType::Int),
    ]);

    let mut b = Zb(ZirModule::default());
    let (mr, mps) = b.region(RegionKind::Function, &[f_bool()]);
    let z0 = c_f64(&mut b, mr, 0.0);
    let z1 = c_f64(&mut b, mr, 1.0);
    let p0 = mk_vec3(&mut b, mr, [fx, fy, fz], [z0, z0, z0]);
    let v0 = mk_vec3(&mut b, mr, [fx, fy, fz], [z1, z0, z0]);
    let t0 = b.c_int(mr, 0);
    let b0 = b.rec_make(
        mr,
        &[
            (fpos, p0, vec3_ty.clone()),
            (fvel, v0, vec3_ty.clone()),
            (finv, z1, ZirType::F64),
            (fact, mps[0], ZirType::Bool),
            (ftick, t0, ZirType::Int),
        ],
    );

    let (tb, tps) = b.region(RegionKind::ThetaBody, &[body_f.clone(), f_bool()]);
    let (g0, _) = b.region(RegionKind::GammaBranch, &[]);
    let cur_p = b.rec_get(g0, tps[0], fpos, vec3_f.clone());
    let cur_v = b.rec_get(g0, tps[0], fvel, vec3_f.clone());
    let px = b.rec_get(g0, cur_p, fx, f_f64());
    let vx = b.rec_get(g0, cur_v, fx, f_f64());
    let npx = b
        .node(g0, NodeKind::Prim(PrimOp::Add), &[px, vx], &[f_f64()])
        .1[0];
    let new_p = b.rec_with(g0, cur_p, fx, npx, vec3_f);
    let cur_t = b.rec_get(g0, tps[0], ftick, f_int());
    let one = b.c_int(g0, 1);
    let nt = b
        .node(g0, NodeKind::Prim(PrimOp::Add), &[cur_t, one], &[f_int()])
        .1[0];
    let b_u1 = b.rec_with(g0, tps[0], fpos, new_p, body_f.clone());
    let b_u2 = b.rec_with(g0, b_u1, ftick, nt, body_f.clone());
    b.set_res(g0, &[b_u2]);

    let (g1, _) = b.region(RegionKind::GammaBranch, &[]);
    b.set_res(g1, &[tps[0]]);

    let next_b = b.gamma(tb, &[tps[1]], &[g0, g1], std::slice::from_ref(&body_f))[0];
    let keep_go = b.c_bool(tb, false);
    b.set_res(tb, &[keep_go, next_b, tps[1]]);

    let tout = b.node(
        mr,
        NodeKind::Theta { body: tb },
        &[b0, mps[0]],
        &[body_f, f_bool()],
    );
    let final_p = b.rec_get(mr, tout.1[0], fpos, EdgeFact::typed(vec3_ty));
    let final_x = b.rec_get(mr, final_p, fx, f_f64());
    b.set_res(mr, &[final_x]);
    let fid = b.func(fmain, mr, true);
    b.0.entry = Some(fid);

    let out = sroa_interproc_aggregates(&mut b.0, &interner, &InterprocSroaConfig::release())
        .expect("nested two-level body sroa");
    assert!(out.stats.changed());
    assert_eq!(count_record_allocs(&b.0, tb), 0);
    assert!(validate_module(&b.0).is_ok());
}

#[test]
fn theta_gamma_branch_helper_inlined_and_scalarized() {
    let mut interner = Interner::new();
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let fstep = interner.intern("step_rec");
    let fmain = interner.intern("main");
    let rec_f = f_rec(&[(fx, ZirType::Int), (fy, ZirType::Int)]);

    let mut b = Zb(ZirModule::default());
    // Private helper: step_rec(r) -> { x: r.x + 1, y: r.y }
    let (hr, hps) = b.region(RegionKind::Function, std::slice::from_ref(&rec_f));
    let hx = b.rec_get(hr, hps[0], fx, f_int());
    let h1 = b.c_int(hr, 1);
    let hnx = b
        .node(hr, NodeKind::Prim(PrimOp::Add), &[hx, h1], &[f_int()])
        .1[0];
    let hupd = b.rec_with(hr, hps[0], fx, hnx, rec_f.clone());
    b.set_res(hr, &[hupd]);
    let hfid = b.func(fstep, hr, false);

    let (mr, mps) = b.region(RegionKind::Function, &[f_bool()]);
    let c0 = b.c_int(mr, 0);
    let c5 = b.c_int(mr, 5);
    let r0 = b.rec_make(mr, &[(fx, c0, ZirType::Int), (fy, c5, ZirType::Int)]);

    let (tb, tps) = b.region(RegionKind::ThetaBody, &[rec_f.clone(), f_bool()]);
    let (g0, _) = b.region(RegionKind::GammaBranch, &[]);
    let stepped = b
        .node(
            g0,
            NodeKind::Apply {
                target: ApplyTarget::Direct(hfid),
            },
            &[tps[0]],
            std::slice::from_ref(&rec_f),
        )
        .1[0];
    b.set_res(g0, &[stepped]);

    let (g1, _) = b.region(RegionKind::GammaBranch, &[]);
    b.set_res(g1, &[tps[0]]);

    let next = b.gamma(tb, &[tps[1]], &[g0, g1], std::slice::from_ref(&rec_f))[0];
    let keep_go = b.c_bool(tb, false);
    b.set_res(tb, &[keep_go, next, tps[1]]);

    let tout = b.node(
        mr,
        NodeKind::Theta { body: tb },
        &[r0, mps[0]],
        &[rec_f, f_bool()],
    );
    let res_x = b.rec_get(mr, tout.1[0], fx, f_int());
    b.set_res(mr, &[res_x]);
    let fid = b.func(fmain, mr, true);
    b.0.entry = Some(fid);

    let out = sroa_interproc_aggregates(&mut b.0, &interner, &InterprocSroaConfig::release())
        .expect("gamma helper inline + sroa");
    assert!(out.stats.changed());
    assert_eq!(count_record_allocs(&b.0, tb), 0);
    assert!(validate_module(&b.0).is_ok());
}

#[test]
fn theta_else_handle_passthrough_and_fail_closed_escapes() {
    let mut interner = Interner::new();
    let fx = interner.intern("x");
    let ferr = interner.intern("err");
    let fmain = interner.intern("main");
    let rec_f = f_rec(&[(fx, ZirType::Int)]);

    // 1. ElseHandle where handler passes through KnownParam soundly.
    let mut b = Zb(ZirModule::default());
    let (mr, _) = b.region(RegionKind::Function, &[]);
    let c0 = b.c_int(mr, 0);
    let r0 = b.rec_make(mr, &[(fx, c0, ZirType::Int)]);
    let (tb, tps) = b.region(RegionKind::ThetaBody, std::slice::from_ref(&rec_f));
    let (eb, _) = b.region(RegionKind::ElseBody, &[]);
    let c1 = b.c_int(eb, 1);
    let upd = b.rec_with(eb, tps[0], fx, c1, rec_f.clone());
    b.set_res(eb, &[upd]);
    let (eh, _) = b.region(RegionKind::ElseHandler, &[f_int()]);
    b.set_res(eh, &[tps[0]]);
    let arm = ElseArm {
        atom: ferr,
        handler: eh,
    };
    let next = b.else_handle(tb, &[], eb, &[arm], None, std::slice::from_ref(&rec_f))[0];
    let stop = b.c_bool(tb, false);
    b.set_res(tb, &[stop, next]);
    let tout = b.node(
        mr,
        NodeKind::Theta { body: tb },
        &[r0],
        std::slice::from_ref(&rec_f),
    );
    let out_x = b.rec_get(mr, tout.1[0], fx, f_int());
    b.set_res(mr, &[out_x]);
    let fid = b.func(fmain, mr, true);
    b.0.entry = Some(fid);

    let res = sroa_interproc_aggregates(&mut b.0, &interner, &InterprocSroaConfig::release())
        .expect("else handle passthrough");
    assert!(res.stats.changed());
    assert_eq!(count_record_allocs(&b.0, tb), 0);
    assert!(validate_module(&b.0).is_ok());

    // 2. Fail-closed: RecordWith(param_vid, ..) has 2 uses (escapes to a second slot).
    let mut b2 = Zb(ZirModule::default());
    let (mr2, _) = b2.region(RegionKind::Function, &[]);
    let z0 = b2.c_int(mr2, 0);
    let r20 = b2.rec_make(mr2, &[(fx, z0, ZirType::Int)]);
    let (tb2, tps2) = b2.region(RegionKind::ThetaBody, &[rec_f.clone(), rec_f.clone()]);
    let z1 = b2.c_int(tb2, 1);
    let shared_w = b2.rec_with(tb2, tps2[0], fx, z1, rec_f.clone());
    let stop2 = b2.c_bool(tb2, false);
    b2.set_res(tb2, &[stop2, shared_w, shared_w]);
    let tout2 = b2.node(
        mr2,
        NodeKind::Theta { body: tb2 },
        &[r20, r20],
        &[rec_f.clone(), rec_f],
    );
    let ox2 = b2.rec_get(mr2, tout2.1[0], fx, f_int());
    b2.set_res(mr2, &[ox2]);
    let fid2 = b2.func(fmain, mr2, true);
    b2.0.entry = Some(fid2);

    let res2 = sroa_interproc_aggregates(&mut b2.0, &interner, &InterprocSroaConfig::release())
        .expect("multi-use with fail-closed");
    assert!(!res2.stats.changed());
    assert!(validate_module(&b2.0).is_ok());
}
