//! Additional `gamma_sroa` coverage unit tests (`>= 95.00%` unrounded R/F/L).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_zir::{EdgeFact, NodeKind, PrimOp, RegionKind, ZirModule, ZirType};

use super::loop_sroa_tests::{Zb, f_int, f_rec};
use super::{InterprocSroaConfig, sroa_interproc_aggregates};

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
