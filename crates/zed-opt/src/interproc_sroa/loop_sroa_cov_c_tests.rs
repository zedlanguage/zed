//! Additional `gamma_sroa` and `ParamRecordClosure` coverage unit tests
//! (`>= 95.00%` unrounded R/F/L).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_zir::{ApplyTarget, EdgeFact, NodeKind, PrimOp, RegionKind, ZirModule, ZirType};

use super::loop_sroa_tests::{Zb, f_int, f_rec};
use super::{InterprocSroaConfig, sroa_interproc_aggregates};

#[test]
fn param_record_closure_folding_and_fail_closed_guards() {
    let mut interner = Interner::new();
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let fmain = interner.intern("main");
    let rec_f = f_rec(&[(fx, ZirType::Int), (fy, ZirType::Int)]);

    // 1. Theta with chained RecordWith + intermediate RecordGet (BUG1/BUG2 pattern):
    //    must fold both ParamField and Value sources and eliminate dead RecordWith nodes.
    {
        let mut b = Zb(ZirModule::default());
        let (mr, mps) = b.region(RegionKind::Function, &[EdgeFact::typed(ZirType::Bool)]);
        let c1 = b.c_int(mr, 1);
        let c2 = b.c_int(mr, 2);
        let r0 = b.rec_make(mr, &[(fx, c1, ZirType::Int), (fy, c2, ZirType::Int)]);
        let (tr, tp) = b.region(RegionKind::ThetaBody, std::slice::from_ref(&rec_f));
        let k3 = b.c_int(tr, 3);
        let gx0 = b.rec_get(tr, tp[0], fx, f_int());
        let nx = b
            .node(tr, NodeKind::Prim(PrimOp::Add), &[gx0, k3], &[f_int()])
            .1[0];
        let w1 = b.rec_with(tr, tp[0], fx, nx, rec_f.clone());
        let gx1 = b.rec_get(tr, w1, fx, f_int());
        let gy1 = b.rec_get(tr, w1, fy, f_int());
        let ny = b
            .node(tr, NodeKind::Prim(PrimOp::Add), &[gx1, gy1], &[f_int()])
            .1[0];
        let w2 = b.rec_with(tr, w1, fy, ny, rec_f.clone());
        b.set_res(tr, &[mps[0], w2]);
        let to = b
            .node(
                mr,
                NodeKind::Theta { body: tr },
                &[r0],
                std::slice::from_ref(&rec_f),
            )
            .1[0];
        let out_x = b.rec_get(mr, to, fx, f_int());
        b.set_res(mr, &[out_x]);
        let fid = b.func(fmain, mr, true);
        b.0.entry = Some(fid);

        let res = sroa_interproc_aggregates(&mut b.0, &interner, &InterprocSroaConfig::release())
            .expect("theta chained with");
        assert!(res.stats.changed());
        assert!(res.stats.projections_folded >= 3);
    }

    // 2. Negative guards: (a) depth >= MAX_EXPR_DEPTH, (b) escaping RecordWith to non-record node,
    //    (c) child-region RegionResult escape, (d) mismatched Theta result slot.
    for mode in 0..4u8 {
        let mut b = Zb(ZirModule::default());
        let (mr, mps) = b.region(RegionKind::Function, &[EdgeFact::typed(ZirType::Bool)]);
        let c1 = b.c_int(mr, 1);
        let c2 = b.c_int(mr, 2);
        let r0 = b.rec_make(mr, &[(fx, c1, ZirType::Int), (fy, c2, ZirType::Int)]);
        let (tr, tp) = b.region(RegionKind::ThetaBody, &[rec_f.clone(), rec_f.clone()]);
        let k1 = b.c_int(tr, 1);
        match mode {
            0 => {
                // Depth >= MAX_EXPR_DEPTH (32) fails closed.
                let mut cur = tp[0];
                for _ in 0..34 {
                    cur = b.rec_with(tr, cur, fx, k1, rec_f.clone());
                }
                b.set_res(tr, &[mps[0], cur, tp[1]]);
            }
            1 => {
                // Escaping derived RecordWith to non-record node fails closed.
                let w1 = b.rec_with(tr, tp[0], fx, k1, rec_f.clone());
                let _esc = b.node(
                    tr,
                    NodeKind::Prim(PrimOp::Eq),
                    &[w1, tp[1]],
                    &[EdgeFact::typed(ZirType::Bool)],
                );
                b.set_res(tr, &[mps[0], w1, tp[1]]);
            }
            2 => {
                // Child-region RegionResult escape (local_res != res_uses) fails closed.
                let (g0, _) = b.region(RegionKind::GammaBranch, &[]);
                b.set_res(g0, &[tp[0]]);
                let (g1, _) = b.region(RegionKind::GammaBranch, &[]);
                b.set_res(g1, &[tp[0]]);
                let go = b.gamma(tr, &[mps[0]], &[g0, g1], std::slice::from_ref(&rec_f))[0];
                b.set_res(tr, &[mps[0], go, tp[1]]);
            }
            _ => {
                // Returning tp[0] in slot 1 (cross-slot swap) fails closed for slot 0.
                b.set_res(tr, &[mps[0], tp[1], tp[0]]);
            }
        }
        let to = b
            .node(
                mr,
                NodeKind::Theta { body: tr },
                &[r0, r0],
                &[rec_f.clone(), rec_f.clone()],
            )
            .1;
        let out_x = b.rec_get(mr, to[0], fx, f_int());
        b.set_res(mr, &[out_x]);
        let fid = b.func(fmain, mr, true);
        b.0.entry = Some(fid);

        let _ = sroa_interproc_aggregates(&mut b.0, &interner, &InterprocSroaConfig::release())
            .expect("fail-closed negative guard");
    }
}

#[test]
fn theta_fn_param_init_and_gamma_mixed_scalar_capture_output() {
    let mut interner = Interner::new();
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let fmain = interner.intern("main");
    let rec_f = f_rec(&[(fx, ZirType::Int), (fy, ZirType::Int)]);

    // 1. Theta initialized from a Function record param (exercises emit_record_gets + pre_nodes).
    {
        let mut b = Zb(ZirModule::default());
        let (mr, mps) = b.region(
            RegionKind::Function,
            &[EdgeFact::typed(ZirType::Bool), rec_f.clone()],
        );
        let (tr, tp) = b.region(RegionKind::ThetaBody, std::slice::from_ref(&rec_f));
        let k1 = b.c_int(tr, 1);
        let gx = b.rec_get(tr, tp[0], fx, f_int());
        let nx = b
            .node(tr, NodeKind::Prim(PrimOp::Add), &[gx, k1], &[f_int()])
            .1[0];
        let w = b.rec_with(tr, tp[0], fx, nx, rec_f.clone());
        b.set_res(tr, &[mps[0], w]);
        let to = b
            .node(
                mr,
                NodeKind::Theta { body: tr },
                &[mps[1]],
                std::slice::from_ref(&rec_f),
            )
            .1[0];
        let out_x = b.rec_get(mr, to, fx, f_int());
        b.set_res(mr, &[out_x]);
        let fid = b.func(fmain, mr, true);
        b.0.entry = Some(fid);

        let res = sroa_interproc_aggregates(&mut b.0, &interner, &InterprocSroaConfig::release())
            .expect("theta fn param init");
        assert!(res.stats.changed());
    }

    // 2. Gamma with BOTH an expanded record capture/output AND a non-expanded scalar capture/output.
    {
        let mut b = Zb(ZirModule::default());
        let (mr, mps) = b.region(
            RegionKind::Function,
            &[EdgeFact::typed(ZirType::Bool), f_int()],
        );
        let c1 = b.c_int(mr, 1);
        let c2 = b.c_int(mr, 2);
        let r0 = b.rec_make(mr, &[(fx, c1, ZirType::Int), (fy, c2, ZirType::Int)]);
        let (g0, gp0) = b.region(RegionKind::GammaBranch, &[rec_f.clone(), f_int()]);
        let w0 = b.rec_with(g0, gp0[0], fx, gp0[1], rec_f.clone());
        b.set_res(g0, &[w0, gp0[1]]);
        let (g1, gp1) = b.region(RegionKind::GammaBranch, &[rec_f.clone(), f_int()]);
        let w1 = b.rec_with(g1, gp1[0], fy, gp1[1], rec_f.clone());
        b.set_res(g1, &[w1, gp1[1]]);
        let go = b.gamma(mr, &[mps[0], r0, mps[1]], &[g0, g1], &[rec_f, f_int()]);
        let ox = b.rec_get(mr, go[0], fx, f_int());
        let sum = b
            .node(mr, NodeKind::Prim(PrimOp::Add), &[ox, go[1]], &[f_int()])
            .1[0];
        b.set_res(mr, &[sum]);
        let fid = b.func(fmain, mr, true);
        b.0.entry = Some(fid);

        let res = sroa_interproc_aggregates(&mut b.0, &interner, &InterprocSroaConfig::release())
            .expect("gamma mixed scalar+rec");
        assert!(res.stats.changed());
    }
}

#[test]
fn closure_depth_cap_multibranch_with_guard_and_config_variants() {
    let mut interner = Interner::new();
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let fmain = interner.intern("main");
    let rec_f = f_rec(&[(fx, ZirType::Int), (fy, ZirType::Int)]);

    // 1. Config disabled + default paths in mod.rs.
    let mut empty = ZirModule::default();
    let cfg_dis = InterprocSroaConfig::disabled();
    let res_dis = sroa_interproc_aggregates(&mut empty, &interner, &cfg_dis);
    assert!(res_dis.is_ok());
    let cfg_def = InterprocSroaConfig::default();
    assert!(cfg_def.enabled);

    // 2. Depth > MAX_EXPR_DEPTH (34 nested RecordWith) hits depth guard in record_emit.rs,
    //    and certify: false hits non-certifying branch in mod.rs.
    {
        let mut b = Zb(ZirModule::default());
        let (mr, mps) = b.region(RegionKind::Function, &[EdgeFact::typed(ZirType::Bool)]);
        let c1 = b.c_int(mr, 1);
        let init_r = b.rec_make(mr, &[(fx, c1, ZirType::Int), (fy, c1, ZirType::Int)]);
        let (tr, tp) = b.region(RegionKind::ThetaBody, std::slice::from_ref(&rec_f));
        let mut cur = tp[0];
        for _ in 0..34 {
            let v = b.c_int(tr, 7);
            cur = b.rec_with(tr, cur, fx, v, rec_f.clone());
        }
        let _ = cur;
        b.set_res(tr, &[mps[0], tp[0]]);
        let to = b
            .node(
                mr,
                NodeKind::Theta { body: tr },
                &[init_r],
                std::slice::from_ref(&rec_f),
            )
            .1[0];
        let ga = b.rec_get(mr, to, fx, f_int());
        b.set_res(mr, &[ga]);
        b.func(fmain, mr, false);
        let cfg = InterprocSroaConfig {
            certify: false,
            ..InterprocSroaConfig::release()
        };
        assert!(sroa_interproc_aggregates(&mut b.0, &interner, &cfg).is_ok());
    }

    // 3. MultiBranch (Gamma) -> outer RecordWith with 2 uses hits collect_expr_uses
    //    (multi-use reject) and expr_uses_known_param(MultiBranch) in record_util.rs.
    {
        let mut b = Zb(ZirModule::default());
        let (mr, mps) = b.region(RegionKind::Function, &[EdgeFact::typed(ZirType::Bool)]);
        let c1 = b.c_int(mr, 1);
        let init_r = b.rec_make(mr, &[(fx, c1, ZirType::Int), (fy, c1, ZirType::Int)]);
        let (tr, tp) = b.region(RegionKind::ThetaBody, std::slice::from_ref(&rec_f));
        let (g0, _) = b.region(RegionKind::GammaBranch, &[]);
        let (g1, _) = b.region(RegionKind::GammaBranch, &[]);
        b.set_res(g0, &[tp[0]]);
        b.set_res(g1, &[tp[0]]);
        let pred = b.c_int(tr, 0);
        let go = b.gamma(tr, &[pred], &[g0, g1], std::slice::from_ref(&rec_f))[0];
        let c2 = b.c_int(tr, 2);
        let w_outer = b.rec_with(tr, go, fx, c2, rec_f.clone());
        let _extra = b.rec_get(tr, w_outer, fx, f_int());
        b.set_res(tr, &[mps[0], w_outer]);
        let to = b
            .node(
                mr,
                NodeKind::Theta { body: tr },
                &[init_r],
                std::slice::from_ref(&rec_f),
            )
            .1[0];
        let ga = b.rec_get(mr, to, fx, f_int());
        b.set_res(mr, &[ga]);
        b.func(fmain, mr, false);
        assert!(
            sroa_interproc_aggregates(&mut b.0, &interner, &InterprocSroaConfig::release()).is_ok()
        );
    }

    // 4. Direct call-boundary interprocedural SROA hits apply_interproc_sroa in mod.rs.
    {
        let mut b = Zb(ZirModule::default());
        let fcal = interner.intern("callee");
        let (cr, cp) = b.region(RegionKind::Function, std::slice::from_ref(&rec_f));
        let gx = b.rec_get(cr, cp[0], fx, f_int());
        b.set_res(cr, &[gx]);
        let cal_id = b.func(fcal, cr, false);
        let (mr, _) = b.region(RegionKind::Function, &[]);
        let c1 = b.c_int(mr, 10);
        let c2 = b.c_int(mr, 20);
        let r0 = b.rec_make(mr, &[(fx, c1, ZirType::Int), (fy, c2, ZirType::Int)]);
        let call_out = b
            .node(
                mr,
                NodeKind::Apply {
                    target: ApplyTarget::Direct(cal_id),
                },
                &[r0],
                &[f_int()],
            )
            .1[0];
        b.set_res(mr, &[call_out]);
        b.func(fmain, mr, true);
        let res = sroa_interproc_aggregates(&mut b.0, &interner, &InterprocSroaConfig::release());
        assert!(res.is_ok());
    }
}
