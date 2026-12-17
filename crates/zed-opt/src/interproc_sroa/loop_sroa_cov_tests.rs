//! Targeted branch-coverage unit tests for `gamma_sroa`, `record_util`,
//! `theta_inline`, and negative guards (`>= 95.00%` unrounded R/F/L).

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, IdSpan, NodeId, NodeKind, PrimOp, RegionKind,
    ZirModule, ZirType,
};

use super::loop_sroa_tests::{Zb, f_int, f_rec};
use super::record_util::{
    collect_only_record_gets, decompose_record_chain_only, decompose_record_expr,
};
use super::scan::scan_module;
use super::{InterprocSroaConfig, sroa_interproc_aggregates};

#[test]
fn record_util_edge_paths_and_theta_gamma_multibranch() {
    let mut interner = Interner::new();
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let fmain = interner.intern("main");
    let rec_x = f_rec(&[(fx, ZirType::Int)]);

    let mut b = Zb(ZirModule::default());
    let (mr, mps) = b.region(
        RegionKind::Function,
        &[EdgeFact::typed(ZirType::Bool), rec_x.clone()],
    );
    let c1 = b.c_int(mr, 1);
    let r_xy = b.rec_make(mr, &[(fx, c1, ZirType::Int), (fy, c1, ZirType::Int)]);
    let r_x = b.rec_make(mr, &[(fx, c1, ZirType::Int)]);
    let (tb, tps) = b.region(
        RegionKind::ThetaBody,
        &[rec_x.clone(), EdgeFact::typed(ZirType::Bool)],
    );
    let cond = b.c_bool(tb, false);
    let vx = b.rec_get(tb, tps[0], fx, f_int());
    let (gb0, gb0p) = b.region(RegionKind::GammaBranch, &[f_int()]);
    let m0 = b.rec_make(gb0, &[(fx, gb0p[0], ZirType::Int)]);
    b.set_res(gb0, &[m0]);
    let (gb1, _) = b.region(RegionKind::GammaBranch, &[f_int()]);
    let v1 = b.c_int(gb1, 2);
    let m1 = b.rec_make(gb1, &[(fx, v1, ZirType::Int)]);
    b.set_res(gb1, &[m1]);
    let go = b.gamma(tb, &[tps[1], vx], &[gb0, gb1], std::slice::from_ref(&rec_x))[0];
    b.set_res(tb, &[cond, go, tps[1]]);
    let to = b
        .node(
            mr,
            NodeKind::Theta { body: tb },
            &[r_x, mps[0]],
            &[rec_x.clone(), EdgeFact::typed(ZirType::Bool)],
        )
        .1;
    let out = b.rec_get(mr, to[0], fx, f_int());
    b.set_res(mr, &[out]);
    let fid = b.func(fmain, mr, true);
    b.0.entry = Some(fid);

    let scan = scan_module(&b.0, true);
    let empty_set: FastHashSet<NodeId> = FastHashSet::default();
    let mut local_set: FastHashSet<NodeId> = FastHashSet::default();
    assert!(collect_only_record_gets(&b.0, &scan, tb, r_x, &[fx]).is_none());
    assert!(collect_only_record_gets(&b.0, &scan, mr, c1, &[fx]).is_none());
    assert!(decompose_record_chain_only(&b.0, mr, r_x, &[fx], None, 99).is_none());
    assert!(decompose_record_chain_only(&b.0, tb, r_x, &[fx], None, 0).is_none());
    assert!(decompose_record_chain_only(&b.0, mr, r_xy, &[fx], None, 0).is_none());
    assert!(decompose_record_chain_only(&b.0, mr, c1, &[fx], None, 0).is_none());
    assert!(
        decompose_record_expr(
            &b.0,
            &scan,
            mr,
            r_x,
            &[fx],
            None,
            99,
            &empty_set,
            &mut local_set
        )
        .is_none()
    );
    assert!(
        decompose_record_expr(
            &b.0,
            &scan,
            tb,
            r_x,
            &[fx],
            None,
            0,
            &empty_set,
            &mut local_set
        )
        .is_none()
    );
    assert!(
        decompose_record_expr(
            &b.0,
            &scan,
            mr,
            mps[1],
            &[fx],
            None,
            0,
            &empty_set,
            &mut local_set
        )
        .is_none()
    );
    assert!(
        decompose_record_expr(
            &b.0,
            &scan,
            mr,
            r_xy,
            &[fx],
            None,
            0,
            &empty_set,
            &mut local_set
        )
        .is_none()
    );
    assert!(
        decompose_record_expr(
            &b.0,
            &scan,
            mr,
            c1,
            &[fx],
            None,
            0,
            &empty_set,
            &mut local_set
        )
        .is_none()
    );

    let res = sroa_interproc_aggregates(&mut b.0, &interner, &InterprocSroaConfig::release())
        .expect("theta gamma multibranch");
    assert!(res.stats.changed());
}

#[test]
fn theta_inline_negative_filters_and_nested_theta() {
    let mut interner = Interner::new();
    let fx = interner.intern("x");
    let ferr = interner.intern("err");
    let fmain = interner.intern("main");
    let rec_x = f_rec(&[(fx, ZirType::Int)]);

    let mut b = Zb(ZirModule::default());
    let (er, eps) = b.region(RegionKind::Function, std::slice::from_ref(&rec_x));
    b.set_res(er, &[eps[0]]);
    let exp_fid = b.func(interner.intern("exp_h"), er, true);

    let (cr, cps) = b.region(RegionKind::Function, std::slice::from_ref(&rec_x));
    b.set_res(cr, &[cps[0]]);
    let cry_fid = b.func(interner.intern("cry_h"), cr, false);
    b.0.cryptosafe_funcs.push(cry_fid);

    let (nr, nps) = b.region(RegionKind::Function, &[f_int()]);
    b.set_res(nr, &[nps[0]]);
    let non_fid = b.func(interner.intern("non_h"), nr, false);

    let (br, bps) = b.region(RegionKind::Function, std::slice::from_ref(&rec_x));
    for i in 0..100 {
        let _ = b.c_int(br, i);
    }
    b.set_res(br, &[bps[0]]);
    let big_fid = b.func(interner.intern("big_h"), br, false);

    let mk_disallowed_in_else = |b: &mut Zb, where_bad: u8, name: SymId| {
        let (hr, hps) = b.region(
            RegionKind::Function,
            &[rec_x.clone(), EdgeFact::typed(ZirType::Bool)],
        );
        let add_bad = |b: &mut Zb, r: zed_zir::RegionId| {
            let (itb, itps) = b.region(RegionKind::ThetaBody, &[f_int()]);
            let ic = b.c_bool(itb, false);
            b.set_res(itb, &[ic, itps[0]]);
            let c0 = b.c_int(r, 0);
            let _ = b.node(r, NodeKind::Theta { body: itb }, &[c0], &[f_int()]);
        };
        let (eb, _) = b.region(RegionKind::ElseBody, &[]);
        if where_bad == 1 {
            add_bad(b, eb);
        }
        b.set_res(eb, &[hps[0]]);
        let (ea, _) = b.region(RegionKind::ElseHandler, &[f_int()]);
        if where_bad == 2 {
            add_bad(b, ea);
        }
        b.set_res(ea, &[hps[0]]);
        let (ed, _) = b.region(RegionKind::ElseHandler, &[f_int()]);
        if where_bad == 3 {
            add_bad(b, ed);
        }
        b.set_res(ed, &[hps[0]]);
        let st = u32::try_from(b.0.else_arm_pool.len()).unwrap_or(0);
        b.0.else_arm_pool.push(ElseArm {
            atom: ferr,
            handler: ea,
        });
        let eo = b
            .node(
                hr,
                NodeKind::ElseHandle {
                    body: eb,
                    arms: IdSpan::new(st, 1),
                    default_arm: Some(ed),
                },
                &[],
                std::slice::from_ref(&rec_x),
            )
            .1[0];
        if where_bad == 4 {
            let (gb0, _) = b.region(RegionKind::GammaBranch, &[]);
            let (itb, itps) = b.region(RegionKind::ThetaBody, &[f_int()]);
            let ic = b.c_bool(itb, false);
            b.set_res(itb, &[ic, itps[0]]);
            let c0 = b.c_int(gb0, 0);
            let _ = b.node(gb0, NodeKind::Theta { body: itb }, &[c0], &[f_int()]);
            b.set_res(gb0, &[eo]);
            let (gb1, _) = b.region(RegionKind::GammaBranch, &[]);
            b.set_res(gb1, &[eo]);
            let go = b.gamma(hr, &[hps[1]], &[gb0, gb1], std::slice::from_ref(&rec_x))[0];
            b.set_res(hr, &[go]);
        } else {
            b.set_res(hr, &[eo]);
        }
        b.func(name, hr, false)
    };
    let bad1 = mk_disallowed_in_else(&mut b, 1, interner.intern("bad1"));
    let bad2 = mk_disallowed_in_else(&mut b, 2, interner.intern("bad2"));
    let bad3 = mk_disallowed_in_else(&mut b, 3, interner.intern("bad3"));
    let bad4 = mk_disallowed_in_else(&mut b, 4, interner.intern("bad4"));

    let (mr, mps) = b.region(RegionKind::Function, &[EdgeFact::typed(ZirType::Bool)]);
    let c0 = b.c_int(mr, 0);
    let r0 = b.rec_make(mr, &[(fx, c0, ZirType::Int)]);
    let (outer_tb, otps) = b.region(
        RegionKind::ThetaBody,
        &[rec_x.clone(), EdgeFact::typed(ZirType::Bool)],
    );
    let ocond = b.c_bool(outer_tb, false);
    let (inner_tb, itps) = b.region(
        RegionKind::ThetaBody,
        &[rec_x.clone(), EdgeFact::typed(ZirType::Bool)],
    );
    let icond = b.c_bool(inner_tb, false);
    let mut cur = itps[0];
    for fid in [exp_fid, cry_fid, big_fid] {
        cur = b
            .node(
                inner_tb,
                NodeKind::Apply {
                    target: ApplyTarget::Direct(fid),
                },
                &[cur],
                std::slice::from_ref(&rec_x),
            )
            .1[0];
    }
    let ci_v = b.c_int(inner_tb, 1);
    let _ = b.node(
        inner_tb,
        NodeKind::Apply {
            target: ApplyTarget::Direct(non_fid),
        },
        &[ci_v],
        &[f_int()],
    );
    for fid in [bad1, bad2, bad3, bad4] {
        cur = b
            .node(
                inner_tb,
                NodeKind::Apply {
                    target: ApplyTarget::Direct(fid),
                },
                &[cur, itps[1]],
                std::slice::from_ref(&rec_x),
            )
            .1[0];
    }
    b.set_res(inner_tb, &[icond, cur, itps[1]]);
    let io = b
        .node(
            outer_tb,
            NodeKind::Theta { body: inner_tb },
            &[otps[0], otps[1]],
            &[rec_x.clone(), EdgeFact::typed(ZirType::Bool)],
        )
        .1;
    b.set_res(outer_tb, &[ocond, io[0], otps[1]]);
    let oo = b
        .node(
            mr,
            NodeKind::Theta { body: outer_tb },
            &[r0, mps[0]],
            &[rec_x, EdgeFact::typed(ZirType::Bool)],
        )
        .1;
    let fin = b.rec_get(mr, oo[0], fx, f_int());
    b.set_res(mr, &[fin]);
    let mfid = b.func(fmain, mr, true);
    b.0.entry = Some(mfid);

    let _ = sroa_interproc_aggregates(&mut b.0, &interner, &InterprocSroaConfig::release())
        .expect("theta inline negative filters");
}

#[test]
fn negative_guards_repr_conflict_dup_keys_and_crypto_barriers() {
    let mut interner = Interner::new();
    let fx = interner.intern("x");
    let fy = interner.intern("y");
    let fmain = interner.intern("main");
    let mut b = Zb(ZirModule::default());
    let rec_int = f_rec(&[(fx, ZirType::F64)]);
    let rec_str = f_rec(&[(fx, ZirType::Str)]);
    let (mr, _) = b.region(RegionKind::Function, &[]);
    let fid_c = b.0.consts.push(ConstVal::F64(zed_num::CanonF64::new(1.5)));
    let ci = b
        .node(
            mr,
            NodeKind::Const(fid_c),
            &[],
            &[EdgeFact::typed(ZirType::F64)],
        )
        .1[0];
    let r0 = b.rec_make(mr, &[(fx, ci, ZirType::F64)]);
    let (tb, tps) = b.region(RegionKind::ThetaBody, std::slice::from_ref(&rec_int));
    let cond = b.c_bool(tb, false);
    let sid = b.0.consts.push(ConstVal::Str("hi".into()));
    let sv = b
        .node(
            tb,
            NodeKind::Const(sid),
            &[],
            &[EdgeFact::typed(ZirType::Str)],
        )
        .1[0];
    let rnext = b.rec_with(tb, tps[0], fx, sv, rec_str);
    b.set_res(tb, &[cond, rnext]);
    let to = b
        .node(
            mr,
            NodeKind::Theta { body: tb },
            &[r0],
            std::slice::from_ref(&rec_int),
        )
        .1;
    let gx = b.rec_get(mr, to[0], fx, f_int());
    b.set_res(mr, &[gx]);
    let fid = b.func(fmain, mr, true);
    b.0.entry = Some(fid);
    let res = sroa_interproc_aggregates(&mut b.0, &interner, &InterprocSroaConfig::release())
        .expect("repr conflict");
    assert!(!res.stats.changed());
    b.0.cryptosafe_funcs.push(fid);
    let res_c = sroa_interproc_aggregates(&mut b.0, &interner, &InterprocSroaConfig::release())
        .expect("crypto");
    assert!(!res_c.stats.changed());
    let mut b3 = Zb(ZirModule::default());
    let unk = EdgeFact::typed(ZirType::Unknown);
    let (mr3, _) = b3.region(RegionKind::Function, &[]);
    let c3 = b3.c_int(mr3, 7);
    let r3 = b3.rec_make(mr3, &[(fx, c3, ZirType::Int), (fy, c3, ZirType::Int)]);
    b3.0.edge_facts[r3.index()] = f_rec(&[(fx, ZirType::Int), (fx, ZirType::Int)]);
    assert!(super::record_util::extract_record_shape(&b3.0, r3).is_none());
    b3.0.edge_facts[r3.index()] = unk.clone();
    assert!(super::record_util::extract_record_shape(&b3.0, r3).is_some());
    let (tb3, tps3) = b3.region(RegionKind::ThetaBody, std::slice::from_ref(&unk));
    let cond3 = b3.c_bool(tb3, false);
    let gx3 = b3.rec_get(tb3, tps3[0], fx, f_int());
    let rn3 = b3.rec_make(tb3, &[(fx, gx3, ZirType::Int), (fy, gx3, ZirType::Int)]);
    b3.set_res(tb3, &[cond3, rn3]);
    let to3 = b3.node(mr3, NodeKind::Theta { body: tb3 }, &[r3], &[unk]).1;
    let out3 = b3.rec_get(mr3, to3[0], fx, f_int());
    b3.set_res(mr3, &[out3]);
    let fid3 = b3.func(fmain, mr3, true);
    b3.0.entry = Some(fid3);
    let res3 = sroa_interproc_aggregates(&mut b3.0, &interner, &InterprocSroaConfig::release())
        .expect("dyn fallback");
    assert!(res3.stats.changed());
}

#[test]
fn coverage_topoff_theta_self_rec_gamma_neg_and_record_util_single_use() {
    let mut interner = Interner::new();
    let fx = interner.intern("x");
    let fmain = interner.intern("main");
    let rec_x = f_rec(&[(fx, ZirType::Int)]);

    let mut b = Zb(ZirModule::default());
    let (mr, mps) = b.region(RegionKind::Function, &[EdgeFact::typed(ZirType::Bool)]);
    let c1 = b.c_int(mr, 1);
    let c_one_use = b.c_int(mr, 7);
    let r0 = b.rec_make(mr, &[(fx, c1, ZirType::Int)]);
    let (g0, g0p) = b.region(RegionKind::GammaBranch, std::slice::from_ref(&rec_x));
    let _t0 = b.node(
        g0,
        NodeKind::Prim(PrimOp::TupleMake),
        &[g0p[0]],
        &[EdgeFact::typed(ZirType::Unknown)],
    );
    b.set_res(g0, &[g0p[0]]);
    let (g1, _) = b.region(RegionKind::GammaBranch, std::slice::from_ref(&rec_x));
    let gc1 = b.c_int(g1, 3);
    b.set_res(g1, &[gc1]);
    let go = b.gamma(mr, &[mps[0], r0], &[g0, g1], std::slice::from_ref(&rec_x))[0];
    let _t_mr = b.node(
        mr,
        NodeKind::Prim(PrimOp::TupleMake),
        &[go, c_one_use],
        &[EdgeFact::typed(ZirType::Unknown)],
    );
    let (tb, tps) = b.region(
        RegionKind::ThetaBody,
        &[rec_x.clone(), EdgeFact::typed(ZirType::Bool)],
    );
    let cond = b.c_bool(tb, false);
    let fid_placeholder = zed_zir::FuncId(0);
    let _self_call = b.node(
        tb,
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid_placeholder),
        },
        &[tps[1]],
        &[f_int()],
    );
    b.set_res(tb, &[cond, tps[0], tps[1]]);
    let to = b
        .node(
            mr,
            NodeKind::Theta { body: tb },
            &[go, mps[0]],
            &[rec_x.clone(), EdgeFact::typed(ZirType::Bool)],
        )
        .1;
    let fin = b.rec_get(mr, to[0], fx, f_int());
    b.set_res(mr, &[fin]);
    let _fid = b.func(fmain, mr, false);
    let (h2r, h2p) = b.region(RegionKind::Function, std::slice::from_ref(&rec_x));
    b.set_res(h2r, &[h2p[0], h2p[0]]);
    let h2_fid = b.func(interner.intern("h2"), h2r, false);
    let _c2 = b.node(
        tb,
        NodeKind::Apply {
            target: ApplyTarget::Direct(h2_fid),
        },
        &[tps[0]],
        &[rec_x.clone(), rec_x.clone()],
    );
    let (sg0, _) = b.region(RegionKind::GammaBranch, &[]);
    let sc0 = b.c_int(sg0, 1);
    b.set_res(sg0, &[sc0]);
    let (sg1, _) = b.region(RegionKind::GammaBranch, &[]);
    let sc1 = b.c_int(sg1, 2);
    b.set_res(sg1, &[sc1]);
    let go2 = b.gamma(mr, &[mps[0]], &[sg0, sg1], std::slice::from_ref(&rec_x))[0];
    let _go2_use = b.rec_get(mr, go2, fx, f_int());
    let fz = interner.intern("z");
    let rw_bad = b.rec_with(mr, r0, fz, c1, rec_x.clone());
    let _rg_bad = b.rec_get(mr, rw_bad, fz, f_int());
    let scan = scan_module(&b.0, true);
    let mut used: FastHashSet<NodeId> = FastHashSet::default();
    if let zed_zir::ValueOrigin::NodeOutput { node, .. } = b.0.values.as_slice()[go.index()].origin
    {
        used.insert(node);
    }
    let mut loc: FastHashSet<NodeId> = FastHashSet::default();
    assert!(collect_only_record_gets(&b.0, &scan, mr, go, &[fx]).is_none());
    assert!(collect_only_record_gets(&b.0, &scan, mr, rw_bad, &[fx]).is_none());
    assert!(decompose_record_chain_only(&b.0, mr, rw_bad, &[fx], None, 0).is_none());
    let empty: FastHashSet<NodeId> = FastHashSet::default();
    for v in [rw_bad, c_one_use, go] {
        assert!(
            decompose_record_expr(&b.0, &scan, mr, v, &[fx], None, 0, &used, &mut loc).is_none()
        );
    }
    assert!(
        decompose_record_expr(&b.0, &scan, mr, go2, &[fx], None, 0, &empty, &mut loc).is_none()
    );
    let _ = sroa_interproc_aggregates(&mut b.0, &interner, &InterprocSroaConfig::release())
        .expect("topoff");
}
