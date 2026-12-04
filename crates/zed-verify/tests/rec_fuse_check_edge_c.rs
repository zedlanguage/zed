//! Comprehensive TRMC, ThetaStreamToFold, ReindexMapFold precondition rejection,
//! cross-region order, and replay-mismatch tests for `zed-verify::rec_fuse_check`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    ContainerFuseSubKind, RecFuseCert, RecFuseCheckError, RecFuseKind, RecFuseStep, RecFuseWitness,
    compute_rec_fuse_cert_digest, verify_rec_fuse_cert, verify_rec_fuse_step,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeId,
    ParamSpec, PrimOp, RegionKind, ReindexEmitSpec, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn zdig() -> Digest {
    Digest::from_bytes([0u8; 32])
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unk() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn f_fn_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    })
}

#[test]
fn precond_trmc_stream_reindex_and_after_digest_rejections() -> TestRes {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let main_sym = interner.intern("main");

    // 1. TRMC linearity, nil-dispatch, cons-unpack, and direct-call rejections.
    {
        let mut b = ModuleBuilder::new();
        let (f_ok, okr, okp) = b.begin_function(
            interner.intern("ok_trmc"),
            &[ParamSpec::new(f_unk())],
            false,
            sp(),
        )?;
        let (_, okis) = b.emit_prim(okr, PrimOp::AtomIs(nil), &[okp[0]], f_bool(), sp())?;
        let (orr, orp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, ohd) = b.emit_prim(orr, PrimOp::TupleGet(0), &[orp[0]], f_int(), sp())?;
        let (_, otl) = b.emit_prim(orr, PrimOp::TupleGet(1), &[orp[0]], f_unk(), sp())?;
        let (_, orc) = b.emit_apply(orr, ApplyTarget::Direct(f_ok), &[otl], &[f_unk()], sp())?;
        let (_, ocs) = b.emit_prim(orr, PrimOp::TupleMake, &[ohd, orc[0]], f_unk(), sp())?;
        b.set_region_results(orr, &[ocs])?;
        let (orb, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, onv) = b.emit_const(orb, ConstVal::Atom(nil), f_unk(), sp())?;
        b.set_region_results(orb, &[onv])?;
        let (_, og) = b.emit_gamma(okr, okis, &[okp[0]], &[orr, orb], &[f_unk()], sp())?;
        b.set_region_results(okr, &[og[0]])?;

        let mut bad_trmcs = Vec::new();
        let (f0, r0, p0) = b.begin_function(
            interner.intern("t0"),
            &[ParamSpec::new(f_unk())],
            false,
            sp(),
        )?;
        b.set_region_results(r0, &[p0[0]])?;
        bad_trmcs.push(f0);

        let (f1, r1, p1) = b.begin_function(
            interner.intern("t1"),
            &[ParamSpec::new(f_unk())],
            false,
            sp(),
        )?;
        let (_, c1) = b.emit_const(r1, ConstVal::Atom(nil), f_unk(), sp())?;
        let (_, t1) = b.emit_prim(r1, PrimOp::TupleMake, &[p1[0], c1], f_unk(), sp())?;
        b.set_region_results(r1, &[t1])?;
        bad_trmcs.push(f1);

        let (f2, r2, p2) = b.begin_function(
            interner.intern("t2"),
            &[ParamSpec::new(f_unk())],
            false,
            sp(),
        )?;
        let (_, pre) = b.emit_apply(r2, ApplyTarget::Direct(f2), &[p2[0]], &[f_unk()], sp())?;
        let (_, is2) = b.emit_prim(r2, PrimOp::AtomIs(nil), &[pre[0]], f_bool(), sp())?;
        let (b20, p20) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, rc2) = b.emit_apply(b20, ApplyTarget::Direct(f2), &[p20[0]], &[f_unk()], sp())?;
        let (_, cs2) = b.emit_prim(b20, PrimOp::TupleMake, &[p20[0], rc2[0]], f_unk(), sp())?;
        b.set_region_results(b20, &[cs2])?;
        let (b21, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, n2) = b.emit_const(b21, ConstVal::Atom(nil), f_unk(), sp())?;
        b.set_region_results(b21, &[n2])?;
        let (_, g2) = b.emit_gamma(r2, is2, &[pre[0]], &[b20, b21], &[f_unk()], sp())?;
        b.set_region_results(r2, &[g2[0]])?;
        bad_trmcs.push(f2);

        let (f3, r3, p3) = b.begin_function(
            interner.intern("t3"),
            &[ParamSpec::new(f_unk())],
            false,
            sp(),
        )?;
        let (_, is3) = b.emit_prim(r3, PrimOp::AtomIs(nil), &[p3[0]], f_bool(), sp())?;
        let (b30, p30) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, rc30) = b.emit_apply(b30, ApplyTarget::Direct(f3), &[p30[0]], &[f_unk()], sp())?;
        b.set_region_results(b30, &[rc30[0]])?;
        let (b31, p31) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, rc31) = b.emit_apply(b31, ApplyTarget::Direct(f3), &[p31[0]], &[f_unk()], sp())?;
        b.set_region_results(b31, &[rc31[0]])?;
        let (_, g3) = b.emit_gamma(r3, is3, &[p3[0]], &[b30, b31], &[f_unk()], sp())?;
        b.set_region_results(r3, &[g3[0]])?;
        bad_trmcs.push(f3);

        for mode in 4u8..13 {
            let (fid, rid, ps) = b.begin_function(
                interner.intern(&format!("t{mode}")),
                &[
                    ParamSpec::new(f_unk()),
                    ParamSpec::new(f_bool()),
                    ParamSpec::new(f_int()),
                ],
                false,
                sp(),
            )?;
            let pred = match mode {
                9 => ps[1],
                10 => {
                    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
                    b.emit_prim(rid, PrimOp::Gt, &[ps[2], z], f_bool(), sp())?.1
                }
                _ => {
                    b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?
                        .1
                }
            };
            let sp3 = [
                ParamSpec::new(f_unk()),
                ParamSpec::new(f_bool()),
                ParamSpec::new(f_int()),
            ];
            let (rr, rp) = b.create_region(RegionKind::GammaBranch, &sp3)?;
            let rv = match mode {
                4 => {
                    let (_, a) =
                        b.emit_apply(rr, ApplyTarget::Direct(fid), &rp, &[f_unk()], sp())?;
                    let (_, c) = b.emit_apply(
                        rr,
                        ApplyTarget::Direct(fid),
                        &[a[0], rp[1], rp[2]],
                        &[f_unk()],
                        sp(),
                    )?;
                    b.emit_prim(rr, PrimOp::TupleMake, &[rp[2], c[0]], f_unk(), sp())?
                        .1
                }
                5 => {
                    let (ib0, ip0) = b.create_region(RegionKind::GammaBranch, &sp3)?;
                    let (_, rc) =
                        b.emit_apply(ib0, ApplyTarget::Direct(fid), &ip0, &[f_unk()], sp())?;
                    b.set_region_results(ib0, &[rc[0]])?;
                    let (ib1, ip1) = b.create_region(RegionKind::GammaBranch, &sp3)?;
                    b.set_region_results(ib1, &[ip1[0]])?;
                    b.emit_gamma(rr, rp[1], &rp, &[ib0, ib1], &[f_unk()], sp())?
                        .1[0]
                }
                11 => {
                    let (_, x2) = b.emit_prim(rr, PrimOp::TupleGet(2), &[rp[0]], f_unk(), sp())?;
                    let (_, rc) = b.emit_apply(
                        rr,
                        ApplyTarget::Direct(fid),
                        &[x2, rp[1], rp[2]],
                        &[f_unk()],
                        sp(),
                    )?;
                    b.emit_prim(rr, PrimOp::TupleMake, &[rp[2], rc[0]], f_unk(), sp())?
                        .1
                }
                12 => {
                    let (_, hd) = b.emit_prim(rr, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
                    let (_, rc) = b.emit_apply(
                        rr,
                        ApplyTarget::Direct(fid),
                        &[rp[0], rp[1], rp[2]],
                        &[f_unk()],
                        sp(),
                    )?;
                    b.emit_prim(rr, PrimOp::TupleMake, &[hd, rc[0]], f_unk(), sp())?
                        .1
                }
                _ => {
                    let (_, hd) = b.emit_prim(rr, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
                    let (_, tl) = b.emit_prim(rr, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
                    let (_, rc) = b.emit_apply(
                        rr,
                        ApplyTarget::Direct(fid),
                        &[tl, rp[1], rp[2]],
                        &[f_unk()],
                        sp(),
                    )?;
                    b.emit_prim(rr, PrimOp::TupleMake, &[hd, rc[0]], f_unk(), sp())?
                        .1
                }
            };
            b.set_region_results(rr, &[rv])?;
            let (rb, bp) = b.create_region(RegionKind::GammaBranch, &sp3)?;
            let bv = match mode {
                6 => {
                    b.emit_const(rb, ConstVal::Int(Int::zero()), f_unk(), sp())?
                        .1
                }
                7 => {
                    b.emit_prim(rb, PrimOp::Add, &[bp[2], bp[2]], f_unk(), sp())?
                        .1
                }
                8 => bp[0],
                _ => b.emit_const(rb, ConstVal::Atom(nil), f_unk(), sp())?.1,
            };
            b.set_region_results(rb, &[bv])?;
            let (_, g) = b.emit_gamma(rid, pred, &ps, &[rr, rb], &[f_unk()], sp())?;
            b.set_region_results(rid, &[g[0]])?;
            bad_trmcs.push(fid);
        }

        let (ef, er, ep) = b.begin_function(
            main_sym,
            &[
                ParamSpec::new(f_unk()),
                ParamSpec::new(f_bool()),
                ParamSpec::new(f_int()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(ef);
        let mut calls = Vec::new();
        let mut last = ep[0];
        for (idx, &bf) in bad_trmcs.iter().enumerate() {
            let (s1n, s1o) =
                b.emit_apply(er, ApplyTarget::Direct(f_ok), &[ep[0]], &[f_unk()], sp())?;
            let args = if idx < 4 {
                vec![s1o[0]]
            } else {
                vec![s1o[0], ep[1], ep[2]]
            };
            let (s2n, s2o) = b.emit_apply(er, ApplyTarget::Direct(bf), &args, &[f_unk()], sp())?;
            calls.push((bf, s1n, s2n, s1o[0]));
            last = b
                .emit_prim(er, PrimOp::TupleMake, &[last, s2o[0]], f_unk(), sp())?
                .1;
        }
        b.set_region_results(er, &[last])?;
        let m = b.finish();
        let d = alpha_hash_module(&m, &interner)?;

        let bad_pair = RecFuseStep {
            kind: RecFuseKind::TrmcStageFuse,
            before_step_digest: d,
            after_step_digest: d,
            witness: RecFuseWitness::TrmcStageFuse {
                caller_func: ef,
                caller_region: er,
                stage1_func: f_ok,
                stage2_func: f_ok,
                stage1_call: NodeId(999),
                stage2_call: calls[0].2,
                intermediate_value: calls[0].3,
                hole_field_index: 1,
                fused_theta: calls[0].2,
                deforested_allocs: 1,
            },
        };
        assert!(verify_rec_fuse_step(&m, &m, &bad_pair, &interner).is_err());

        for (bf, s1n, s2n, mv) in calls {
            let st = RecFuseStep {
                kind: RecFuseKind::TrmcStageFuse,
                before_step_digest: d,
                after_step_digest: d,
                witness: RecFuseWitness::TrmcStageFuse {
                    caller_func: ef,
                    caller_region: er,
                    stage1_func: f_ok,
                    stage2_func: bf,
                    stage1_call: s1n,
                    stage2_call: s2n,
                    intermediate_value: mv,
                    hole_field_index: 1,
                    fused_theta: s2n,
                    deforested_allocs: 1,
                },
            };
            assert!(verify_rec_fuse_step(&m, &m, &st, &interner).is_err());
        }
    }

    // 2. ThetaStreamToFold & ReindexMapFold precondition rejections + cross-region order + AfterDigestMismatch.
    {
        let mut b = ModuleBuilder::new();
        let (ef, er, ep) = b.begin_function(
            main_sym,
            &[
                ParamSpec::new(f_int()),
                ParamSpec::new(f_arr_int()),
                ParamSpec::new(f_bool()),
                ParamSpec::new(f_map_int()),
                ParamSpec::new(f_fn_int()),
                ParamSpec::new(f_bool()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(ef);
        let (z_n, z) = b.emit_const(er, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let bsp = [
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
        ];

        let mk_fold = |b: &mut ModuleBuilder,
                       reg: zed_zir::RegionId,
                       arr_v: ValueId,
                       fm: u8|
         -> Result<(NodeId, NodeId, ValueId), Box<dyn Error>> {
            let (ln, lv) = b.emit_prim(reg, PrimOp::ArrayLen, &[arr_v], f_int(), sp())?;
            let pred = match fm {
                1 => ep[5],
                2 => b.emit_prim(reg, PrimOp::Eq, &[lv, z], f_bool(), sp())?.1,
                _ => b.emit_prim(reg, PrimOp::Gt, &[lv, z], f_bool(), sp())?.1,
            };
            let (eb, ebp) = b.create_region(RegionKind::GammaBranch, &bsp)?;
            if fm == 11 {
                let (_, c1) = b.emit_const(eb, ConstVal::Int(Int::one()), f_int(), sp())?;
                let (_, s) = b.emit_prim(eb, PrimOp::Add, &[ebp[2], c1], f_int(), sp())?;
                b.set_region_results(eb, &[s])?;
            } else {
                b.set_region_results(eb, &[ebp[2]])?;
            }
            let (rb, rbp) = b.create_region(RegionKind::GammaBranch, &bsp)?;
            let rv = match fm {
                3 => {
                    b.emit_prim(rb, PrimOp::Add, &[rbp[1], rbp[2]], f_int(), sp())?
                        .1
                }
                _ => {
                    let i0 = if fm == 12 {
                        b.emit_const(rb, ConstVal::Int(Int::one()), f_int(), sp())?
                            .1
                    } else {
                        b.emit_const(rb, ConstVal::Int(Int::zero()), f_int(), sp())?
                            .1
                    };
                    if fm == 4 {
                        let _ = b.emit_const(rb, ConstVal::Int(Int::one()), f_int(), sp())?;
                    }
                    let (tb, tbp) = b.create_region(
                        RegionKind::ThetaBody,
                        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
                    )?;
                    let na = match fm {
                        5 => {
                            let (_, e1) = b.emit_prim(
                                tb,
                                PrimOp::ArrayGet,
                                &[rbp[0], tbp[0]],
                                f_int(),
                                sp(),
                            )?;
                            let (_, e2) = b.emit_prim(
                                tb,
                                PrimOp::ArrayGet,
                                &[rbp[0], tbp[0]],
                                f_int(),
                                sp(),
                            )?;
                            let (_, s) = b.emit_prim(tb, PrimOp::Add, &[e1, e2], f_int(), sp())?;
                            b.emit_prim(tb, PrimOp::Add, &[tbp[1], s], f_int(), sp())?.1
                        }
                        6 => tbp[1],
                        9 => {
                            let _ = b.emit_prim(
                                tb,
                                PrimOp::ArrayGet,
                                &[rbp[0], tbp[0]],
                                f_int(),
                                sp(),
                            )?;
                            tbp[1]
                        }
                        _ => {
                            let (_, el) = b.emit_prim(
                                tb,
                                PrimOp::ArrayGet,
                                &[rbp[0], tbp[0]],
                                f_int(),
                                sp(),
                            )?;
                            b.emit_prim(tb, PrimOp::Add, &[tbp[1], el], f_int(), sp())?
                                .1
                        }
                    };
                    let (_, o1) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
                    let ni = match fm {
                        7 => tbp[0],
                        8 => {
                            b.emit_prim(tb, PrimOp::Sub, &[tbp[0], o1], f_int(), sp())?
                                .1
                        }
                        _ => {
                            b.emit_prim(tb, PrimOp::Add, &[tbp[0], o1], f_int(), sp())?
                                .1
                        }
                    };
                    let ct = if fm == 10 {
                        ep[2]
                    } else {
                        b.emit_prim(tb, PrimOp::Lt, &[ni, rbp[1]], f_bool(), sp())?
                            .1
                    };
                    b.set_region_results(tb, &[ct, ni, na])?;
                    b.emit_theta(rb, tb, &[i0, rbp[2]], &[f_int(), f_int()], sp())?
                        .1[1]
                }
            };
            b.set_region_results(rb, &[rv])?;
            let (gn, go) = b.emit_gamma(reg, pred, &[arr_v, lv, z], &[eb, rb], &[f_int()], sp())?;
            Ok((ln, gn, go[0]))
        };

        let mut acc = z;
        let mut stream_cases = Vec::new();
        for pm in [0u8, 1, 3, 4, 5, 6, 7, 8, 9] {
            let a_init = if pm == 1 {
                ep[1]
            } else {
                b.emit_prim(er, PrimOp::ArrayMake, &[], f_arr_int(), sp())?
                    .1
            };
            let (pb, pp) = if pm == 0 {
                b.create_region(
                    RegionKind::ThetaBody,
                    &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
                )?
            } else {
                b.create_region(
                    RegionKind::ThetaBody,
                    &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
                )?
            };
            let (ip, ap) = if pm == 0 {
                (pp[1], pp[0])
            } else {
                (pp[0], pp[1])
            };
            let (_, o1) = b.emit_const(pb, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, ni) = b.emit_prim(pb, PrimOp::Add, &[ip, o1], f_int(), sp())?;
            let (_, ct) = b.emit_prim(pb, PrimOp::Lt, &[ni, ep[0]], f_bool(), sp())?;
            let ares = match pm {
                3 => {
                    let _ = b.emit_prim(pb, PrimOp::ArrayLen, &[ap], f_int(), sp())?;
                    b.emit_prim(pb, PrimOp::ArrayPush, &[ap, ni], f_arr_int(), sp())?
                        .1
                }
                4 => ap,
                5 => {
                    let _ = b.emit_prim(pb, PrimOp::ArrayLen, &[ap], f_int(), sp())?;
                    b.emit_prim(pb, PrimOp::ArrayMake, &[], f_arr_int(), sp())?
                        .1
                }
                6 => {
                    let _ = b.emit_prim(pb, PrimOp::ArrayLen, &[ap], f_int(), sp())?;
                    let (g0, _) =
                        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
                    let (_, m0) = b.emit_prim(g0, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
                    b.set_region_results(g0, &[m0])?;
                    let (g1, _) =
                        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
                    let (_, m1) = b.emit_prim(g1, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
                    b.set_region_results(g1, &[m1])?;
                    b.emit_gamma(pb, ep[2], &[ni], &[g0, g1], &[f_arr_int()], sp())?
                        .1[0]
                }
                7 | 8 => {
                    let (g0, g0p) =
                        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_arr_int())])?;
                    b.set_region_results(g0, &[g0p[0]])?;
                    let (g1, g1p) =
                        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_arr_int())])?;
                    let v1 = if pm == 7 {
                        let _ = b.emit_prim(g1, PrimOp::ArrayLen, &[g1p[0]], f_int(), sp())?;
                        b.emit_prim(g1, PrimOp::ArrayPush, &[g1p[0], ni], f_arr_int(), sp())?
                            .1
                    } else {
                        b.emit_prim(g1, PrimOp::ArrayMake, &[], f_arr_int(), sp())?
                            .1
                    };
                    b.set_region_results(g1, &[v1])?;
                    b.emit_gamma(pb, ep[2], &[ap], &[g0, g1], &[f_arr_int()], sp())?
                        .1[0]
                }
                _ => {
                    b.emit_prim(pb, PrimOp::ArrayPush, &[ap, ni], f_arr_int(), sp())?
                        .1
                }
            };
            let (pth, aout) = if pm == 0 {
                b.set_region_results(pb, &[ct, ares, ni])?;
                let (tn, to) = b.emit_theta(er, pb, &[a_init, z], &[f_arr_int(), f_int()], sp())?;
                (tn, to[0])
            } else {
                b.set_region_results(pb, &[ct, ni, ares])?;
                let (tn, to) = b.emit_theta(er, pb, &[z, a_init], &[f_int(), f_arr_int()], sp())?;
                (tn, to[1])
            };
            if pm == 9 {
                let (_, esc) = b.emit_prim(er, PrimOp::ArrayLen, &[aout], f_int(), sp())?;
                acc = b.emit_prim(er, PrimOp::Add, &[acc, esc], f_int(), sp())?.1;
            }
            let (ln, gn, gv) = mk_fold(&mut b, er, aout, 0)?;
            acc = b.emit_prim(er, PrimOp::Add, &[acc, gv], f_int(), sp())?.1;
            stream_cases.push((pth, gn, aout, ln));
        }
        for fm in 1u8..=12 {
            let (_, a0) = b.emit_prim(er, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
            let (pb, pp) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
            )?;
            let (_, o1) = b.emit_const(pb, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, ni) = b.emit_prim(pb, PrimOp::Add, &[pp[0], o1], f_int(), sp())?;
            let (_, psh) = b.emit_prim(pb, PrimOp::ArrayPush, &[pp[1], ni], f_arr_int(), sp())?;
            let (_, ct) = b.emit_prim(pb, PrimOp::Lt, &[ni, ep[0]], f_bool(), sp())?;
            b.set_region_results(pb, &[ct, ni, psh])?;
            let (pth, po) = b.emit_theta(er, pb, &[z, a0], &[f_int(), f_arr_int()], sp())?;
            let (ln, gn, gv) = mk_fold(&mut b, er, po[1], fm)?;
            acc = b.emit_prim(er, PrimOp::Add, &[acc, gv], f_int(), sp())?.1;
            stream_cases.push((pth, gn, po[1], ln));
            if fm == 1 {
                stream_cases.push((pth, z_n, po[1], ln));
                stream_cases.push((z_n, gn, po[1], ln));
            }
        }
        // Cross-region ThetaStream producer -> hits check_caller_pair_order Err!
        let (cb0, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
        let (_, ca0) = b.emit_prim(cb0, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        let (cpb, cpp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
        )?;
        let (_, co1) = b.emit_const(cpb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, cni) = b.emit_prim(cpb, PrimOp::Add, &[cpp[0], co1], f_int(), sp())?;
        let (_, cpsh) = b.emit_prim(cpb, PrimOp::ArrayPush, &[cpp[1], cni], f_arr_int(), sp())?;
        let (_, cct) = b.emit_prim(cpb, PrimOp::Lt, &[cni, ep[0]], f_bool(), sp())?;
        b.set_region_results(cpb, &[cct, cni, cpsh])?;
        let (nested_th, cpo) = b.emit_theta(cb0, cpb, &[z, ca0], &[f_int(), f_arr_int()], sp())?;
        let (nested_ln, nested_gn, nested_gv) = mk_fold(&mut b, cb0, cpo[1], 0)?;
        b.set_region_results(cb0, &[nested_gv])?;
        let (cb1, cb1p) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
        b.set_region_results(cb1, &[cb1p[0]])?;
        let (small_g, small_go) = b.emit_gamma(er, ep[2], &[z], &[cb0, cb1], &[f_int()], sp())?;
        acc = b
            .emit_prim(er, PrimOp::Add, &[acc, small_go[0]], f_int(), sp())?
            .1;
        stream_cases.push((nested_th, nested_gn, cpo[1], nested_ln));

        let mut aff_cert = ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry: ZirCatalogEntry::StrictMonotone,
            invertibility: ZirEdgeInvertibility::Bijective,
            requires_collision_atom: false,
            digest: zdig(),
            detail: ZirWitnessDetail::MonotoneIntAffine {
                slope: Int::from(1),
                offset: Int::from(1),
            },
            sub_witnesses: Vec::new(),
        };
        aff_cert.digest = alpha_hash_cert(&aff_cert, &interner);
        let mk_spec = || ReindexEmitSpec {
            move_kind: RemapMoveKind::Repack,
            cert: aff_cert.clone(),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
            keypath: None,
        };
        let (_, tup) = b.emit_prim(er, PrimOp::TupleMake, &[ep[4], z], f_unk(), sp())?;
        let (_, fget) = b.emit_prim(er, PrimOp::TupleGet(0), &[tup], f_fn_int(), sp())?;
        let (r_nl, m_nl) = b.emit_reindex(er, ep[3], fget, None, mk_spec(), f_map_int(), sp())?;
        let (mv_nl, v_nl) = b.emit_prim(er, PrimOp::MapValues, &[m_nl], f_arr_int(), sp())?;
        let (_, g_nl, r_gv0) = mk_fold(&mut b, er, v_nl, 0)?;
        acc = b
            .emit_prim(er, PrimOp::Add, &[acc, r_gv0], f_int(), sp())?
            .1;

        let (kfr, kfp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, ko1) = b.emit_const(kfr, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, kr) = b.emit_prim(kfr, PrimOp::Add, &[kfp[0], ko1], f_int(), sp())?;
        b.set_region_results(kfr, &[kr])?;
        let (_, good_kf) = b.emit_lambda(er, kfr, 1, 1, &[], f_fn_int(), sp())?;

        let mut reindex_cases = vec![(NodeId(999), mv_nl, m_nl, g_nl), (r_nl, mv_nl, m_nl, g_nl)];
        let mut valid_rx = None;
        for (idx, fm) in [0u8, 11, 3, 9].into_iter().enumerate() {
            let (rn, mv) =
                b.emit_reindex(er, ep[3], good_kf, None, mk_spec(), f_map_int(), sp())?;
            let (mvn, vv) = b.emit_prim(er, PrimOp::MapValues, &[mv], f_arr_int(), sp())?;
            let (_, gn, gv) = mk_fold(&mut b, er, vv, fm)?;
            acc = b.emit_prim(er, PrimOp::Add, &[acc, gv], f_int(), sp())?.1;
            if idx == 0 {
                reindex_cases.push((rn, mvn, mv, z_n));
                reindex_cases.push((rn, mvn, mv, small_g));
                valid_rx = Some((rn, mvn, mv, gn));
            } else {
                reindex_cases.push((rn, mvn, mv, gn));
            }
        }
        b.set_region_results(er, &[acc])?;
        let m2 = b.finish();
        let d2 = alpha_hash_module(&m2, &interner)?;

        for (pn, cn, mv, ln) in stream_cases {
            let st = RecFuseStep {
                kind: RecFuseKind::RecContainerFuse,
                before_step_digest: d2,
                after_step_digest: d2,
                witness: RecFuseWitness::RecContainerFuse {
                    sub_kind: ContainerFuseSubKind::ThetaStreamToFold,
                    caller_func: ef,
                    caller_region: er,
                    producer_node: pn,
                    consumer_node: cn,
                    intermediate_value: mv,
                    aux_node: Some(ln),
                    fused_node: cn,
                    is_affine_layout: false,
                    uses_linear_stride: false,
                    deforested_allocs: 1,
                },
            };
            assert!(verify_rec_fuse_step(&m2, &m2, &st, &interner).is_err());
        }
        for (rn, mvn, mv, gn) in reindex_cases {
            let st = RecFuseStep {
                kind: RecFuseKind::RecContainerFuse,
                before_step_digest: d2,
                after_step_digest: d2,
                witness: RecFuseWitness::RecContainerFuse {
                    sub_kind: ContainerFuseSubKind::ReindexMapFold,
                    caller_func: ef,
                    caller_region: er,
                    producer_node: rn,
                    consumer_node: mvn,
                    intermediate_value: mv,
                    aux_node: Some(gn),
                    fused_node: mvn,
                    is_affine_layout: true,
                    uses_linear_stride: true,
                    deforested_allocs: 1,
                },
            };
            assert!(verify_rec_fuse_step(&m2, &m2, &st, &interner).is_err());
        }
        if let Some((rn, mvn, mv, gn)) = valid_rx {
            let st_bad_fn = RecFuseStep {
                kind: RecFuseKind::RecContainerFuse,
                before_step_digest: d2,
                after_step_digest: d2,
                witness: RecFuseWitness::RecContainerFuse {
                    sub_kind: ContainerFuseSubKind::ReindexMapFold,
                    caller_func: ef,
                    caller_region: er,
                    producer_node: rn,
                    consumer_node: mvn,
                    intermediate_value: mv,
                    aux_node: Some(gn),
                    fused_node: NodeId(999),
                    is_affine_layout: true,
                    uses_linear_stride: true,
                    deforested_allocs: 1,
                },
            };
            assert!(matches!(
                verify_rec_fuse_step(&m2, &m2, &st_bad_fn, &interner),
                Err(RecFuseCheckError::InvalidStepWitness { .. })
            ));
            let mut ok_cert = RecFuseCert {
                before_digest: d2,
                after_digest: d2,
                steps: vec![RecFuseStep {
                    kind: RecFuseKind::RecContainerFuse,
                    before_step_digest: d2,
                    after_step_digest: d2,
                    witness: RecFuseWitness::RecContainerFuse {
                        sub_kind: ContainerFuseSubKind::ReindexMapFold,
                        caller_func: ef,
                        caller_region: er,
                        producer_node: rn,
                        consumer_node: mvn,
                        intermediate_value: mv,
                        aux_node: Some(gn),
                        fused_node: mvn,
                        is_affine_layout: true,
                        uses_linear_stride: true,
                        deforested_allocs: 1,
                    },
                }],
                cert_digest: zdig(),
            };
            ok_cert.cert_digest = compute_rec_fuse_cert_digest(&ok_cert);
            assert!(verify_rec_fuse_cert(&m2, &m2, &ok_cert, &interner).is_err());
        }
    }
    Ok(())
}
