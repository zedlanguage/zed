//! Analyzer negative-shape and `Eq`/`Ne` operand-order coverage for `zed-opt::rec_fuse`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{RecFuseConfig, optimize_rec_fuse};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, FuncId, LineageTransform, ModuleBuilder,
    ParamSpec, PrimOp, RegionKind, ReindexEmitSpec, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirType, ZirWitnessDetail,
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

fn add_trmc(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    name: &str,
    nil: zed_intern::SymId,
) -> Result<FuncId, Box<dyn Error>> {
    let (fid, rid, ps) = b.begin_function(
        interner.intern(name),
        &[ParamSpec::new(f_unk())],
        false,
        sp(),
    )?;
    let (_, is_n) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?;
    let (rr, rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, hd) = b.emit_prim(rr, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(rr, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let (_, rc) = b.emit_apply(rr, ApplyTarget::Direct(fid), &[tl], &[f_unk()], sp())?;
    let (_, cs) = b.emit_prim(rr, PrimOp::TupleMake, &[hd, rc[0]], f_unk(), sp())?;
    b.set_region_results(rr, &[cs])?;
    let (rb, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, nv) = b.emit_const(rb, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(rb, &[nv])?;
    let (_, g) = b.emit_gamma(rid, is_n, &[ps[0]], &[rr, rb], &[f_unk()], sp())?;
    b.set_region_results(rid, &[g[0]])?;
    Ok(fid)
}

#[test]
fn analyzer_eq_ne_variants_and_negative_shape_refusals() -> TestRes {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let nil2 = interner.intern("nil2");
    let main_sym = interner.intern("main");

    // 1. All 3 remaining (Eq/Ne x operand order) forms as TRMC stage2 -> verified 1-step fusion!
    for (i, (use_ne, swap_ops)) in [(false, false), (false, true), (true, false)]
        .into_iter()
        .enumerate()
    {
        let mut b = ModuleBuilder::new();
        let s1 = add_trmc(&mut b, &mut interner, &format!("p_{i}"), nil)?;
        let s2s = interner.intern(&format!("s2_{i}"));
        let (s2, r, ps) = b.begin_function(s2s, &[ParamSpec::new(f_unk())], false, sp())?;
        let (_, nc) = b.emit_const(r, ConstVal::Atom(nil), f_unk(), sp())?;
        let args = if swap_ops { [nc, ps[0]] } else { [ps[0], nc] };
        let op = if use_ne { PrimOp::Ne } else { PrimOp::Eq };
        let (_, pred) = b.emit_prim(r, op, &args, f_bool(), sp())?;
        let (rr, rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, hd) = b.emit_prim(rr, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
        let (_, tl) = b.emit_prim(rr, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
        let (_, rc) = b.emit_apply(rr, ApplyTarget::Direct(s2), &[tl], &[f_unk()], sp())?;
        let (_, cs) = b.emit_prim(rr, PrimOp::TupleMake, &[hd, rc[0]], f_unk(), sp())?;
        b.set_region_results(rr, &[cs])?;
        let (rb, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, nv) = b.emit_const(rb, ConstVal::Atom(nil), f_unk(), sp())?;
        b.set_region_results(rb, &[nv])?;
        let brs = if use_ne { [rb, rr] } else { [rr, rb] };
        let (_, g) = b.emit_gamma(r, pred, &[ps[0]], &brs, &[f_unk()], sp())?;
        b.set_region_results(r, &[g[0]])?;
        let (ef, er, ep) = b.begin_function(main_sym, &[ParamSpec::new(f_unk())], true, sp())?;
        b.set_entry(ef);
        let (_, a) = b.emit_apply(er, ApplyTarget::Direct(s1), &[ep[0]], &[f_unk()], sp())?;
        let (_, c) = b.emit_apply(er, ApplyTarget::Direct(s2), &[a[0]], &[f_unk()], sp())?;
        b.set_region_results(er, &[c[0]])?;
        let out = optimize_rec_fuse(&b.finish(), &interner, &RecFuseConfig::release())?;
        assert_eq!(out.stats.steps_applied, 1);
    }

    // 2. Non-fusible TRMC/fold/caller-pair shapes (exercises every analyzer rejection branch).
    {
        let mut b = ModuleBuilder::new();
        let (f_emp, er0, ep0) = b.begin_function(
            interner.intern("emp"),
            &[ParamSpec::new(f_unk())],
            false,
            sp(),
        )?;
        b.set_region_results(er0, &[ep0[0]])?;

        // Base branch returns Int / Add / Param (hits const_atom_of all 3 None arms)
        for (idx, mode) in [0u8, 1, 2].into_iter().enumerate() {
            let (fid, rid, ps) = b.begin_function(
                interner.intern(&format!("bad_base_{idx}")),
                &[ParamSpec::new(f_unk()), ParamSpec::new(f_int())],
                false,
                sp(),
            )?;
            let (_, pred) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?;
            let sp2 = [ParamSpec::new(f_unk()), ParamSpec::new(f_int())];
            let (rr, rp) = b.create_region(RegionKind::GammaBranch, &sp2)?;
            let (_, hd) = b.emit_prim(rr, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
            let (_, tl) = b.emit_prim(rr, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
            let (_, rc) =
                b.emit_apply(rr, ApplyTarget::Direct(fid), &[tl, rp[1]], &[f_unk()], sp())?;
            let (_, cs) = b.emit_prim(rr, PrimOp::TupleMake, &[hd, rc[0]], f_unk(), sp())?;
            b.set_region_results(rr, &[cs])?;
            let (rb, bp) = b.create_region(RegionKind::GammaBranch, &sp2)?;
            let bv = match mode {
                0 => {
                    b.emit_const(rb, ConstVal::Int(Int::zero()), f_unk(), sp())?
                        .1
                }
                1 => {
                    b.emit_prim(rb, PrimOp::Add, &[bp[1], bp[1]], f_unk(), sp())?
                        .1
                }
                _ => bp[0],
            };
            b.set_region_results(rb, &[bv])?;
            let (_, g) = b.emit_gamma(rid, pred, &ps, &[rr, rb], &[f_unk()], sp())?;
            b.set_region_results(rid, &[g[0]])?;
        }

        // Nested self-call inside sub-Gamma of rec_br (hits region_has_self nested + call_n? None)
        let (f_nst, nr, np) = b.begin_function(
            interner.intern("nst"),
            &[ParamSpec::new(f_unk()), ParamSpec::new(f_bool())],
            false,
            sp(),
        )?;
        let (_, nis) = b.emit_prim(nr, PrimOp::AtomIs(nil), &[np[0]], f_bool(), sp())?;
        let nsp = [ParamSpec::new(f_unk()), ParamSpec::new(f_bool())];
        let (nrr, nrp) = b.create_region(RegionKind::GammaBranch, &nsp)?;
        let (ib0, ip0) = b.create_region(RegionKind::GammaBranch, &nsp)?;
        let (_, irc) = b.emit_apply(ib0, ApplyTarget::Direct(f_nst), &ip0, &[f_unk()], sp())?;
        b.set_region_results(ib0, &[irc[0]])?;
        let (ib1, ip1) = b.create_region(RegionKind::GammaBranch, &nsp)?;
        b.set_region_results(ib1, &[ip1[0]])?;
        let (_, ig) = b.emit_gamma(nrr, nrp[1], &nrp, &[ib0, ib1], &[f_unk()], sp())?;
        b.set_region_results(nrr, &[ig[0]])?;
        let (nrb, _) = b.create_region(RegionKind::GammaBranch, &nsp)?;
        let (_, nnv) = b.emit_const(nrb, ConstVal::Atom(nil), f_unk(), sp())?;
        b.set_region_results(nrb, &[nnv])?;
        let (_, ng) = b.emit_gamma(nr, nis, &np, &[nrr, nrb], &[f_unk()], sp())?;
        b.set_region_results(nr, &[ng[0]])?;

        // TRMC with Gt pred + bad unpack (hits detect_trmc_stage2 & extract_cons_unpack None)
        for (idx, use_gt) in [true, false].into_iter().enumerate() {
            let (fid, rid, ps) = b.begin_function(
                interner.intern(&format!("bad_s2_{idx}")),
                &[ParamSpec::new(f_unk()), ParamSpec::new(f_int())],
                false,
                sp(),
            )?;
            let pred = if use_gt {
                let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
                b.emit_prim(rid, PrimOp::Gt, &[ps[1], z], f_bool(), sp())?.1
            } else {
                b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?
                    .1
            };
            let sp2 = [ParamSpec::new(f_unk()), ParamSpec::new(f_int())];
            let (rr, rp) = b.create_region(RegionKind::GammaBranch, &sp2)?;
            let (_, x2) = b.emit_prim(rr, PrimOp::TupleGet(2), &[rp[0]], f_unk(), sp())?;
            let (_, rc) =
                b.emit_apply(rr, ApplyTarget::Direct(fid), &[x2, rp[1]], &[f_unk()], sp())?;
            let (_, cs) = b.emit_prim(rr, PrimOp::TupleMake, &[rp[1], rc[0]], f_unk(), sp())?;
            b.set_region_results(rr, &[cs])?;
            let (rb, _) = b.create_region(RegionKind::GammaBranch, &sp2)?;
            let (_, nv) = b.emit_const(rb, ConstVal::Atom(nil), f_unk(), sp())?;
            b.set_region_results(rb, &[nv])?;
            let (_, g) = b.emit_gamma(rid, pred, &ps, &[rr, rb], &[f_unk()], sp())?;
            b.set_region_results(rid, &[g[0]])?;
        }

        // Fold funcs missing list fwd, missing acc fwd, and empty rec_br
        for mode in 0u8..3 {
            let (_, rid, ps) = b.begin_function(
                interner.intern(&format!("bad_fold_{mode}")),
                &[ParamSpec::new(f_unk()), ParamSpec::new(f_int())],
                false,
                sp(),
            )?;
            let (_, pred) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?;
            let fwds = match mode {
                0 => vec![ps[1]],
                1 => vec![ps[0]],
                _ => vec![ps[0], ps[1]],
            };
            let fsp: Vec<ParamSpec> = fwds.iter().map(|_| ParamSpec::new(f_int())).collect();
            let (rr, rp) = b.create_region(RegionKind::GammaBranch, &fsp)?;
            b.set_region_results(rr, &[rp[0]])?;
            let (rb, bp) = b.create_region(RegionKind::GammaBranch, &fsp)?;
            b.set_region_results(rb, &[bp[0]])?;
            let (_, g) = b.emit_gamma(rid, pred, &fwds, &[rr, rb], &[f_int()], sp())?;
            b.set_region_results(rid, &[g[0]])?;
        }

        let f_nil2 = add_trmc(&mut b, &mut interner, "trmc_n2", nil2)?;
        let (f_mf, mfr, mfp) = b.begin_function(
            interner.intern("trmc_mf"),
            &[ParamSpec::new(f_unk())],
            false,
            sp(),
        )?;
        let (_, mfis) = b.emit_prim(mfr, PrimOp::AtomIs(nil), &[mfp[0]], f_bool(), sp())?;
        let (mrr, mrp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, mhd) = b.emit_prim(mrr, PrimOp::TupleGet(0), &[mrp[0]], f_int(), sp())?;
        let (_, mtl) = b.emit_prim(mrr, PrimOp::TupleGet(1), &[mrp[0]], f_unk(), sp())?;
        let (_, mdiv) = b.emit_prim(mrr, PrimOp::Div, &[mhd, mhd], f_int(), sp())?;
        let (_, mrc) = b.emit_apply(mrr, ApplyTarget::Direct(f_mf), &[mtl], &[f_unk()], sp())?;
        let (_, mcs) = b.emit_prim(mrr, PrimOp::TupleMake, &[mdiv, mrc[0]], f_unk(), sp())?;
        b.set_region_results(mrr, &[mcs])?;
        let (mrb, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, mnv) = b.emit_const(mrb, ConstVal::Atom(nil), f_unk(), sp())?;
        b.set_region_results(mrb, &[mnv])?;
        let (_, mg) = b.emit_gamma(mfr, mfis, &[mfp[0]], &[mrr, mrb], &[f_unk()], sp())?;
        b.set_region_results(mfr, &[mg[0]])?;

        let (f_fold, fr, fp) = b.begin_function(
            interner.intern("good_fold"),
            &[ParamSpec::new(f_unk()), ParamSpec::new(f_int())],
            false,
            sp(),
        )?;
        let (_, fis) = b.emit_prim(fr, PrimOp::AtomIs(nil), &[fp[0]], f_bool(), sp())?;
        let fsp = [ParamSpec::new(f_unk()), ParamSpec::new(f_int())];
        let (frr, frp) = b.create_region(RegionKind::GammaBranch, &fsp)?;
        let (_, fhd) = b.emit_prim(frr, PrimOp::TupleGet(0), &[frp[0]], f_int(), sp())?;
        let (_, ftl) = b.emit_prim(frr, PrimOp::TupleGet(1), &[frp[0]], f_unk(), sp())?;
        let (_, fna) = b.emit_prim(frr, PrimOp::Add, &[frp[1], fhd], f_int(), sp())?;
        let (_, ftc) = b.emit_apply(
            frr,
            ApplyTarget::Direct(f_fold),
            &[ftl, fna],
            &[f_int()],
            sp(),
        )?;
        b.set_region_results(frr, &[ftc[0]])?;
        let (frb, fbp) = b.create_region(RegionKind::GammaBranch, &fsp)?;
        b.set_region_results(frb, &[fbp[1]])?;
        let (_, fg) = b.emit_gamma(fr, fis, &fp, &[frr, frb], &[f_int()], sp())?;
        b.set_region_results(fr, &[fg[0]])?;

        let (ef, er, ep) = b.begin_function(
            main_sym,
            &[ParamSpec::new(f_unk()), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(ef);
        let (_, c1) = b.emit_apply(er, ApplyTarget::Direct(f_fold), &ep, &[f_int()], sp())?;
        let (_, tup) = b.emit_prim(er, PrimOp::TupleMake, &[ep[1], ep[0]], f_unk(), sp())?;
        let (_, c2) = b.emit_apply(
            er,
            ApplyTarget::Direct(f_fold),
            &[tup, c1[0]],
            &[f_int()],
            sp(),
        )?;
        let (_, eout) = b.emit_apply(er, ApplyTarget::Direct(f_emp), &[ep[0]], &[f_unk()], sp())?;
        let (_, c3) = b.emit_apply(
            er,
            ApplyTarget::Direct(f_fold),
            &[eout[0], c2[0]],
            &[f_int()],
            sp(),
        )?;
        let (_, n2o) = b.emit_apply(er, ApplyTarget::Direct(f_nil2), &[ep[0]], &[f_unk()], sp())?;
        let (_, c4) = b.emit_apply(
            er,
            ApplyTarget::Direct(f_fold),
            &[n2o[0], c3[0]],
            &[f_int()],
            sp(),
        )?;
        let (_, e2) = b.emit_apply(er, ApplyTarget::Direct(f_emp), &[ep[0]], &[f_unk()], sp())?;
        let (_, s2a) = b.emit_apply(er, ApplyTarget::Direct(f_mf), &[e2[0]], &[f_unk()], sp())?;
        let (_, m1) = b.emit_apply(er, ApplyTarget::Direct(f_mf), &[ep[0]], &[f_unk()], sp())?;
        let (_, m2) = b.emit_apply(er, ApplyTarget::Direct(f_mf), &[m1[0]], &[f_unk()], sp())?;
        let (_, t1) = b.emit_prim(er, PrimOp::TupleMake, &[c4[0], s2a[0]], f_unk(), sp())?;
        let (_, t2) = b.emit_prim(er, PrimOp::TupleMake, &[t1, m2[0]], f_unk(), sp())?;
        b.set_region_results(er, &[t2])?;

        let out = optimize_rec_fuse(&b.finish(), &interner, &RecFuseConfig::release())?;
        assert_eq!(out.stats.steps_applied, 0);
    }

    // 3. Non-fusible ThetaStream + ReindexMapFold shapes.
    {
        let mut b = ModuleBuilder::new();
        let map_bool_f = EdgeFact::typed(ZirType::Map(
            Box::new(ZirType::Int),
            Box::new(ZirType::Bool),
        ));
        let (ef, er, ep) = b.begin_function(
            main_sym,
            &[
                ParamSpec::new(f_int()),
                ParamSpec::new(f_arr_int()),
                ParamSpec::new(f_bool()),
                ParamSpec::new(f_map_int()),
                ParamSpec::new(map_bool_f.clone()),
                ParamSpec::new(f_fn_int()),
            ],
            true,
            sp(),
        )?;
        b.set_entry(ef);
        let (_, z) = b.emit_const(er, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let bsp = [
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
        ];
        let add_fold = |b: &mut ModuleBuilder,
                        arr_v: ValueId,
                        fold_mode: u8|
         -> Result<ValueId, Box<dyn Error>> {
            let (_, lv) = b.emit_prim(er, PrimOp::ArrayLen, &[arr_v], f_int(), sp())?;
            let pred = match fold_mode {
                1 => ep[2],
                2 => b.emit_prim(er, PrimOp::Eq, &[lv, z], f_bool(), sp())?.1,
                _ => b.emit_prim(er, PrimOp::Gt, &[lv, z], f_bool(), sp())?.1,
            };
            let (eb, ebp) = b.create_region(RegionKind::GammaBranch, &bsp)?;
            b.set_region_results(eb, &[ebp[2]])?;
            let (rb, rbp) = b.create_region(RegionKind::GammaBranch, &bsp)?;
            let rv = match fold_mode {
                3 => {
                    b.emit_prim(rb, PrimOp::Add, &[rbp[1], rbp[2]], f_int(), sp())?
                        .1
                }
                _ => {
                    let (_, i0) = b.emit_const(rb, ConstVal::Int(Int::zero()), f_int(), sp())?;
                    if fold_mode == 4 {
                        let _ = b.emit_const(rb, ConstVal::Int(Int::one()), f_int(), sp())?;
                    }
                    let (tb, tbp) = b.create_region(
                        RegionKind::ThetaBody,
                        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
                    )?;
                    let na = match fold_mode {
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
                            let (_, s1) = b.emit_prim(tb, PrimOp::Add, &[e1, e2], f_int(), sp())?;
                            b.emit_prim(tb, PrimOp::Add, &[tbp[1], s1], f_int(), sp())?
                                .1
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
                    let ni = match fold_mode {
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
                    let ct = if fold_mode == 10 {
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
            Ok(
                b.emit_gamma(er, pred, &[arr_v, lv, z], &[eb, rb], &[f_int()], sp())?
                    .1[0],
            )
        };

        let mut acc = add_fold(&mut b, ep[1], 0)?;
        let (_, shared_a) = b.emit_prim(er, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
        for prod_mode in 0u8..9 {
            let a_init = match prod_mode {
                1 => ep[1],
                2 => shared_a,
                _ => {
                    b.emit_prim(er, PrimOp::ArrayMake, &[], f_arr_int(), sp())?
                        .1
                }
            };
            let (pb, pp) = if prod_mode == 0 {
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
            let (idx_p, arr_p) = if prod_mode == 0 {
                (pp[1], pp[0])
            } else {
                (pp[0], pp[1])
            };
            let (_, o1) = b.emit_const(pb, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, ni) = b.emit_prim(pb, PrimOp::Add, &[idx_p, o1], f_int(), sp())?;
            let (_, ct) = b.emit_prim(pb, PrimOp::Lt, &[ni, ep[0]], f_bool(), sp())?;
            let arr_res = match prod_mode {
                3 => {
                    let _ = b.emit_prim(pb, PrimOp::ArrayLen, &[arr_p], f_int(), sp())?;
                    b.emit_prim(pb, PrimOp::ArrayPush, &[arr_p, ni], f_arr_int(), sp())?
                        .1
                }
                4 => arr_p,
                5 => {
                    b.emit_prim(pb, PrimOp::ArrayMake, &[], f_arr_int(), sp())?
                        .1
                }
                6 => {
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
                    let v1 = if prod_mode == 7 {
                        let _ = b.emit_prim(g1, PrimOp::ArrayLen, &[g1p[0]], f_int(), sp())?;
                        b.emit_prim(g1, PrimOp::ArrayPush, &[g1p[0], ni], f_arr_int(), sp())?
                            .1
                    } else {
                        b.emit_prim(g1, PrimOp::ArrayMake, &[], f_arr_int(), sp())?
                            .1
                    };
                    b.set_region_results(g1, &[v1])?;
                    b.emit_gamma(pb, ep[2], &[arr_p], &[g0, g1], &[f_arr_int()], sp())?
                        .1[0]
                }
                _ => {
                    b.emit_prim(pb, PrimOp::ArrayPush, &[arr_p, ni], f_arr_int(), sp())?
                        .1
                }
            };
            let arr_out = if prod_mode == 0 {
                b.set_region_results(pb, &[ct, arr_res, ni])?;
                b.emit_theta(er, pb, &[a_init, z], &[f_arr_int(), f_int()], sp())?
                    .1[0]
            } else {
                b.set_region_results(pb, &[ct, ni, arr_res])?;
                b.emit_theta(er, pb, &[z, a_init], &[f_int(), f_arr_int()], sp())?
                    .1[1]
            };
            let r = add_fold(&mut b, arr_out, 0)?;
            acc = b.emit_prim(er, PrimOp::Add, &[acc, r], f_int(), sp())?.1;
        }
        let (_, sa_len) = b.emit_prim(er, PrimOp::ArrayLen, &[shared_a], f_int(), sp())?;
        acc = b
            .emit_prim(er, PrimOp::Add, &[acc, sa_len], f_int(), sp())?
            .1;

        for fm in [1u8, 2, 3, 4, 5, 6, 7, 8, 10] {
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
            let (_, po) = b.emit_theta(er, pb, &[z, a0], &[f_int(), f_arr_int()], sp())?;
            let r = add_fold(&mut b, po[1], fm)?;
            acc = b.emit_prim(er, PrimOp::Add, &[acc, r], f_int(), sp())?.1;
        }

        let aff_cert = ZirInjectivityCert {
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
        let mk_spec = || ReindexEmitSpec {
            move_kind: RemapMoveKind::Repack,
            cert: aff_cert.clone(),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
            keypath: None,
        };
        let (_, mtup) = b.emit_prim(er, PrimOp::TupleMake, &[ep[3], ep[5]], f_unk(), sp())?;
        let (_, mget) = b.emit_prim(er, PrimOp::TupleGet(0), &[mtup], f_map_int(), sp())?;
        let (_, fget) = b.emit_prim(er, PrimOp::TupleGet(1), &[mtup], f_fn_int(), sp())?;
        let (_, mv_nr) = b.emit_prim(er, PrimOp::MapValues, &[mget], f_arr_int(), sp())?;
        let r0 = add_fold(&mut b, mv_nr, 0)?;
        let (_, r_bool) = b.emit_reindex(er, ep[4], ep[5], None, mk_spec(), map_bool_f, sp())?;
        let (_, mv_bl) = b.emit_prim(er, PrimOp::MapValues, &[r_bool], f_arr_int(), sp())?;
        let r1 = add_fold(&mut b, mv_bl, 0)?;
        let (_, r_pkf) = b.emit_reindex(er, ep[3], ep[5], None, mk_spec(), f_map_int(), sp())?;
        let (_, mv_pkf) = b.emit_prim(er, PrimOp::MapValues, &[r_pkf], f_arr_int(), sp())?;
        let r2 = add_fold(&mut b, mv_pkf, 0)?;
        let (_, r_nkf) = b.emit_reindex(er, ep[3], fget, None, mk_spec(), f_map_int(), sp())?;
        let (_, mv_nkf) = b.emit_prim(er, PrimOp::MapValues, &[r_nkf], f_arr_int(), sp())?;
        let r3 = add_fold(&mut b, mv_nkf, 0)?;
        let (_, mv_f3) = b.emit_prim(er, PrimOp::MapValues, &[ep[3]], f_arr_int(), sp())?;
        let r4 = add_fold(&mut b, mv_f3, 3)?;
        let (_, mv_f9) = b.emit_prim(er, PrimOp::MapValues, &[ep[3]], f_arr_int(), sp())?;
        let r5 = add_fold(&mut b, mv_f9, 9)?;
        for rv in [r0, r1, r2, r3, r4, r5] {
            acc = b.emit_prim(er, PrimOp::Add, &[acc, rv], f_int(), sp())?.1;
        }
        b.set_region_results(er, &[acc])?;

        let out = optimize_rec_fuse(&b.finish(), &interner, &RecFuseConfig::release())?;
        assert_eq!(out.stats.steps_applied, 0);
    }
    Ok(())
}
