//! Round-2 adversarial TCB regression tests for `zed-verify::rec_fuse_check`
//! covering every finding in Groups 1–4 (`1a/1b/1c`, `2a/2b`, `3a/3b/3c`, `4a/4b/4c/4d`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    ContainerFuseSubKind, RecFuseCheckError, RecFuseKind, RecFuseStep, RecFuseWitness,
    verify_rec_fuse_step,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, FuncId, LineageTransform, ModuleBuilder,
    NodeId, ParamSpec, PrimOp, RegionKind, ReindexEmitSpec, RemapMoveKind, ValueId,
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

fn aff_spec(interner: &Interner) -> ReindexEmitSpec {
    let mut cert = ZirInjectivityCert {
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
    cert.digest = alpha_hash_cert(&cert, interner);
    ReindexEmitSpec {
        move_kind: RemapMoveKind::Repack,
        cert,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
        keypath: None,
    }
}

fn add_pure_fold(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    name: &str,
    nil: SymId,
    div_in_rec: bool,
    ignore_hd: bool,
    swallow_atom: bool,
) -> Result<FuncId, Box<dyn Error>> {
    let sp2 = [ParamSpec::new(f_unk()), ParamSpec::new(f_int())];
    let (fid, rid, ps) = b.begin_function(interner.intern(name), &sp2, false, sp())?;
    let (_, is_n) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?;
    let (rr, rp) = b.create_region(RegionKind::GammaBranch, &sp2)?;
    let (_, hd) = b.emit_prim(rr, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(rr, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let na = if ignore_hd {
        let (_, c1) = b.emit_const(rr, ConstVal::Int(Int::one()), f_int(), sp())?;
        b.emit_prim(rr, PrimOp::Add, &[rp[1], c1], f_int(), sp())?.1
    } else if swallow_atom {
        let (_, isa) = b.emit_prim(rr, PrimOp::IsAnyAtom, &[hd], f_bool(), sp())?;
        let (b0, p0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
        b.set_region_results(b0, &[p0[0]])?;
        let (b1, p1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
        b.set_region_results(b1, &[p1[0]])?;
        b.emit_gamma(rr, isa, &[rp[1]], &[b0, b1], &[f_int()], sp())?
            .1[0]
    } else if div_in_rec {
        let (_, dv) = b.emit_prim(rr, PrimOp::Div, &[hd, hd], f_int(), sp())?;
        b.emit_prim(rr, PrimOp::Add, &[rp[1], dv], f_int(), sp())?.1
    } else {
        b.emit_prim(rr, PrimOp::Add, &[rp[1], hd], f_int(), sp())?.1
    };
    let (_, tc) = b.emit_apply(rr, ApplyTarget::Direct(fid), &[tl, na], &[f_int()], sp())?;
    b.set_region_results(rr, &[tc[0]])?;
    let (rb, bp) = b.create_region(RegionKind::GammaBranch, &sp2)?;
    b.set_region_results(rb, &[bp[1]])?;
    let (_, g) = b.emit_gamma(rid, is_n, &ps, &[rr, rb], &[f_int()], sp())?;
    b.set_region_results(rid, &[g[0]])?;
    Ok(fid)
}

#[test]
fn r2_group1_effects_atoms_and_intervening_compound_rejections() -> TestRes {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let err_a = interner.intern("prodErr");
    let main_sym = interner.intern("main");

    let mut b = ModuleBuilder::new();
    // Transitive impure chain: mid_imp -> leaf_imp (ApplyTarget::Indirect), plus pure leaf_pure.
    let (leaf_imp, lir, lip) = b.begin_function(
        interner.intern("leaf_imp"),
        &[ParamSpec::new(f_fn_int()), ParamSpec::new(f_int())],
        false,
        sp(),
    )?;
    let (_, lio) = b.emit_apply(lir, ApplyTarget::Indirect, &lip, &[f_int()], sp())?;
    b.set_region_results(lir, &[lio[0]])?;

    let (mid_imp, mir, mip) = b.begin_function(
        interner.intern("mid_imp"),
        &[ParamSpec::new(f_fn_int()), ParamSpec::new(f_int())],
        false,
        sp(),
    )?;
    let (_, mio) = b.emit_apply(mir, ApplyTarget::Direct(leaf_imp), &mip, &[f_int()], sp())?;
    b.set_region_results(mir, &[mio[0]])?;

    let (leaf_pure, lpr, lpp) = b.begin_function(
        interner.intern("leaf_pure"),
        &[ParamSpec::new(f_int())],
        false,
        sp(),
    )?;
    let (_, lc1) = b.emit_const(lpr, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, lpa) = b.emit_prim(lpr, PrimOp::Add, &[lpp[0], lc1], f_int(), sp())?;
    b.set_region_results(lpr, &[lpa])?;

    // Producer calling transitive impure direct callee (1a)
    let sp_cb = [ParamSpec::new(f_unk()), ParamSpec::new(f_fn_int())];
    let (p_imp, pir, pip) = b.begin_function(interner.intern("p_imp"), &sp_cb, false, sp())?;
    let (_, pi_is) = b.emit_prim(pir, PrimOp::AtomIs(nil), &[pip[0]], f_bool(), sp())?;
    let (pirr, pirp) = b.create_region(RegionKind::GammaBranch, &sp_cb)?;
    let (_, phd) = b.emit_prim(pirr, PrimOp::TupleGet(0), &[pirp[0]], f_int(), sp())?;
    let (_, ptl) = b.emit_prim(pirr, PrimOp::TupleGet(1), &[pirp[0]], f_unk(), sp())?;
    let (_, pim) = b.emit_apply(
        pirr,
        ApplyTarget::Direct(mid_imp),
        &[pirp[1], phd],
        &[f_int()],
        sp(),
    )?;
    let (_, prc) = b.emit_apply(
        pirr,
        ApplyTarget::Direct(p_imp),
        &[ptl, pirp[1]],
        &[f_unk()],
        sp(),
    )?;
    let (_, pcs) = b.emit_prim(pirr, PrimOp::TupleMake, &[pim[0], prc[0]], f_unk(), sp())?;
    b.set_region_results(pirr, &[pcs])?;
    let (pirb, _) = b.create_region(RegionKind::GammaBranch, &sp_cb)?;
    let (_, pnv) = b.emit_const(pirb, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(pirb, &[pnv])?;
    let (_, pig) = b.emit_gamma(pir, pi_is, &pip, &[pirr, pirb], &[f_unk()], sp())?;
    b.set_region_results(pir, &[pig[0]])?;

    // Producers emitting ConstVal::Atom(err_a) & PrimOp::AtomWrap(err_a) (1b) + Div producer (1c)
    let mut atom_prods = Vec::new();
    for mode in 0u8..3 {
        let (fid, rid, ps) = b.begin_function(
            interner.intern(&format!("p_atom_{mode}")),
            &[ParamSpec::new(f_unk())],
            false,
            sp(),
        )?;
        let (_, is_n) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?;
        let (rr, rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, hd) = b.emit_prim(rr, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
        let (_, tl) = b.emit_prim(rr, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
        let nh = match mode {
            0 => b.emit_const(rr, ConstVal::Atom(err_a), f_int(), sp())?.1,
            1 => {
                b.emit_prim(rr, PrimOp::AtomWrap(err_a), &[hd], f_int(), sp())?
                    .1
            }
            _ => b.emit_prim(rr, PrimOp::Div, &[hd, hd], f_int(), sp())?.1,
        };
        let (_, rc) = b.emit_apply(rr, ApplyTarget::Direct(fid), &[tl], &[f_unk()], sp())?;
        let (_, cs) = b.emit_prim(rr, PrimOp::TupleMake, &[nh, rc[0]], f_unk(), sp())?;
        b.set_region_results(rr, &[cs])?;
        let (rb, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, nv) = b.emit_const(rb, ConstVal::Atom(nil), f_unk(), sp())?;
        b.set_region_results(rb, &[nv])?;
        let (_, g) = b.emit_gamma(rid, is_n, &[ps[0]], &[rr, rb], &[f_unk()], sp())?;
        b.set_region_results(rid, &[g[0]])?;
        atom_prods.push(fid);
    }

    let f_div = add_pure_fold(&mut b, &mut interner, "f_div", nil, true, false, false)?;
    let f_ok = add_pure_fold(&mut b, &mut interner, "f_ok", nil, false, false, false)?;

    let (ef, er, ep) = b.begin_function(
        main_sym,
        &[
            ParamSpec::new(f_unk()),
            ParamSpec::new(f_fn_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_bool()),
            ParamSpec::new(f_map_int()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(ef);
    let (_, z) = b.emit_const(er, ConstVal::Int(Int::zero()), f_int(), sp())?;

    // (1a) Transitive impure producer -> ImpureReorderForbidden
    let (pc_imp, po_imp) = b.emit_apply(
        er,
        ApplyTarget::Direct(p_imp),
        &[ep[0], ep[1]],
        &[f_unk()],
        sp(),
    )?;
    let (cc_imp, co_imp) = b.emit_apply(
        er,
        ApplyTarget::Direct(f_ok),
        &[po_imp[0], z],
        &[f_int()],
        sp(),
    )?;

    // (1b) Atom const & AtomWrap producers with MayFailPure f_div -> FailureOrderViolation
    let (pc_a0, po_a0) = b.emit_apply(
        er,
        ApplyTarget::Direct(atom_prods[0]),
        &[ep[0]],
        &[f_unk()],
        sp(),
    )?;
    let (cc_a0, co_a0) = b.emit_apply(
        er,
        ApplyTarget::Direct(f_div),
        &[po_a0[0], co_imp[0]],
        &[f_int()],
        sp(),
    )?;
    let (pc_a1, po_a1) = b.emit_apply(
        er,
        ApplyTarget::Direct(atom_prods[1]),
        &[ep[0]],
        &[f_unk()],
        sp(),
    )?;
    let (cc_a1, co_a1) = b.emit_apply(
        er,
        ApplyTarget::Direct(f_div),
        &[po_a1[0], co_a0[0]],
        &[f_int()],
        sp(),
    )?;

    // (1c) Intervening Gamma(mid_imp) -> ImpureReorderForbidden; intervening Gamma(Div) & Theta(Div) -> FailureOrderViolation
    let (pc_gi, po_gi) = b.emit_apply(
        er,
        ApplyTarget::Direct(atom_prods[2]),
        &[ep[0]],
        &[f_unk()],
        sp(),
    )?;
    let (ig0, ip0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, igc) = b.emit_apply(
        ig0,
        ApplyTarget::Direct(mid_imp),
        &[ep[1], ip0[0]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(ig0, &[igc[0]])?;
    let (ig1, ip1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    b.set_region_results(ig1, &[ip1[0]])?;
    let (_, igo) = b.emit_gamma(er, ep[3], &[co_a1[0]], &[ig0, ig1], &[f_int()], sp())?;
    let (cc_gi, co_gi) = b.emit_apply(
        er,
        ApplyTarget::Direct(f_ok),
        &[po_gi[0], igo[0]],
        &[f_int()],
        sp(),
    )?;

    let (pc_gd, po_gd) = b.emit_apply(
        er,
        ApplyTarget::Direct(atom_prods[2]),
        &[ep[0]],
        &[f_unk()],
        sp(),
    )?;
    let (dg0, dp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, dgd) = b.emit_prim(dg0, PrimOp::Div, &[dp0[0], ep[2]], f_int(), sp())?;
    b.set_region_results(dg0, &[dgd])?;
    let (dg1, dp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    b.set_region_results(dg1, &[dp1[0]])?;
    let (_, dgo) = b.emit_gamma(er, ep[3], &[co_gi[0]], &[dg0, dg1], &[f_int()], sp())?;
    let (cc_gd, co_gd) = b.emit_apply(
        er,
        ApplyTarget::Direct(f_ok),
        &[po_gd[0], dgo[0]],
        &[f_int()],
        sp(),
    )?;

    let (pc_td, po_td) = b.emit_apply(
        er,
        ApplyTarget::Direct(atom_prods[2]),
        &[ep[0]],
        &[f_unk()],
        sp(),
    )?;
    let (itb, itp) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int())])?;
    let (_, itd) = b.emit_prim(itb, PrimOp::Div, &[itp[0], ep[2]], f_int(), sp())?;
    let (_, itc) = b.emit_const(itb, ConstVal::Bool(false), f_bool(), sp())?;
    b.set_region_results(itb, &[itc, itd])?;
    let (_, ito) = b.emit_theta(er, itb, &[co_gd[0]], &[f_int()], sp())?;
    let (cc_td, co_td) = b.emit_apply(
        er,
        ApplyTarget::Direct(f_ok),
        &[po_td[0], ito[0]],
        &[f_int()],
        sp(),
    )?;

    // (1a/1b) Reindex key_fn: calls mid_imp (Impure), leaf_pure (MayFailPure), Const(Atom), AtomWrap
    let mut rx_cases = Vec::new();
    let mut acc = co_td[0];
    let bsp = [
        ParamSpec::new(f_arr_int()),
        ParamSpec::new(f_int()),
        ParamSpec::new(f_int()),
    ];
    for mode in 0u8..4 {
        let kparams = if mode == 0 {
            vec![ParamSpec::new(f_int()), ParamSpec::new(f_fn_int())]
        } else {
            vec![ParamSpec::new(f_int())]
        };
        let (kfr, kfp) = b.create_region(RegionKind::Lambda, &kparams)?;
        let kv = match mode {
            0 => {
                b.emit_apply(
                    kfr,
                    ApplyTarget::Direct(mid_imp),
                    &[kfp[1], kfp[0]],
                    &[f_int()],
                    sp(),
                )?
                .1[0]
            }
            1 => {
                b.emit_apply(
                    kfr,
                    ApplyTarget::Direct(leaf_pure),
                    &[kfp[0]],
                    &[f_int()],
                    sp(),
                )?
                .1[0]
            }
            2 => b.emit_const(kfr, ConstVal::Atom(err_a), f_int(), sp())?.1,
            _ => {
                b.emit_prim(kfr, PrimOp::AtomWrap(err_a), &[kfp[0]], f_int(), sp())?
                    .1
            }
        };
        b.set_region_results(kfr, &[kv])?;
        let caps = if mode == 0 { &[ep[1]][..] } else { &[][..] };
        let (_, kf) = b.emit_lambda(er, kfr, 1, 1, caps, f_fn_int(), sp())?;
        let (rn, rm) =
            b.emit_reindex(er, ep[4], kf, None, aff_spec(&interner), f_map_int(), sp())?;
        let (mvn, mv) = b.emit_prim(er, PrimOp::MapValues, &[rm], f_arr_int(), sp())?;
        let (_, lv) = b.emit_prim(er, PrimOp::ArrayLen, &[mv], f_int(), sp())?;
        let (_, gt) = b.emit_prim(er, PrimOp::Gt, &[lv, z], f_bool(), sp())?;
        let (eb, ebp) = b.create_region(RegionKind::GammaBranch, &bsp)?;
        b.set_region_results(eb, &[ebp[2]])?;
        let (rb, rbp) = b.create_region(RegionKind::GammaBranch, &bsp)?;
        let (_, i0) = b.emit_const(rb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (tb, tbp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, el) = b.emit_prim(tb, PrimOp::ArrayGet, &[rbp[0], tbp[0]], f_int(), sp())?;
        let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tbp[1], el], f_int(), sp())?;
        let (_, o1) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tbp[0], o1], f_int(), sp())?;
        let (_, ct) = b.emit_prim(tb, PrimOp::Lt, &[ni, rbp[1]], f_bool(), sp())?;
        b.set_region_results(tb, &[ct, ni, na])?;
        let (_, to) = b.emit_theta(rb, tb, &[i0, rbp[2]], &[f_int(), f_int()], sp())?;
        b.set_region_results(rb, &[to[1]])?;
        let (gn, go) = b.emit_gamma(er, gt, &[mv, lv, z], &[eb, rb], &[f_int()], sp())?;
        acc = b
            .emit_prim(er, PrimOp::Add, &[acc, go[0]], f_int(), sp())?
            .1;
        rx_cases.push((mode, rn, mvn, rm, gn));
    }
    b.set_region_results(er, &[acc])?;
    let m = b.finish();
    let d = alpha_hash_module(&m, &interner)?;

    let mk_df = |pf: FuncId, cf: FuncId, pc: NodeId, cc: NodeId, mv: ValueId| RecFuseStep {
        kind: RecFuseKind::RecDeforest,
        before_step_digest: d,
        after_step_digest: d,
        witness: RecFuseWitness::RecDeforest {
            caller_func: ef,
            caller_region: er,
            producer_func: pf,
            consumer_func: cf,
            producer_call: pc,
            consumer_call: cc,
            intermediate_value: mv,
            consumer_list_slot: 0,
            fused_theta: cc,
            deforested_allocs: 1,
        },
    };
    assert!(matches!(
        verify_rec_fuse_step(
            &m,
            &m,
            &mk_df(p_imp, f_ok, pc_imp, cc_imp, po_imp[0]),
            &interner
        ),
        Err(RecFuseCheckError::ImpureReorderForbidden { .. })
    ));
    assert!(matches!(
        verify_rec_fuse_step(
            &m,
            &m,
            &mk_df(atom_prods[0], f_div, pc_a0, cc_a0, po_a0[0]),
            &interner
        ),
        Err(RecFuseCheckError::FailureOrderViolation { .. })
    ));
    assert!(matches!(
        verify_rec_fuse_step(
            &m,
            &m,
            &mk_df(atom_prods[1], f_div, pc_a1, cc_a1, po_a1[0]),
            &interner
        ),
        Err(RecFuseCheckError::FailureOrderViolation { .. })
    ));
    assert!(matches!(
        verify_rec_fuse_step(
            &m,
            &m,
            &mk_df(atom_prods[2], f_ok, pc_gi, cc_gi, po_gi[0]),
            &interner
        ),
        Err(RecFuseCheckError::ImpureReorderForbidden { .. })
    ));
    assert!(matches!(
        verify_rec_fuse_step(
            &m,
            &m,
            &mk_df(atom_prods[2], f_ok, pc_gd, cc_gd, po_gd[0]),
            &interner
        ),
        Err(RecFuseCheckError::FailureOrderViolation { .. })
    ));
    assert!(matches!(
        verify_rec_fuse_step(
            &m,
            &m,
            &mk_df(atom_prods[2], f_ok, pc_td, cc_td, po_td[0]),
            &interner
        ),
        Err(RecFuseCheckError::FailureOrderViolation { .. })
    ));

    for (mode, rn, mvn, rm, gn) in rx_cases {
        let st = RecFuseStep {
            kind: RecFuseKind::RecContainerFuse,
            before_step_digest: d,
            after_step_digest: d,
            witness: RecFuseWitness::RecContainerFuse {
                sub_kind: ContainerFuseSubKind::ReindexMapFold,
                caller_func: ef,
                caller_region: er,
                producer_node: rn,
                consumer_node: mvn,
                intermediate_value: rm,
                aux_node: Some(gn),
                fused_node: mvn,
                is_affine_layout: true,
                uses_linear_stride: true,
                deforested_allocs: 1,
            },
        };
        let r = verify_rec_fuse_step(&m, &m, &st, &interner);
        if mode == 0 {
            assert!(matches!(
                r,
                Err(RecFuseCheckError::ImpureReorderForbidden { .. })
            ));
        } else {
            assert!(matches!(
                r,
                Err(RecFuseCheckError::FailureOrderViolation { .. })
            ));
        }
    }
    Ok(())
}

#[test]
fn r2_group2_and_group3_strictness_postcall_and_dropped_nodes_rejections() -> TestRes {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let main_sym = interner.intern("main");

    let mut b = ModuleBuilder::new();
    // MayFailPure producer (pre-call Div)
    let (p_div, pdr, pdp) = b.begin_function(
        interner.intern("p_div"),
        &[ParamSpec::new(f_unk())],
        false,
        sp(),
    )?;
    let (_, pdis) = b.emit_prim(pdr, PrimOp::AtomIs(nil), &[pdp[0]], f_bool(), sp())?;
    let (pdrr, pdrp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, pdh) = b.emit_prim(pdrr, PrimOp::TupleGet(0), &[pdrp[0]], f_int(), sp())?;
    let (_, pdt) = b.emit_prim(pdrr, PrimOp::TupleGet(1), &[pdrp[0]], f_unk(), sp())?;
    let (_, pdv) = b.emit_prim(pdrr, PrimOp::Div, &[pdh, pdh], f_int(), sp())?;
    let (_, pdrc) = b.emit_apply(pdrr, ApplyTarget::Direct(p_div), &[pdt], &[f_unk()], sp())?;
    let (_, pdc) = b.emit_prim(pdrr, PrimOp::TupleMake, &[pdv, pdrc[0]], f_unk(), sp())?;
    b.set_region_results(pdrr, &[pdc])?;
    let (pdrb, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, pdn) = b.emit_const(pdrb, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(pdrb, &[pdn])?;
    let (_, pdg) = b.emit_gamma(pdr, pdis, &[pdp[0]], &[pdrr, pdrb], &[f_unk()], sp())?;
    b.set_region_results(pdr, &[pdg[0]])?;

    // (2b) Producer with Div AFTER recursive call in rec_br
    let (p_post, ppr, ppp) = b.begin_function(
        interner.intern("p_post"),
        &[ParamSpec::new(f_unk())],
        false,
        sp(),
    )?;
    let (_, ppis) = b.emit_prim(ppr, PrimOp::AtomIs(nil), &[ppp[0]], f_bool(), sp())?;
    let (pprr, pprp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, pph) = b.emit_prim(pprr, PrimOp::TupleGet(0), &[pprp[0]], f_int(), sp())?;
    let (_, ppt) = b.emit_prim(pprr, PrimOp::TupleGet(1), &[pprp[0]], f_unk(), sp())?;
    let (_, pprc) = b.emit_apply(pprr, ApplyTarget::Direct(p_post), &[ppt], &[f_unk()], sp())?;
    let (_, ppdv) = b.emit_prim(pprr, PrimOp::Div, &[pph, pph], f_int(), sp())?;
    let (_, ppc) = b.emit_prim(pprr, PrimOp::TupleMake, &[ppdv, pprc[0]], f_unk(), sp())?;
    b.set_region_results(pprr, &[ppc])?;
    let (pprb, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, ppn) = b.emit_const(pprb, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(pprb, &[ppn])?;
    let (_, ppg) = b.emit_gamma(ppr, ppis, &[ppp[0]], &[pprr, pprb], &[f_unk()], sp())?;
    b.set_region_results(ppr, &[ppg[0]])?;

    // (3a) Producer with extra Div node in base_br (base_br.nodes.len() == 2)
    let (p_ebase, ebr, ebp) = b.begin_function(
        interner.intern("p_ebase"),
        &[ParamSpec::new(f_unk())],
        false,
        sp(),
    )?;
    let (_, ebis) = b.emit_prim(ebr, PrimOp::AtomIs(nil), &[ebp[0]], f_bool(), sp())?;
    let (ebrr, ebrp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, ebh) = b.emit_prim(ebrr, PrimOp::TupleGet(0), &[ebrp[0]], f_int(), sp())?;
    let (_, ebt) = b.emit_prim(ebrr, PrimOp::TupleGet(1), &[ebrp[0]], f_unk(), sp())?;
    let (_, ebrc) = b.emit_apply(ebrr, ApplyTarget::Direct(p_ebase), &[ebt], &[f_unk()], sp())?;
    let (_, ebc) = b.emit_prim(ebrr, PrimOp::TupleMake, &[ebh, ebrc[0]], f_unk(), sp())?;
    b.set_region_results(ebrr, &[ebc])?;
    let (ebrb, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, ez) = b.emit_const(ebrb, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let _ = b.emit_prim(ebrb, PrimOp::Div, &[ez, ez], f_int(), sp())?;
    let (_, ebn) = b.emit_const(ebrb, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(ebrb, &[ebn])?;
    let (_, ebg) = b.emit_gamma(ebr, ebis, &[ebp[0]], &[ebrr, ebrb], &[f_unk()], sp())?;
    b.set_region_results(ebr, &[ebg[0]])?;

    // (2a) Consumers ignoring hd / atom-swallowing + stage2 ignoring hd
    let f_ign = add_pure_fold(&mut b, &mut interner, "f_ign", nil, false, true, false)?;
    let f_swl = add_pure_fold(&mut b, &mut interner, "f_swl", nil, false, false, true)?;
    let f_ok = add_pure_fold(&mut b, &mut interner, "f_ok2", nil, false, false, false)?;

    // (2a) Stage2 ignoring hd (returns const 42) + (3b) Stage2 with extra pre-Gamma node + (3c) Stage2 capturing pred
    let mut bad_s2s = Vec::new();
    for mode in 0u8..3 {
        let (fid, rid, ps) = b.begin_function(
            interner.intern(&format!("s2_bad_{mode}")),
            &[ParamSpec::new(f_unk())],
            false,
            sp(),
        )?;
        if mode == 1 {
            let (_, c7) = b.emit_const(rid, ConstVal::Int(Int::from(7)), f_int(), sp())?;
            let _ = b.emit_prim(rid, PrimOp::Add, &[c7, c7], f_int(), sp())?;
        }
        let (_, is_n) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?;
        let (rr, rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, hd) = b.emit_prim(rr, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
        let (_, tl) = b.emit_prim(rr, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
        if mode == 2 {
            let _ = b.emit_prim(rr, PrimOp::Not, &[is_n], f_bool(), sp())?;
        }
        let nh = if mode == 0 {
            b.emit_const(rr, ConstVal::Int(Int::from(42)), f_int(), sp())?
                .1
        } else {
            hd
        };
        let (_, rc) = b.emit_apply(rr, ApplyTarget::Direct(fid), &[tl], &[f_unk()], sp())?;
        let (_, cs) = b.emit_prim(rr, PrimOp::TupleMake, &[nh, rc[0]], f_unk(), sp())?;
        b.set_region_results(rr, &[cs])?;
        let (rb, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, nv) = b.emit_const(rb, ConstVal::Atom(nil), f_unk(), sp())?;
        b.set_region_results(rb, &[nv])?;
        let (_, g) = b.emit_gamma(rid, is_n, &[ps[0]], &[rr, rb], &[f_unk()], sp())?;
        b.set_region_results(rid, &[g[0]])?;
        bad_s2s.push(fid);
    }

    // (3b) Fold with extra pre-Gamma node; (3c) Fold with 3 g_fwds; (3c) Fold capturing body.params[1]
    let mut bad_folds = Vec::new();
    for mode in 0u8..3 {
        let sp2 = [ParamSpec::new(f_unk()), ParamSpec::new(f_int())];
        let (fid, rid, ps) =
            b.begin_function(interner.intern(&format!("f_bad_{mode}")), &sp2, false, sp())?;
        let extra = if mode == 0 || mode == 1 {
            Some(
                b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?
                    .1,
            )
        } else {
            None
        };
        let (_, is_n) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?;
        let (fwds, fsp): (Vec<ValueId>, Vec<ParamSpec>) = if mode == 1 {
            (
                vec![ps[0], ps[1], extra.unwrap_or(ps[1])],
                vec![
                    ParamSpec::new(f_unk()),
                    ParamSpec::new(f_int()),
                    ParamSpec::new(f_int()),
                ],
            )
        } else {
            (vec![ps[0], ps[1]], sp2.to_vec())
        };
        let (rr, rp) = b.create_region(RegionKind::GammaBranch, &fsp)?;
        let (_, hd) = b.emit_prim(rr, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
        let (_, tl) = b.emit_prim(rr, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
        let acc_in = if mode == 2 { ps[1] } else { rp[1] };
        let (_, na) = b.emit_prim(rr, PrimOp::Add, &[acc_in, hd], f_int(), sp())?;
        let (_, tc) = b.emit_apply(rr, ApplyTarget::Direct(fid), &[tl, na], &[f_int()], sp())?;
        b.set_region_results(rr, &[tc[0]])?;
        let (rb, bp) = b.create_region(RegionKind::GammaBranch, &fsp)?;
        b.set_region_results(rb, &[bp[1]])?;
        let (_, g) = b.emit_gamma(rid, is_n, &fwds, &[rr, rb], &[f_int()], sp())?;
        b.set_region_results(rid, &[g[0]])?;
        bad_folds.push(fid);
    }

    let (ef, er, ep) = b.begin_function(main_sym, &[ParamSpec::new(f_unk())], true, sp())?;
    b.set_entry(ef);
    let (_, z) = b.emit_const(er, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let mut acc = z;
    let mut df_cases = Vec::new();
    for (pf, cf, expect_fo) in [
        (p_div, f_ign, true),
        (p_div, f_swl, true),
        (p_post, f_ok, true),
        (p_ebase, f_ok, false),
        (p_div, bad_folds[0], false),
        (p_div, bad_folds[1], false),
        (p_div, bad_folds[2], false),
    ] {
        let (pn, po) = b.emit_apply(er, ApplyTarget::Direct(pf), &[ep[0]], &[f_unk()], sp())?;
        let (cn, co) =
            b.emit_apply(er, ApplyTarget::Direct(cf), &[po[0], acc], &[f_int()], sp())?;
        acc = co[0];
        df_cases.push((pf, cf, pn, cn, po[0], expect_fo));
    }
    let mut s2_cases = Vec::new();
    let mut last_l = ep[0];
    for (idx, &sf) in bad_s2s.iter().enumerate() {
        let (pn, po) = b.emit_apply(er, ApplyTarget::Direct(p_div), &[ep[0]], &[f_unk()], sp())?;
        let (cn, co) = b.emit_apply(er, ApplyTarget::Direct(sf), &[po[0]], &[f_unk()], sp())?;
        last_l = b
            .emit_prim(er, PrimOp::TupleMake, &[last_l, co[0]], f_unk(), sp())?
            .1;
        s2_cases.push((idx, sf, pn, cn, po[0]));
    }
    let (_, out) = b.emit_prim(er, PrimOp::TupleMake, &[acc, last_l], f_unk(), sp())?;
    b.set_region_results(er, &[out])?;
    let m = b.finish();
    let d = alpha_hash_module(&m, &interner)?;

    for (pf, cf, pn, cn, mv, expect_fo) in df_cases {
        let st = RecFuseStep {
            kind: RecFuseKind::RecDeforest,
            before_step_digest: d,
            after_step_digest: d,
            witness: RecFuseWitness::RecDeforest {
                caller_func: ef,
                caller_region: er,
                producer_func: pf,
                consumer_func: cf,
                producer_call: pn,
                consumer_call: cn,
                intermediate_value: mv,
                consumer_list_slot: 0,
                fused_theta: cn,
                deforested_allocs: 1,
            },
        };
        let res = verify_rec_fuse_step(&m, &m, &st, &interner);
        if expect_fo {
            assert!(matches!(
                res,
                Err(RecFuseCheckError::FailureOrderViolation { .. })
            ));
        } else {
            assert!(res.is_err());
        }
    }
    for (idx, sf, pn, cn, mv) in s2_cases {
        let st = RecFuseStep {
            kind: RecFuseKind::TrmcStageFuse,
            before_step_digest: d,
            after_step_digest: d,
            witness: RecFuseWitness::TrmcStageFuse {
                caller_func: ef,
                caller_region: er,
                stage1_func: p_div,
                stage2_func: sf,
                stage1_call: pn,
                stage2_call: cn,
                intermediate_value: mv,
                hole_field_index: 1,
                fused_theta: cn,
                deforested_allocs: 1,
            },
        };
        let res = verify_rec_fuse_step(&m, &m, &st, &interner);
        if idx == 0 {
            assert!(matches!(
                res,
                Err(RecFuseCheckError::FailureOrderViolation { .. })
            ));
        } else {
            assert!(matches!(
                res,
                Err(RecFuseCheckError::InvalidTrmcLinearity { .. })
            ));
        }
    }
    Ok(())
}
