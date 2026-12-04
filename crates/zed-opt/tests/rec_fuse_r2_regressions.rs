//! Round-2 soundness regression & real Cranelift JIT parity tests for `zed-opt::rec_fuse`
//! covering every finding in Groups 1–4 (`1a/1b/1c`, `2a/2b`, `3a/3b/3c`, `4a/4b/4c/4d`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, rt_owned};
use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_opt::{RecFuseConfig, optimize_rec_fuse};
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_verify::verify_rec_fuse_cert;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, FuncId, LineageTransform, ModuleBuilder,
    ModuleRcPlan, ParamSpec, PrimOp, RegionKind, ReindexEmitSpec, RemapMoveKind,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirType, ZirWitnessDetail, alpha_hash_cert, plan_module_rc, validate_module,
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

fn eval_jit(
    module: &ZirModule,
    rc: &ModuleRcPlan,
    atoms: AtomTable,
    enable_proof_opts: bool,
    arg: i64,
) -> Result<String, Box<dyn Error>> {
    validate_module(module)?;
    let jit = JitModule::compile(
        module,
        rc,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts,
            atoms,
        },
    )?;
    let mut ctx = RtContext::default();
    let entry = module.entry.ok_or("module missing entry")?;
    let aw = OwnedWord::int(arg);
    let out = jit.call_func_owned(entry, &mut ctx, &[&aw])?;
    let text = rt_owned::format_word_ref_canonical(&ctx, out.as_ref(&ctx.heap)?)?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak in JIT execution");
    Ok(text)
}

fn add_fold(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    name: &str,
    nil: SymId,
    div_in_rec: bool,
    ignore_hd: bool,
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
    } else if div_in_rec {
        let (_, c10) = b.emit_const(rr, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (_, dv) = b.emit_prim(rr, PrimOp::Div, &[c10, hd], f_int(), sp())?;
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
fn r2_opt_group1_to_group4_refusals_match_tcb_verifier() -> TestRes {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let err_a = interner.intern("prodErr");
    let main_sym = interner.intern("main");

    // 1. Groups 1a/1b/1c + 2a/2b + 3a/3b/3c: all unsound fusion candidates MUST refuse (0 steps).
    {
        let mut b = ModuleBuilder::new();
        // (1a) Transitive impure callee chain mid_imp -> leaf_imp (Indirect) + pure leaf_pure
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

        // Transitive impure TRMC producer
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

        // Producers: 0=Atom const (1b), 1=AtomWrap (1b), 2=pre-call Div, 3=post-call Div (2b), 4=extra base node (3a)
        let mut prods = Vec::new();
        for mode in 0u8..5 {
            let (fid, rid, ps) = b.begin_function(
                interner.intern(&format!("p_{mode}")),
                &[ParamSpec::new(f_unk())],
                false,
                sp(),
            )?;
            let (_, is_n) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?;
            let (rr, rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
            let (_, hd) = b.emit_prim(rr, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
            let (_, tl) = b.emit_prim(rr, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
            let cs = if mode == 3 {
                let (_, rc) =
                    b.emit_apply(rr, ApplyTarget::Direct(fid), &[tl], &[f_unk()], sp())?;
                let (_, dv) = b.emit_prim(rr, PrimOp::Div, &[hd, hd], f_int(), sp())?;
                b.emit_prim(rr, PrimOp::TupleMake, &[dv, rc[0]], f_unk(), sp())?
                    .1
            } else {
                let nh = match mode {
                    0 => b.emit_const(rr, ConstVal::Atom(err_a), f_int(), sp())?.1,
                    1 => {
                        b.emit_prim(rr, PrimOp::AtomWrap(err_a), &[hd], f_int(), sp())?
                            .1
                    }
                    2 => b.emit_prim(rr, PrimOp::Div, &[hd, hd], f_int(), sp())?.1,
                    _ => hd,
                };
                let (_, rc) =
                    b.emit_apply(rr, ApplyTarget::Direct(fid), &[tl], &[f_unk()], sp())?;
                b.emit_prim(rr, PrimOp::TupleMake, &[nh, rc[0]], f_unk(), sp())?
                    .1
            };
            b.set_region_results(rr, &[cs])?;
            let (rb, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
            if mode == 4 {
                let (_, c0) = b.emit_const(rb, ConstVal::Int(Int::zero()), f_int(), sp())?;
                let _ = b.emit_prim(rb, PrimOp::Add, &[c0, c0], f_int(), sp())?;
            }
            let (_, nv) = b.emit_const(rb, ConstVal::Atom(nil), f_unk(), sp())?;
            b.set_region_results(rb, &[nv])?;
            let (_, g) = b.emit_gamma(rid, is_n, &[ps[0]], &[rr, rb], &[f_unk()], sp())?;
            b.set_region_results(rid, &[g[0]])?;
            prods.push(fid);
        }

        let f_ok = add_fold(&mut b, &mut interner, "f_ok", nil, false, false)?;
        let f_div = add_fold(&mut b, &mut interner, "f_div", nil, true, false)?;
        let f_ign = add_fold(&mut b, &mut interner, "f_ign", nil, false, true)?;

        // (3b) Fold with extra pre-Gamma node; (3c) Fold with 3 g_fwds; (2a/3b/3c) bad stage2s
        let sp2 = [ParamSpec::new(f_unk()), ParamSpec::new(f_int())];
        let (f_pre, fpr, fpp) = b.begin_function(interner.intern("f_pre"), &sp2, false, sp())?;
        let (_, fc1) = b.emit_const(fpr, ConstVal::Int(Int::one()), f_int(), sp())?;
        let _ = b.emit_prim(fpr, PrimOp::Add, &[fc1, fpp[1]], f_int(), sp())?;
        let (_, fpis) = b.emit_prim(fpr, PrimOp::AtomIs(nil), &[fpp[0]], f_bool(), sp())?;
        let (fprr, fprp) = b.create_region(RegionKind::GammaBranch, &sp2)?;
        let (_, fphd) = b.emit_prim(fprr, PrimOp::TupleGet(0), &[fprp[0]], f_int(), sp())?;
        let (_, fptl) = b.emit_prim(fprr, PrimOp::TupleGet(1), &[fprp[0]], f_unk(), sp())?;
        let (_, fpna) = b.emit_prim(fprr, PrimOp::Add, &[fprp[1], fphd], f_int(), sp())?;
        let (_, fptc) = b.emit_apply(
            fprr,
            ApplyTarget::Direct(f_pre),
            &[fptl, fpna],
            &[f_int()],
            sp(),
        )?;
        b.set_region_results(fprr, &[fptc[0]])?;
        let (fprb, fpbp) = b.create_region(RegionKind::GammaBranch, &sp2)?;
        b.set_region_results(fprb, &[fpbp[1]])?;
        let (_, fpg) = b.emit_gamma(fpr, fpis, &fpp, &[fprr, fprb], &[f_int()], sp())?;
        b.set_region_results(fpr, &[fpg[0]])?;

        let (s2_ign, s2r, s2p) = b.begin_function(
            interner.intern("s2_ign"),
            &[ParamSpec::new(f_unk())],
            false,
            sp(),
        )?;
        let (_, s2is) = b.emit_prim(s2r, PrimOp::AtomIs(nil), &[s2p[0]], f_bool(), sp())?;
        let (s2rr, s2rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let _ = b.emit_prim(s2rr, PrimOp::TupleGet(0), &[s2rp[0]], f_int(), sp())?;
        let (_, s2tl) = b.emit_prim(s2rr, PrimOp::TupleGet(1), &[s2rp[0]], f_unk(), sp())?;
        let (_, c42) = b.emit_const(s2rr, ConstVal::Int(Int::from(42)), f_int(), sp())?;
        let (_, s2rc) =
            b.emit_apply(s2rr, ApplyTarget::Direct(s2_ign), &[s2tl], &[f_unk()], sp())?;
        let (_, s2c) = b.emit_prim(s2rr, PrimOp::TupleMake, &[c42, s2rc[0]], f_unk(), sp())?;
        b.set_region_results(s2rr, &[s2c])?;
        let (s2rb, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, s2n) = b.emit_const(s2rb, ConstVal::Atom(nil), f_unk(), sp())?;
        b.set_region_results(s2rb, &[s2n])?;
        let (_, s2g) = b.emit_gamma(s2r, s2is, &[s2p[0]], &[s2rr, s2rb], &[f_unk()], sp())?;
        b.set_region_results(s2r, &[s2g[0]])?;

        let (s2_pre, s3r, s3p) = b.begin_function(
            interner.intern("s2_pre"),
            &[ParamSpec::new(f_unk())],
            false,
            sp(),
        )?;
        let (_, s3x) = b.emit_const(s3r, ConstVal::Int(Int::from(7)), f_int(), sp())?;
        let _ = b.emit_prim(s3r, PrimOp::Add, &[s3x, s3x], f_int(), sp())?;
        let (_, s3is) = b.emit_prim(s3r, PrimOp::AtomIs(nil), &[s3p[0]], f_bool(), sp())?;
        let (s3rr, s3rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, s3hd) = b.emit_prim(s3rr, PrimOp::TupleGet(0), &[s3rp[0]], f_int(), sp())?;
        let (_, s3tl) = b.emit_prim(s3rr, PrimOp::TupleGet(1), &[s3rp[0]], f_unk(), sp())?;
        let (_, s3rc) =
            b.emit_apply(s3rr, ApplyTarget::Direct(s2_pre), &[s3tl], &[f_unk()], sp())?;
        let (_, s3c) = b.emit_prim(s3rr, PrimOp::TupleMake, &[s3hd, s3rc[0]], f_unk(), sp())?;
        b.set_region_results(s3rr, &[s3c])?;
        let (s3rb, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, s3n) = b.emit_const(s3rb, ConstVal::Atom(nil), f_unk(), sp())?;
        b.set_region_results(s3rb, &[s3n])?;
        let (_, s3g) = b.emit_gamma(s3r, s3is, &[s3p[0]], &[s3rr, s3rb], &[f_unk()], sp())?;
        b.set_region_results(s3r, &[s3g[0]])?;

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
        let (_, pi_o) = b.emit_apply(
            er,
            ApplyTarget::Direct(p_imp),
            &[ep[0], ep[1]],
            &[f_unk()],
            sp(),
        )?;
        let (_, c0) = b.emit_apply(
            er,
            ApplyTarget::Direct(f_ok),
            &[pi_o[0], z],
            &[f_int()],
            sp(),
        )?;
        let mut acc = c0[0];
        for (pf, cf) in [
            (prods[0], f_div),
            (prods[1], f_div),
            (prods[2], f_ign),
            (prods[3], f_ok),
            (prods[4], f_ok),
            (prods[2], f_pre),
        ] {
            let (_, po) = b.emit_apply(er, ApplyTarget::Direct(pf), &[ep[0]], &[f_unk()], sp())?;
            let (_, co) =
                b.emit_apply(er, ApplyTarget::Direct(cf), &[po[0], acc], &[f_int()], sp())?;
            acc = co[0];
        }
        // (1c) Intervening Gamma(mid_imp) and Gamma(Div) between MayFailPure prods[2] and f_ok
        let (_, po_i) = b.emit_apply(
            er,
            ApplyTarget::Direct(prods[2]),
            &[ep[0]],
            &[f_unk()],
            sp(),
        )?;
        let (ig0, ip0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
        let (_, igm) = b.emit_apply(
            ig0,
            ApplyTarget::Direct(mid_imp),
            &[ep[1], ip0[0]],
            &[f_int()],
            sp(),
        )?;
        b.set_region_results(ig0, &[igm[0]])?;
        let (ig1, ip1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
        b.set_region_results(ig1, &[ip1[0]])?;
        let (_, igo) = b.emit_gamma(er, ep[3], &[acc], &[ig0, ig1], &[f_int()], sp())?;
        let (_, ci) = b.emit_apply(
            er,
            ApplyTarget::Direct(f_ok),
            &[po_i[0], igo[0]],
            &[f_int()],
            sp(),
        )?;
        acc = ci[0];

        // (2a/3b) TrmcStageFuse refusals
        let (_, ps2a) = b.emit_apply(
            er,
            ApplyTarget::Direct(prods[2]),
            &[ep[0]],
            &[f_unk()],
            sp(),
        )?;
        let (_, s2ao) = b.emit_apply(
            er,
            ApplyTarget::Direct(s2_ign),
            &[ps2a[0]],
            &[f_unk()],
            sp(),
        )?;
        let (_, ps2b) = b.emit_apply(
            er,
            ApplyTarget::Direct(prods[2]),
            &[ep[0]],
            &[f_unk()],
            sp(),
        )?;
        let (_, s2bo) = b.emit_apply(
            er,
            ApplyTarget::Direct(s2_pre),
            &[ps2b[0]],
            &[f_unk()],
            sp(),
        )?;

        // (1a/1b/4a/4b/4c) Stream & Reindex refusals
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
            let (_, rm) =
                b.emit_reindex(er, ep[4], kf, None, aff_spec(&interner), f_map_int(), sp())?;
            let (_, mv) = b.emit_prim(er, PrimOp::MapValues, &[rm], f_arr_int(), sp())?;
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
            let (_, go) = b.emit_gamma(er, gt, &[mv, lv, z], &[eb, rb], &[f_int()], sp())?;
            acc = b
                .emit_prim(er, PrimOp::Add, &[acc, go[0]], f_int(), sp())?
                .1;
        }
        // (4a/4b/4c/2a) Stream refusals: sibling use, push_out read, CSE Const(1), MayFailPure stream + length fold
        for smode in 0u8..4 {
            let (_, a0) = b.emit_prim(er, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
            let (pb, pp) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
            )?;
            let (_, o1) = b.emit_const(pb, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, ni) = b.emit_prim(pb, PrimOp::Add, &[pp[0], o1], f_int(), sp())?;
            let el = if smode == 3 {
                b.emit_prim(pb, PrimOp::Div, &[ni, ep[2]], f_int(), sp())?.1
            } else {
                ni
            };
            let (_, psh) = b.emit_prim(pb, PrimOp::ArrayPush, &[pp[1], el], f_arr_int(), sp())?;
            let lim_in = if smode == 1 {
                b.emit_prim(pb, PrimOp::ArrayLen, &[psh], f_int(), sp())?.1
            } else {
                ni
            };
            let (_, ct) = b.emit_prim(pb, PrimOp::Lt, &[lim_in, ep[2]], f_bool(), sp())?;
            b.set_region_results(pb, &[ct, ni, psh])?;
            let (_, po) = b.emit_theta(er, pb, &[z, a0], &[f_int(), f_arr_int()], sp())?;
            if smode == 0 {
                acc = b
                    .emit_prim(er, PrimOp::Add, &[acc, po[0]], f_int(), sp())?
                    .1;
            }
            let (_, lv) = b.emit_prim(er, PrimOp::ArrayLen, &[po[1]], f_int(), sp())?;
            let (_, gt) = b.emit_prim(er, PrimOp::Gt, &[lv, z], f_bool(), sp())?;
            let (eb, ebp) = b.create_region(RegionKind::GammaBranch, &bsp)?;
            b.set_region_results(eb, &[ebp[2]])?;
            let (rb, rbp) = b.create_region(RegionKind::GammaBranch, &bsp)?;
            let (_, i0) = b.emit_const(rb, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (tb, tbp) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            )?;
            let (_, elem) = b.emit_prim(tb, PrimOp::ArrayGet, &[rbp[0], tbp[0]], f_int(), sp())?;
            let (_, o2) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
            let na = match smode {
                2 => {
                    let (_, s) = b.emit_prim(tb, PrimOp::Add, &[tbp[1], elem], f_int(), sp())?;
                    b.emit_prim(tb, PrimOp::Add, &[s, o2], f_int(), sp())?.1
                }
                3 => {
                    b.emit_prim(tb, PrimOp::Add, &[tbp[1], o2], f_int(), sp())?
                        .1
                }
                _ => {
                    b.emit_prim(tb, PrimOp::Add, &[tbp[1], elem], f_int(), sp())?
                        .1
                }
            };
            let (_, ni2) = b.emit_prim(tb, PrimOp::Add, &[tbp[0], o2], f_int(), sp())?;
            let (_, ct2) = b.emit_prim(tb, PrimOp::Lt, &[ni2, rbp[1]], f_bool(), sp())?;
            b.set_region_results(tb, &[ct2, ni2, na])?;
            let (_, to) = b.emit_theta(rb, tb, &[i0, rbp[2]], &[f_int(), f_int()], sp())?;
            b.set_region_results(rb, &[to[1]])?;
            let (_, go) = b.emit_gamma(er, gt, &[po[1], lv, z], &[eb, rb], &[f_int()], sp())?;
            acc = b
                .emit_prim(er, PrimOp::Add, &[acc, go[0]], f_int(), sp())?
                .1;
        }
        let (_, t1) = b.emit_prim(er, PrimOp::TupleMake, &[s2ao[0], s2bo[0]], f_unk(), sp())?;
        let (_, out) = b.emit_prim(er, PrimOp::TupleMake, &[acc, t1], f_unk(), sp())?;
        b.set_region_results(er, &[out])?;

        let m = b.finish();
        let res = optimize_rec_fuse(&m, &interner, &RecFuseConfig::release())?;
        assert_eq!(res.stats.steps_applied, 0);
    }

    // 2. Real Cranelift JIT parity: MayFailPure producer (Div(10, hd)) + strict consumer (sum fold &
    //    pass-through TRMC stage2) FUSES (verified Grade::Proved) and matches JIT bit-for-bit on
    //    BOTH normal ([2, 5]) AND failure-atom ([2, 0] -> #divByZero) inputs with live_objects() == 0!
    {
        let mut b = ModuleBuilder::new();
        let (p_div, pdr, pdp) = b.begin_function(
            interner.intern("map_div10"),
            &[ParamSpec::new(f_unk())],
            false,
            sp(),
        )?;
        let (_, pdis) = b.emit_prim(pdr, PrimOp::AtomIs(nil), &[pdp[0]], f_bool(), sp())?;
        let (pdrr, pdrp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, pdh) = b.emit_prim(pdrr, PrimOp::TupleGet(0), &[pdrp[0]], f_int(), sp())?;
        let (_, pdt) = b.emit_prim(pdrr, PrimOp::TupleGet(1), &[pdrp[0]], f_unk(), sp())?;
        let (_, c10) = b.emit_const(pdrr, ConstVal::Int(Int::from(10)), f_int(), sp())?;
        let (_, pdv) = b.emit_prim(pdrr, PrimOp::Div, &[c10, pdh], f_int(), sp())?;
        let (_, pdrc) = b.emit_apply(pdrr, ApplyTarget::Direct(p_div), &[pdt], &[f_unk()], sp())?;
        let (_, pdc) = b.emit_prim(pdrr, PrimOp::TupleMake, &[pdv, pdrc[0]], f_unk(), sp())?;
        b.set_region_results(pdrr, &[pdc])?;
        let (pdrb, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, pdn) = b.emit_const(pdrb, ConstVal::Atom(nil), f_unk(), sp())?;
        b.set_region_results(pdrb, &[pdn])?;
        let (_, pdg) = b.emit_gamma(pdr, pdis, &[pdp[0]], &[pdrr, pdrb], &[f_unk()], sp())?;
        b.set_region_results(pdr, &[pdg[0]])?;

        // Pass-through TRMC stage2 (src_val == target_val arm of is_strictly_forced_in_region!)
        let (s2_id, s2r, s2p) = b.begin_function(
            interner.intern("map_id"),
            &[ParamSpec::new(f_unk())],
            false,
            sp(),
        )?;
        let (_, s2is) = b.emit_prim(s2r, PrimOp::AtomIs(nil), &[s2p[0]], f_bool(), sp())?;
        let (s2rr, s2rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, s2h) = b.emit_prim(s2rr, PrimOp::TupleGet(0), &[s2rp[0]], f_int(), sp())?;
        let (_, s2t) = b.emit_prim(s2rr, PrimOp::TupleGet(1), &[s2rp[0]], f_unk(), sp())?;
        let (_, s2rc) = b.emit_apply(s2rr, ApplyTarget::Direct(s2_id), &[s2t], &[f_unk()], sp())?;
        let (_, s2c) = b.emit_prim(s2rr, PrimOp::TupleMake, &[s2h, s2rc[0]], f_unk(), sp())?;
        b.set_region_results(s2rr, &[s2c])?;
        let (s2rb, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
        let (_, s2n) = b.emit_const(s2rb, ConstVal::Atom(nil), f_unk(), sp())?;
        b.set_region_results(s2rb, &[s2n])?;
        let (_, s2g) = b.emit_gamma(s2r, s2is, &[s2p[0]], &[s2rr, s2rb], &[f_unk()], sp())?;
        b.set_region_results(s2r, &[s2g[0]])?;

        let f_sum = add_fold(&mut b, &mut interner, "sum_fold", nil, false, false)?;
        let (ef, er, ep) = b.begin_function(main_sym, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_entry(ef);
        let (_, z) = b.emit_const(er, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, c2) = b.emit_const(er, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, nil_v) = b.emit_const(er, ConstVal::Atom(nil), f_unk(), sp())?;
        let (_, l1) = b.emit_prim(er, PrimOp::TupleMake, &[ep[0], nil_v], f_unk(), sp())?;
        let (_, xs) = b.emit_prim(er, PrimOp::TupleMake, &[c2, l1], f_unk(), sp())?;
        let (_, m1) = b.emit_apply(er, ApplyTarget::Direct(p_div), &[xs], &[f_unk()], sp())?;
        let (_, m2) = b.emit_apply(er, ApplyTarget::Direct(s2_id), &[m1[0]], &[f_unk()], sp())?;
        let (_, s1) = b.emit_apply(er, ApplyTarget::Direct(p_div), &[xs], &[f_unk()], sp())?;
        let (_, sum1) = b.emit_apply(
            er,
            ApplyTarget::Direct(f_sum),
            &[s1[0], z],
            &[f_int()],
            sp(),
        )?;
        let (_, sum2) = b.emit_apply(
            er,
            ApplyTarget::Direct(f_sum),
            &[m2[0], sum1[0]],
            &[f_int()],
            sp(),
        )?;
        b.set_region_results(er, &[sum2[0]])?;

        let before = b.finish();
        let res = optimize_rec_fuse(&before, &interner, &RecFuseConfig::release())?;
        assert!(res.stats.steps_applied >= 2);
        let audit = verify_rec_fuse_cert(&before, &res.module, &res.cert, &interner)?;
        assert_eq!(audit.steps_verified, res.stats.steps_applied);

        let atoms = AtomTable::from_interner(&mut interner);
        let before_rc = plan_module_rc(&before)?;
        let after_rc = plan_module_rc(&res.module)?;
        for &n in &[5i64, 0] {
            for proof_opts in [false, true] {
                let bv = eval_jit(&before, &before_rc, atoms, proof_opts, n)?;
                let av = eval_jit(&res.module, &after_rc, atoms, proof_opts, n)?;
                assert_eq!(bv, av);
                if n == 5 {
                    assert_eq!(av, "int:14");
                } else {
                    assert!(av.starts_with("atom:"), "expected atom, got {av}");
                }
            }
        }
    }
    Ok(())
}
