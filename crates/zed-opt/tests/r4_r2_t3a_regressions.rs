//! Round-2 `#1077` regressions for `R4-R2-T3a` in `zed-opt`:
//! - Fix 2: Strict typed `TotalPure` classification in `rec_fuse_analyze_effects`
//!   rejecting untrusted `Unknown` / out-of-bounds `TupleGet` / `AtomPayload` /
//!   untyped container ops from hoisting across `MayFailPure` producers, post-call,
//!   pre-Gamma headers, and `Reindex` `key_fn`s.
//! - Fix 3: Batched same-caller multi-site `RecFuse` across all 4 patterns
//!   (`RecDeforest`, `TrmcStageFuse`, `ThetaStreamToFold`, `ReindexMapFold`),
//!   non-adjacent pairs separated by `TotalPure` ops, mid-caller `max_fusions`,
//!   and callees with nested `Gamma` regions cloned across multiple sites.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_num::{CanonF32, CanonF64, Int};
use zed_opt::{RecFuseConfig, optimize_rec_fuse};
use zed_span::Span;
use zed_verify::verify_rec_fuse_cert;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, FuncId, LineageTransform, ModuleBuilder,
    ParamSpec, PrimOp, RegionId, RegionKind, ReindexEmitSpec, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirType, ZirWitnessDetail, alpha_hash_cert,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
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

fn add_trmc_map(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    name: &str,
    nil: SymId,
    mul_k: i64,
    with_nested_gamma: bool,
) -> Result<FuncId, Box<dyn Error>> {
    let sym = interner.intern(name);
    let (fid, rid, ps) = b.begin_function(sym, &[ParamSpec::new(f_unk())], false, sp())?;
    let (_, is_n) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?;
    let (br_r, rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, hd) = b.emit_prim(br_r, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(br_r, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let mapped = if with_nested_gamma {
        let (_, z0) = b.emit_const(br_r, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, gt0) = b.emit_prim(br_r, PrimOp::Gt, &[hd, z0], f_bool(), sp())?;
        let (gt_f, gfp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
        b.set_region_results(gt_f, &[gfp[0]])?;
        let (gt_t, gtp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
        let (_, cm) = b.emit_const(gt_t, ConstVal::Int(Int::from(mul_k)), f_int(), sp())?;
        let (_, mv) = b.emit_prim(gt_t, PrimOp::Mul, &[gtp[0], cm], f_int(), sp())?;
        b.set_region_results(gt_t, &[mv])?;
        b.emit_gamma(br_r, gt0, &[hd], &[gt_f, gt_t], &[f_int()], sp())?
            .1[0]
    } else {
        let (_, cm) = b.emit_const(br_r, ConstVal::Int(Int::from(mul_k)), f_int(), sp())?;
        b.emit_prim(br_r, PrimOp::Mul, &[hd, cm], f_int(), sp())?.1
    };
    let (_, rec) = b.emit_apply(br_r, ApplyTarget::Direct(fid), &[tl], &[f_unk()], sp())?;
    let (_, cons) = b.emit_prim(br_r, PrimOp::TupleMake, &[mapped, rec[0]], f_unk(), sp())?;
    b.set_region_results(br_r, &[cons])?;
    let (br_b, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, nv) = b.emit_const(br_b, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(br_b, &[nv])?;
    let (_, g) = b.emit_gamma(rid, is_n, &[ps[0]], &[br_r, br_b], &[f_unk()], sp())?;
    b.set_region_results(rid, &[g[0]])?;
    Ok(fid)
}

fn add_tail_sum(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    nil: SymId,
) -> Result<FuncId, Box<dyn Error>> {
    let specs = [ParamSpec::new(f_unk()), ParamSpec::new(f_int())];
    let (fid, rid, ps) = b.begin_function(interner.intern("sum_list"), &specs, false, sp())?;
    let (_, is_n) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?;
    let (br_r, rp) = b.create_region(RegionKind::GammaBranch, &specs)?;
    let (_, hd) = b.emit_prim(br_r, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(br_r, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let (_, nacc) = b.emit_prim(br_r, PrimOp::Add, &[rp[1], hd], f_int(), sp())?;
    let (_, tail) = b.emit_apply(
        br_r,
        ApplyTarget::Direct(fid),
        &[tl, nacc],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(br_r, &[tail[0]])?;
    let (br_b, bp) = b.create_region(RegionKind::GammaBranch, &specs)?;
    b.set_region_results(br_b, &[bp[1]])?;
    let (_, g) = b.emit_gamma(rid, is_n, &ps, &[br_r, br_b], &[f_int()], sp())?;
    b.set_region_results(rid, &[g[0]])?;
    Ok(fid)
}

fn emit_stream_pair(
    b: &mut ModuleBuilder,
    rid: RegionId,
    n_val: ValueId,
) -> Result<ValueId, Box<dyn Error>> {
    let (_, arr0) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (_, i0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (ptb, ptp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, pushed) = b.emit_prim(ptb, PrimOp::ArrayPush, &[ptp[1], ptp[0]], f_arr_int(), sp())?;
    let (_, one) = b.emit_const(ptb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(ptb, PrimOp::Add, &[ptp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(ptb, PrimOp::Lt, &[ni, n_val], f_bool(), sp())?;
    b.set_region_results(ptb, &[cont, ni, pushed])?;
    let (_, pout) = b.emit_theta(rid, ptb, &[i0, arr0], &[f_int(), f_arr_int()], sp())?;
    let mid_arr = pout[1];
    let (_, len_v) = b.emit_prim(rid, PrimOp::ArrayLen, &[mid_arr], f_int(), sp())?;
    let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, gt) = b.emit_prim(rid, PrimOp::Gt, &[len_v, z0], f_bool(), sp())?;
    let bspecs = [
        ParamSpec::new(f_arr_int()),
        ParamSpec::new(f_int()),
        ParamSpec::new(f_int()),
    ];
    let (eb, ep) = b.create_region(RegionKind::GammaBranch, &bspecs)?;
    b.set_region_results(eb, &[ep[2]])?;
    let (rb, rp) = b.create_region(RegionKind::GammaBranch, &bspecs)?;
    let (_, fi0) = b.emit_const(rb, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (ftb, ftp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, elem) = b.emit_prim(ftb, PrimOp::ArrayGet, &[rp[0], ftp[0]], f_int(), sp())?;
    let (_, nacc) = b.emit_prim(ftb, PrimOp::Add, &[ftp[1], elem], f_int(), sp())?;
    let (_, f1) = b.emit_const(ftb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, fni) = b.emit_prim(ftb, PrimOp::Add, &[ftp[0], f1], f_int(), sp())?;
    let (_, fcont) = b.emit_prim(ftb, PrimOp::Lt, &[fni, rp[1]], f_bool(), sp())?;
    b.set_region_results(ftb, &[fcont, fni, nacc])?;
    let (_, fto) = b.emit_theta(rb, ftb, &[fi0, rp[2]], &[f_int(), f_int()], sp())?;
    b.set_region_results(rb, &[fto[1]])?;
    let (_, go) = b.emit_gamma(rid, gt, &[mid_arr, len_v, z0], &[eb, rb], &[f_int()], sp())?;
    Ok(go[0])
}

#[test]
fn same_caller_batch_deforest_trmc_nested_gamma_stream_and_budget_cap() -> TestRes {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let mut b = ModuleBuilder::new();
    let map1 = add_trmc_map(&mut b, &mut interner, "map1", nil, 3, true)?;
    let map2 = add_trmc_map(&mut b, &mut interner, "map2", nil, 5, false)?;
    let sum_f = add_tail_sum(&mut b, &mut interner, nil)?;

    // Single caller containing:
    // - 4 independent Deforest pairs (with intervening TotalPure arithmetic so lazy prefix runs),
    // - 2 independent TrmcStage pairs,
    // - 2 independent ThetaStreamToFold pairs!
    let specs = [ParamSpec::new(f_unk()), ParamSpec::new(f_int())];
    let (fid, rid, ps) = b.begin_function(interner.intern("mega_caller"), &specs, true, sp())?;
    b.set_entry(fid);
    let mut acc = ps[1];
    for k in 0..4i64 {
        let (_, m1) = b.emit_apply(rid, ApplyTarget::Direct(map1), &[ps[0]], &[f_unk()], sp())?;
        // Intervening TotalPure ops between prod_call and cons_call!
        let (_, ck) = b.emit_const(rid, ConstVal::Int(Int::from(k + 1)), f_int(), sp())?;
        let (_, init_a) = b.emit_prim(rid, PrimOp::Add, &[acc, ck], f_int(), sp())?;
        let (_, s) = b.emit_apply(
            rid,
            ApplyTarget::Direct(sum_f),
            &[m1[0], init_a],
            &[f_int()],
            sp(),
        )?;
        acc = b
            .emit_prim(rid, PrimOp::Add, &[acc, s[0]], f_int(), sp())?
            .1;
    }
    for _ in 0..2 {
        let (_, m1) = b.emit_apply(rid, ApplyTarget::Direct(map1), &[ps[0]], &[f_unk()], sp())?;
        let (_, m2) = b.emit_apply(rid, ApplyTarget::Direct(map2), &[m1[0]], &[f_unk()], sp())?;
        let (_, is_n) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[m2[0]], f_bool(), sp())?;
        let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (bf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(bf, &[z0])?;
        let (bt, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        b.set_region_results(bt, &[c1])?;
        let (_, g) = b.emit_gamma(rid, is_n, &[], &[bf, bt], &[f_int()], sp())?;
        acc = b
            .emit_prim(rid, PrimOp::Add, &[acc, g[0]], f_int(), sp())?
            .1;
    }
    for _ in 0..2 {
        let sv = emit_stream_pair(&mut b, rid, ps[1])?;
        acc = b.emit_prim(rid, PrimOp::Add, &[acc, sv], f_int(), sp())?.1;
    }
    b.set_region_results(rid, &[acc])?;
    let before = b.finish();

    let res = optimize_rec_fuse(&before, &interner, &RecFuseConfig::release())?;
    assert_eq!(res.stats.deforest_fusions, 4);
    assert_eq!(res.stats.trmc_stage_fusions, 2);
    assert_eq!(res.stats.container_stage_fusions, 2);
    assert_eq!(res.stats.steps_applied, 8);
    assert!(!res.stats.budget_exhausted);
    let rep = verify_rec_fuse_cert(&before, &res.module, &res.cert, &interner)?;
    assert_eq!(rep.steps_verified, 8);

    // Mid-caller budget cap: max_fusions = 3 must halt cleanly and set budget_exhausted = true.
    let capped_cfg = RecFuseConfig {
        max_fusions: 3,
        ..RecFuseConfig::release()
    };
    let capped = optimize_rec_fuse(&before, &interner, &capped_cfg)?;
    assert_eq!(capped.stats.steps_applied, 3);
    assert!(capped.stats.budget_exhausted);
    assert_eq!(
        verify_rec_fuse_cert(&before, &capped.module, &capped.cert, &interner)?.steps_verified,
        3
    );
    Ok(())
}

#[test]
fn same_caller_batch_reindex_map_fold_and_untrusted_unknown_rejection() -> TestRes {
    let mut interner = Interner::new();
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::BitSwizzleAffine,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail: ZirWitnessDetail::BitSwizzle {
            width_bits: 3,
            basis_masks: vec![0b001, 0b010, 0b101],
            inverse_masks: vec![0b001, 0b010, 0b101],
            outer_affine: Some((Int::from(8), Int::zero())),
        },
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, &interner);
    let spec = ReindexEmitSpec {
        move_kind: RemapMoveKind::Repack,
        cert,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
        keypath: None,
    };

    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        interner.intern("batch_reindex"),
        &[ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let mut acc: Option<ValueId> = None;
    for _ in 0..2 {
        let (kfr, kfp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, c4) = b.emit_const(kfr, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let (_, b2) = b.emit_prim(kfr, PrimOp::BitAnd, &[kfp[0], c4], f_int(), sp())?;
        let (_, c2) = b.emit_const(kfr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, sh) = b.emit_prim(kfr, PrimOp::Shr, &[b2, c2], f_int(), sp())?;
        let (_, nk) = b.emit_prim(kfr, PrimOp::BitXor, &[kfp[0], sh], f_int(), sp())?;
        b.set_region_results(kfr, &[nk])?;
        let (_, key_fn) = b.emit_lambda(rid, kfr, 1, 1, &[], f_fn_int(), sp())?;
        let (_, mid) = b.emit_reindex(rid, ps[0], key_fn, None, spec.clone(), f_map_int(), sp())?;
        let (_, vals) = b.emit_prim(rid, PrimOp::MapValues, &[mid], f_arr_int(), sp())?;
        let (_, len_v) = b.emit_prim(rid, PrimOp::ArrayLen, &[vals], f_int(), sp())?;
        let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, gt) = b.emit_prim(rid, PrimOp::Gt, &[len_v, z0], f_bool(), sp())?;
        let bspecs = [
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
        ];
        let (eb, ep) = b.create_region(RegionKind::GammaBranch, &bspecs)?;
        b.set_region_results(eb, &[ep[2]])?;
        let (rb, rp) = b.create_region(RegionKind::GammaBranch, &bspecs)?;
        let (_, i0) = b.emit_const(rb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, el) = b.emit_prim(tb, PrimOp::ArrayGet, &[rp[0], tp[0]], f_int(), sp())?;
        let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], el], f_int(), sp())?;
        let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
        let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, rp[1]], f_bool(), sp())?;
        b.set_region_results(tb, &[cont, ni, na])?;
        let (_, to) = b.emit_theta(rb, tb, &[i0, rp[2]], &[f_int(), f_int()], sp())?;
        b.set_region_results(rb, &[to[1]])?;
        let (_, go) = b.emit_gamma(rid, gt, &[vals, len_v, z0], &[eb, rb], &[f_int()], sp())?;
        acc = Some(match acc {
            None => go[0],
            Some(p) => b.emit_prim(rid, PrimOp::Add, &[p, go[0]], f_int(), sp())?.1,
        });
    }
    b.set_region_results(rid, &[acc.ok_or("missing acc")?])?;
    let m = b.finish();
    let res = optimize_rec_fuse(&m, &interner, &RecFuseConfig::release())?;
    assert_eq!(res.stats.container_stage_fusions, 2);
    assert_eq!(
        verify_rec_fuse_cert(&m, &res.module, &res.cert, &interner)?.steps_verified,
        2
    );
    Ok(())
}

/// Builds a `MayFailPure` producer -> consumer caller with a single intervening node
/// to test `rec_fuse_analyze_effects::prim_effect` on untrusted vs typed primitives.
fn deforest_allows_intervening_prim(
    extra_fact: EdgeFact,
    emit_mid: impl FnOnce(&mut ModuleBuilder, RegionId, ValueId) -> Result<ValueId, Box<dyn Error>>,
) -> Result<bool, Box<dyn Error>> {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    let mut b = ModuleBuilder::new();
    let map1 = add_trmc_map(&mut b, &mut interner, "map1", nil, 3, false)?;
    let sum_f = add_tail_sum(&mut b, &mut interner, nil)?;
    let specs = [ParamSpec::new(f_unk()), ParamSpec::new(extra_fact)];
    let (fid, rid, ps) = b.begin_function(interner.intern("caller"), &specs, true, sp())?;
    b.set_entry(fid);
    let (_, m1) = b.emit_apply(rid, ApplyTarget::Direct(map1), &[ps[0]], &[f_unk()], sp())?;
    let mid = emit_mid(&mut b, rid, ps[1])?;
    let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, s) = b.emit_apply(
        rid,
        ApplyTarget::Direct(sum_f),
        &[m1[0], z0],
        &[f_int()],
        sp(),
    )?;
    let (_, out) = b.emit_prim(rid, PrimOp::TupleMake, &[s[0], mid], f_unk(), sp())?;
    b.set_region_results(rid, &[out])?;
    let m: ZirModule = b.finish();
    let res = optimize_rec_fuse(&m, &interner, &RecFuseConfig::release())?;
    Ok(res.stats.deforest_fusions == 1)
}

#[test]
fn rec_fuse_effects_reject_untrusted_unknown_and_accept_typed_total_pure_intervening() -> TestRes {
    // Untrusted `Unknown` / out-of-bounds `TupleGet(99)` / `AtomPayload` / untyped ops MUST NOT hoist!
    assert!(!deforest_allows_intervening_prim(f_unk(), |b, r, x| {
        Ok(b.emit_prim(r, PrimOp::Add, &[x, x], f_unk(), sp())?.1)
    })?);
    assert!(!deforest_allows_intervening_prim(f_unk(), |b, r, x| {
        Ok(b.emit_prim(r, PrimOp::TupleGet(99), &[x], f_unk(), sp())?.1)
    })?);
    assert!(!deforest_allows_intervening_prim(f_unk(), |b, r, x| {
        Ok(b.emit_prim(r, PrimOp::AtomPayload, &[x], f_unk(), sp())?.1)
    })?);
    assert!(!deforest_allows_intervening_prim(f_unk(), |b, r, x| {
        Ok(b.emit_prim(r, PrimOp::MapValues, &[x], f_unk(), sp())?.1)
    })?);
    assert!(!deforest_allows_intervening_prim(f_unk(), |b, r, x| {
        Ok(b.emit_prim(r, PrimOp::ArrayPush, &[x, x], f_unk(), sp())?.1)
    })?);
    assert!(!deforest_allows_intervening_prim(f_unk(), |b, r, x| {
        let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
        Ok(b.emit_prim(r, PrimOp::Shl, &[x, c1], f_int(), sp())?.1)
    })?);

    // Typed total-pure ops across Int/F64/F32/Bool/Str/Bytes/Tuple/Array/Map/Set MUST hoist cleanly!
    assert!(deforest_allows_intervening_prim(f_int(), |b, r, x| {
        let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, sh) = b.emit_prim(r, PrimOp::Shr, &[x, c1], f_int(), sp())?;
        let (_, bn) = b.emit_prim(r, PrimOp::BitNot, &[sh], f_int(), sp())?;
        Ok(b.emit_prim(r, PrimOp::Eq, &[bn, c1], f_bool(), sp())?.1)
    })?);
    assert!(deforest_allows_intervening_prim(
        EdgeFact::typed(ZirType::F64),
        |b, r, x| {
            let (_, c) = b.emit_const(
                r,
                ConstVal::F64(CanonF64::new(1.0)),
                EdgeFact::typed(ZirType::F64),
                sp(),
            )?;
            let (_, s) =
                b.emit_prim(r, PrimOp::Mul, &[x, c], EdgeFact::typed(ZirType::F64), sp())?;
            Ok(
                b.emit_prim(r, PrimOp::Neg, &[s], EdgeFact::typed(ZirType::F64), sp())?
                    .1,
            )
        }
    )?);
    assert!(deforest_allows_intervening_prim(
        EdgeFact::typed(ZirType::F32),
        |b, r, x| {
            let (_, c) = b.emit_const(
                r,
                ConstVal::F32(CanonF32::new(2.0)),
                EdgeFact::typed(ZirType::F32),
                sp(),
            )?;
            Ok(b.emit_prim(r, PrimOp::Lt, &[x, c], f_bool(), sp())?.1)
        }
    )?);
    assert!(deforest_allows_intervening_prim(f_bool(), |b, r, x| {
        let (_, n) = b.emit_prim(r, PrimOp::Not, &[x], f_bool(), sp())?;
        Ok(b.emit_prim(r, PrimOp::Xor, &[n, x], f_bool(), sp())?.1)
    })?);
    assert!(deforest_allows_intervening_prim(
        EdgeFact::typed(ZirType::Str),
        |b, r, x| {
            let (_, l) = b.emit_prim(r, PrimOp::Lt, &[x, x], f_bool(), sp())?;
            let (_, e) = b.emit_prim(r, PrimOp::Eq, &[x, x], f_bool(), sp())?;
            Ok(b.emit_prim(r, PrimOp::TupleMake, &[l, e], f_unk(), sp())?.1)
        }
    )?);
    assert!(deforest_allows_intervening_prim(
        EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int])),
        |b, r, x| Ok(b.emit_prim(r, PrimOp::TupleGet(0), &[x], f_int(), sp())?.1),
    )?);
    assert!(deforest_allows_intervening_prim(f_arr_int(), |b, r, x| {
        let (_, l) = b.emit_prim(r, PrimOp::ArrayLen, &[x], f_int(), sp())?;
        Ok(
            b.emit_prim(r, PrimOp::ArrayPush, &[x, l], f_arr_int(), sp())?
                .1,
        )
    })?);
    assert!(deforest_allows_intervening_prim(f_map_int(), |b, r, x| {
        let (_, v) = b.emit_prim(r, PrimOp::MapValues, &[x], f_arr_int(), sp())?;
        let (_, k) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, h) = b.emit_prim(r, PrimOp::MapContains, &[x, k], f_bool(), sp())?;
        Ok(b.emit_prim(r, PrimOp::TupleMake, &[v, h], f_unk(), sp())?.1)
    })?);
    assert!(deforest_allows_intervening_prim(
        EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int))),
        |b, r, x| Ok(b.emit_prim(r, PrimOp::SetLen, &[x], f_int(), sp())?.1),
    )?);

    // `#1511` Defect 3: untrusted `RecordMake`, `MapMake`, `SetMake`, `MapContains` MUST NOT
    // classify as `TotalPure`, while valid typed scalar-keyed forms remain `TotalPure`.
    let f_fn = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    assert!(
        deforest_allows_intervening_prim(f_int(), |b, r, x| {
            Ok(b.emit_prim(r, PrimOp::RecordMake, &[x], f_unk(), sp())?.1)
        })
        .is_err()
    );
    assert!(!deforest_allows_intervening_prim(f_int(), |b, r, x| {
        Ok(b.emit_prim(r, PrimOp::RecordMake, &[x, x], f_unk(), sp())?
            .1)
    })?);
    assert!(!deforest_allows_intervening_prim(f_unk(), |b, r, x| {
        let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
        Ok(b.emit_prim(r, PrimOp::MapMake, &[x, c1], f_unk(), sp())?.1)
    })?);
    assert!(!deforest_allows_intervening_prim(
        f_fn.clone(),
        |b, r, x| {
            let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
            Ok(b.emit_prim(r, PrimOp::MapMake, &[x, c1], f_unk(), sp())?.1)
        }
    )?);
    assert!(!deforest_allows_intervening_prim(
        EdgeFact::typed(ZirType::Str),
        |b, r, s| {
            let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
            Ok(
                b.emit_prim(r, PrimOp::MapMake, &[c1, c1, s, c1], f_unk(), sp())?
                    .1,
            )
        }
    )?);
    assert!(!deforest_allows_intervening_prim(f_unk(), |b, r, x| {
        Ok(b.emit_prim(r, PrimOp::SetMake, &[x], f_unk(), sp())?.1)
    })?);
    assert!(!deforest_allows_intervening_prim(f_fn, |b, r, x| {
        Ok(b.emit_prim(r, PrimOp::SetMake, &[x], f_unk(), sp())?.1)
    })?);
    assert!(!deforest_allows_intervening_prim(f_bool(), |b, r, fl| {
        let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
        Ok(b.emit_prim(r, PrimOp::SetMake, &[c1, fl], f_unk(), sp())?.1)
    })?);
    assert!(!deforest_allows_intervening_prim(
        f_map_int(),
        |b, r, m| {
            let (_, s) = b.emit_const(
                r,
                ConstVal::Str("k".to_owned()),
                EdgeFact::typed(ZirType::Str),
                sp(),
            )?;
            Ok(
                b.emit_prim(r, PrimOp::MapContains, &[m, s], f_bool(), sp())?
                    .1,
            )
        }
    )?);
    assert!(!deforest_allows_intervening_prim(
        EdgeFact::typed(ZirType::Map(
            Box::new(ZirType::Unknown),
            Box::new(ZirType::Int)
        )),
        |b, r, m| {
            let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
            Ok(
                b.emit_prim(r, PrimOp::MapContains, &[m, c1], f_bool(), sp())?
                    .1,
            )
        },
    )?);
    let mut tmp_i = Interner::new();
    let rec_tag = tmp_i.intern("fld");
    assert!(!deforest_allows_intervening_prim(
        EdgeFact::typed(ZirType::Atom(Some(rec_tag))),
        |b, r, k| {
            let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
            Ok(b.emit_prim(r, PrimOp::RecordMake, &[k, c1], f_unk(), sp())?
                .1)
        },
    )?);
    assert!(!deforest_allows_intervening_prim(
        EdgeFact::typed(ZirType::Atom(Some(rec_tag))),
        |b, r, k| {
            let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
            Ok(b.emit_prim(r, PrimOp::MapMake, &[k, c1], f_unk(), sp())?.1)
        },
    )?);
    assert!(!deforest_allows_intervening_prim(
        EdgeFact::typed(ZirType::Atom(Some(rec_tag))),
        |b, r, k| Ok(b.emit_prim(r, PrimOp::SetMake, &[k], f_unk(), sp())?.1),
    )?);
    assert!(!deforest_allows_intervening_prim(
        EdgeFact::typed(ZirType::Map(
            Box::new(ZirType::Atom(Some(rec_tag))),
            Box::new(ZirType::Int),
        )),
        |b, r, m| {
            let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
            Ok(
                b.emit_prim(r, PrimOp::MapContains, &[m, c1], f_bool(), sp())?
                    .1,
            )
        },
    )?);
    assert!(deforest_allows_intervening_prim(
        EdgeFact::typed(ZirType::Str),
        |b, r, s| {
            let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, bt) = b.emit_const(r, ConstVal::Bool(true), f_bool(), sp())?;
            let (_, rec0) = b.emit_prim(r, PrimOp::RecordMake, &[], f_unk(), sp())?;
            let (_, map0) = b.emit_prim(r, PrimOp::MapMake, &[], f_unk(), sp())?;
            let (_, map1) = b.emit_prim(r, PrimOp::MapMake, &[c1, c1, c1, c1], f_unk(), sp())?;
            let (_, set0) = b.emit_prim(r, PrimOp::SetMake, &[], f_unk(), sp())?;
            let (_, set1) = b.emit_prim(r, PrimOp::SetMake, &[s, s], f_unk(), sp())?;
            let (_, set2) = b.emit_prim(r, PrimOp::SetMake, &[bt, bt], f_unk(), sp())?;
            Ok(b.emit_prim(
                r,
                PrimOp::TupleMake,
                &[rec0, map0, map1, set0, set1, set2],
                f_unk(),
                sp(),
            )?
            .1)
        },
    )?);
    // Also verify `RecordMake` with a bare `ConstVal::Atom` field key defined before `map1` passes!
    {
        let mut interner = Interner::new();
        let nil = interner.intern("nil");
        let fld = interner.intern("fld");
        let mut b = ModuleBuilder::new();
        let map1 = add_trmc_map(&mut b, &mut interner, "map1_rec", nil, 3, false)?;
        let sum_f = add_tail_sum(&mut b, &mut interner, nil)?;
        let (fid, rid, ps) = b.begin_function(
            interner.intern("caller_rec"),
            &[ParamSpec::new(f_unk())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, k_atom) = b.emit_const(
            rid,
            ConstVal::Atom(fld),
            EdgeFact::typed(ZirType::Atom(Some(fld))),
            sp(),
        )?;
        let (_, m1) = b.emit_apply(rid, ApplyTarget::Direct(map1), &[ps[0]], &[f_unk()], sp())?;
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, rec) = b.emit_prim(rid, PrimOp::RecordMake, &[k_atom, c1], f_unk(), sp())?;
        let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, s) = b.emit_apply(
            rid,
            ApplyTarget::Direct(sum_f),
            &[m1[0], z0],
            &[f_int()],
            sp(),
        )?;
        let (_, out) = b.emit_prim(rid, PrimOp::TupleMake, &[s[0], rec], f_unk(), sp())?;
        b.set_region_results(rid, &[out])?;
        let res = optimize_rec_fuse(&b.finish(), &interner, &RecFuseConfig::release())?;
        assert_eq!(res.stats.deforest_fusions, 1);
    }
    Ok(())
}
