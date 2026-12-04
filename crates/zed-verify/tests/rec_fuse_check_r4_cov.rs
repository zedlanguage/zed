//! Targeted branch-coverage tests for `zed-verify::rec_fuse_check` submodules
//! (`rec_fuse_check_reindex_bind`, `rec_fuse_check_reindex_int`, `rec_fuse_check_hash`,
//! `rec_fuse_check_hash_region`, `rec_fuse_check_splice`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::rec_fuse_check::{
    RecFuseModuleHasher, compute_module_region_orders, verify_reindex_cert_and_key_fn,
    verify_reindex_map_and_init_pure_int,
};
use zed_verify::{
    ContainerFuseSubKind, RecFuseCert, RecFuseCheckError, RecFuseStep, RecFuseWitness,
    compute_rec_fuse_cert_digest, verify_rec_fuse_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, EmptyLevelPolicy, IntInterval,
    LineageTransform, ModuleBuilder, NodeId, ParamSpec, PrimOp, RegionId, RegionKind,
    ReindexEmitSpec, RemapMoveKind, ValueId, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirType, ZirWitnessDetail,
    alpha_hash_cert, alpha_hash_module,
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

fn emit_guarded_fold(
    b: &mut ModuleBuilder,
    rid: RegionId,
    arr_val: ValueId,
    init_acc: ValueId,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, len_v) = b.emit_prim(rid, PrimOp::ArrayLen, &[arr_val], f_int(), sp())?;
    let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, gt) = b.emit_prim(rid, PrimOp::Gt, &[len_v, z0], f_bool(), sp())?;
    let b_specs = [
        ParamSpec::new(f_arr_int()),
        ParamSpec::new(f_int()),
        ParamSpec::new(f_int()),
    ];
    let (eb, ep) = b.create_region(RegionKind::GammaBranch, &b_specs)?;
    b.set_region_results(eb, &[ep[2]])?;
    let (rb, rp) = b.create_region(RegionKind::GammaBranch, &b_specs)?;
    let (_, i0) = b.emit_const(rb, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, elem) = b.emit_prim(tb, PrimOp::ArrayGet, &[rp[0], tp[0]], f_int(), sp())?;
    let (_, nacc) = b.emit_prim(tb, PrimOp::Add, &[tp[1], elem], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, rp[1]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, nacc])?;
    let (_, to) = b.emit_theta(rb, tb, &[i0, rp[2]], &[f_int(), f_int()], sp())?;
    b.set_region_results(rb, &[to[1]])?;
    let (gn, go) = b.emit_gamma(
        rid,
        gt,
        &[arr_val, len_v, init_acc],
        &[eb, rb],
        &[f_int()],
        sp(),
    )?;
    Ok((gn, go[0]))
}

fn sign_step(
    before: &ZirModule,
    after: &ZirModule,
    witness: RecFuseWitness,
    interner: &Interner,
) -> Result<RecFuseCert, Box<dyn Error>> {
    let bd = alpha_hash_module(before, interner)?;
    let ad = alpha_hash_module(after, interner)?;
    let mut cert = RecFuseCert {
        before_digest: bd,
        after_digest: ad,
        steps: vec![RecFuseStep {
            kind: witness.kind(),
            before_step_digest: bd,
            after_step_digest: ad,
            witness,
        }],
        cert_digest: Digest::ZERO,
    };
    cert.cert_digest = compute_rec_fuse_cert_digest(&cert);
    Ok(cert)
}

fn check_key_binding<F>(
    entry: ZirCatalogEntry,
    detail: ZirWitnessDetail,
    dom: Option<DomainSummary>,
    captures_outer: bool,
    build_key: F,
) -> Result<bool, Box<dyn Error>>
where
    F: FnOnce(&mut ModuleBuilder, RegionId, ValueId, ValueId) -> Result<ValueId, Box<dyn Error>>,
{
    let mut interner = Interner::new();
    let fmain = interner.intern("main");
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail,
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
    let (efid, erid, eps) = b.begin_function(
        fmain,
        &[ParamSpec::new(f_map_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(efid);
    let mut kp_fact = f_int();
    kp_fact.domain = dom;
    let lam_params: Vec<ParamSpec> = if captures_outer {
        vec![ParamSpec::new(kp_fact), ParamSpec::new(f_int())]
    } else {
        vec![ParamSpec::new(kp_fact)]
    };
    let (kfr, kfp) = b.create_region(RegionKind::Lambda, &lam_params)?;
    let rk = build_key(&mut b, kfr, kfp[0], eps[1])?;
    b.set_region_results(kfr, &[rk])?;
    let caps: &[ValueId] = if captures_outer { &[eps[1]] } else { &[] };
    let (_, key_fn) = b.emit_lambda(erid, kfr, 1, 1, caps, f_fn_int(), sp())?;
    let (rn, mid) = b.emit_reindex(erid, eps[0], key_fn, None, spec, f_map_int(), sp())?;
    let (mvn, vals) = b.emit_prim(erid, PrimOp::MapValues, &[mid], f_arr_int(), sp())?;
    let (_, z) = b.emit_const(erid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (fn_n, ans) = emit_guarded_fold(&mut b, erid, vals, z)?;
    b.set_region_results(erid, &[ans])?;
    let before = b.finish();
    let is_affine_layout = before
        .remaps
        .iter()
        .find(|r| r.node == rn)
        .is_some_and(zed_zir::NodeRemapInfo::is_affine_layout_bijection);

    let mut a = ModuleBuilder::new();
    let (afid, arid, aps) = a.begin_function(
        fmain,
        &[ParamSpec::new(f_map_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    a.set_entry(afid);
    let (amvn, avals) = a.emit_prim(arid, PrimOp::MapValues, &[aps[0]], f_arr_int(), sp())?;
    let (_, az) = a.emit_const(arid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, aans) = emit_guarded_fold(&mut a, arid, avals, az)?;
    a.set_region_results(arid, &[aans])?;
    let after = a.finish();

    let w = RecFuseWitness::RecContainerFuse {
        sub_kind: ContainerFuseSubKind::ReindexMapFold,
        caller_func: efid,
        caller_region: erid,
        producer_node: rn,
        consumer_node: mvn,
        intermediate_value: mid,
        aux_node: Some(fn_n),
        fused_node: amvn,
        is_affine_layout,
        uses_linear_stride: false,
        deforested_allocs: 1,
    };
    let c = sign_step(&before, &after, w, &interner)?;
    Ok(verify_rec_fuse_cert(&before, &after, &c, &interner).is_ok())
}

#[test]
fn verify_reindex_bind_covers_affine_swizzle_and_perm_branches() -> TestRes {
    // 1. Affine: Neg + Sub + Mul (k * 3) -> `-(k * 3 - 7) = -3*k + 7`.
    assert!(check_key_binding(
        ZirCatalogEntry::StrictMonotone,
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(-3),
            offset: Int::from(7),
        },
        None,
        false,
        |b, r, k, _| {
            let (_, c3) = b.emit_const(r, ConstVal::Int(Int::from(3)), f_int(), sp())?;
            let (_, c7) = b.emit_const(r, ConstVal::Int(Int::from(7)), f_int(), sp())?;
            let (_, m) = b.emit_prim(r, PrimOp::Mul, &[k, c3], f_int(), sp())?;
            let (_, s) = b.emit_prim(r, PrimOp::Sub, &[m, c7], f_int(), sp())?;
            Ok(b.emit_prim(r, PrimOp::Neg, &[s], f_int(), sp())?.1)
        },
    )?);

    // 2. Affine negative: non-linear `k * k`, captured outer value, and non-affine prim (`BitXor`).
    assert!(!check_key_binding(
        ZirCatalogEntry::StrictMonotone,
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::one(),
            offset: Int::zero(),
        },
        None,
        false,
        |b, r, k, _| Ok(b.emit_prim(r, PrimOp::Mul, &[k, k], f_int(), sp())?.1),
    )?);
    assert!(!check_key_binding(
        ZirCatalogEntry::Identity,
        ZirWitnessDetail::Identity,
        None,
        true,
        |_, _, k, _| Ok(k),
    )?);
    assert!(!check_key_binding(
        ZirCatalogEntry::StrictMonotone,
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::one(),
            offset: Int::zero(),
        },
        None,
        false,
        |b, r, k, _| {
            let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
            Ok(b.emit_prim(r, PrimOp::BitXor, &[k, c1], f_int(), sp())?.1)
        },
    )?);

    // 3. BitSwizzle with Shl + BitOr + BitAnd(const on LHS) on 2-bit swap: `((1 & k) << 1) | ((k & 2) >> 1)` on [0, 3].
    let dom03 = Some(DomainSummary::from_interval(IntInterval {
        lo: Some(Int::zero()),
        hi: Some(Int::from(3)),
    }));
    assert!(check_key_binding(
        ZirCatalogEntry::BitSwizzleAffine,
        ZirWitnessDetail::BitSwizzle {
            width_bits: 2,
            basis_masks: vec![0b10, 0b01],
            inverse_masks: vec![0b10, 0b01],
            outer_affine: None,
        },
        dom03.clone(),
        false,
        |b, r, k, _| {
            let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, c2) = b.emit_const(r, ConstVal::Int(Int::from(2)), f_int(), sp())?;
            let (_, lo) = b.emit_prim(r, PrimOp::BitAnd, &[c1, k], f_int(), sp())?;
            let (_, hi_out) = b.emit_prim(r, PrimOp::Shl, &[lo, c1], f_int(), sp())?;
            let (_, hi) = b.emit_prim(r, PrimOp::BitAnd, &[k, c2], f_int(), sp())?;
            let (_, lo_out) = b.emit_prim(r, PrimOp::Shr, &[hi, c1], f_int(), sp())?;
            Ok(
                b.emit_prim(r, PrimOp::BitOr, &[hi_out, lo_out], f_int(), sp())?
                    .1,
            )
        },
    )?);

    // 4. BitSwizzle negative cases: overlapping BitOr, overflow Shl, hi_k into Shr, non-const BitAnd,
    //    bottom domain, width_bits=64 BigInt path.
    assert!(!check_key_binding(
        ZirCatalogEntry::BitSwizzleAffine,
        ZirWitnessDetail::BitSwizzle {
            width_bits: 2,
            basis_masks: vec![0b10, 0b01],
            inverse_masks: vec![0b10, 0b01],
            outer_affine: None,
        },
        dom03.clone(),
        false,
        |b, r, k, _| {
            let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, lo) = b.emit_prim(r, PrimOp::BitAnd, &[k, c1], f_int(), sp())?;
            Ok(b.emit_prim(r, PrimOp::BitOr, &[lo, lo], f_int(), sp())?.1)
        },
    )?);
    assert!(!check_key_binding(
        ZirCatalogEntry::BitSwizzleAffine,
        ZirWitnessDetail::BitSwizzle {
            width_bits: 2,
            basis_masks: vec![0b10, 0b01],
            inverse_masks: vec![0b10, 0b01],
            outer_affine: None,
        },
        dom03.clone(),
        false,
        |b, r, k, _| {
            let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, c2) = b.emit_const(r, ConstVal::Int(Int::from(2)), f_int(), sp())?;
            let (_, b1) = b.emit_prim(r, PrimOp::BitAnd, &[k, c2], f_int(), sp())?;
            Ok(b.emit_prim(r, PrimOp::Shl, &[b1, c1], f_int(), sp())?.1)
        },
    )?);
    assert!(!check_key_binding(
        ZirCatalogEntry::BitSwizzleAffine,
        ZirWitnessDetail::BitSwizzle {
            width_bits: 2,
            basis_masks: vec![0b10, 0b01],
            inverse_masks: vec![0b10, 0b01],
            outer_affine: None,
        },
        dom03.clone(),
        false,
        |b, r, k, _| Ok(b.emit_prim(r, PrimOp::BitAnd, &[k, k], f_int(), sp())?.1),
    )?);
    assert!(!check_key_binding(
        ZirCatalogEntry::BitSwizzleAffine,
        ZirWitnessDetail::BitSwizzle {
            width_bits: 2,
            basis_masks: vec![0b10, 0b01],
            inverse_masks: vec![0b10, 0b01],
            outer_affine: None,
        },
        Some(DomainSummary::bottom()),
        false,
        |b, r, k, _| {
            let (_, c1) = b.emit_const(r, ConstVal::Int(Int::one()), f_int(), sp())?;
            Ok(b.emit_prim(r, PrimOp::Shr, &[k, c1], f_int(), sp())?.1)
        },
    )?);
    // width_bits = 64 with identity `k` on [0, 3] hits BigInt `two_pow_int(64)` & `width_mask_u64(64)`.
    let id64: Vec<u64> = (0..64).map(|i| 1u64 << i).collect();
    assert!(check_key_binding(
        ZirCatalogEntry::BitSwizzleAffine,
        ZirWitnessDetail::BitSwizzle {
            width_bits: 64,
            basis_masks: id64.clone(),
            inverse_masks: id64,
            outer_affine: None,
        },
        dom03,
        false,
        |_, _, k, _| Ok(k),
    )?);

    // 5. TuplePermute negative: non-TupleMake output.
    assert!(!check_key_binding(
        ZirCatalogEntry::TuplePermute,
        ZirWitnessDetail::Permutation(vec![1, 0]),
        None,
        false,
        |_, _, k, _| Ok(k),
    )?);
    Ok(())
}

#[test]
fn reindex_bind_direct_edges_diamond_outer_and_invalid_swizzle() -> TestRes {
    let mut interner = Interner::new();
    let fmain = interner.intern("bind_direct");
    let make_cert = |entry, detail, interner: &Interner| {
        let mut c = ZirInjectivityCert {
            catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
            entry,
            invertibility: ZirEdgeInvertibility::Bijective,
            requires_collision_atom: false,
            digest: Digest::ZERO,
            detail,
            sub_witnesses: Vec::new(),
        };
        c.digest = alpha_hash_cert(&c, interner);
        c
    };

    // 1. Affine: const-on-LHS Mul (`3 * k`), DAG diamond (`t = k + 1; t + t`),
    //    outer-region ref, non-Int const, 2nd param ref, bad cert digest/structure.
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(fmain, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(fid);
    // (a) `3 * (k + 1) + (k + 1)` = 4*k + 4 (const on LHS of Mul + DAG diamond).
    let (r_aff, p_aff) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, c1) = b.emit_const(r_aff, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, c3) = b.emit_const(r_aff, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, t) = b.emit_prim(r_aff, PrimOp::Add, &[p_aff[0], c1], f_int(), sp())?;
    let (_, m) = b.emit_prim(r_aff, PrimOp::Mul, &[c3, t], f_int(), sp())?;
    let (_, res_aff) = b.emit_prim(r_aff, PrimOp::Add, &[m, t], f_int(), sp())?;
    b.set_region_results(r_aff, &[res_aff])?;
    let (n_aff, _) = b.emit_lambda(rid, r_aff, 1, 1, &[], f_fn_int(), sp())?;

    // (b) Outer-region ref inside affine & swizzle body.
    let (r_out, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(r_out, &[ps[0]])?;
    let (n_out, _) = b.emit_lambda(rid, r_out, 1, 1, &[], f_fn_int(), sp())?;

    // (c) Non-Int const (`Bool`) inside affine & swizzle.
    let (r_bool, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, bt) = b.emit_const(r_bool, ConstVal::Bool(true), f_bool(), sp())?;
    b.set_region_results(r_bool, &[bt])?;
    let (n_bool, _) = b.emit_lambda(rid, r_bool, 1, 1, &[], f_fn_int(), sp())?;

    // (d) 2-param lambda returning 2nd param (RegionParam != k_param) + non-const shift + k|k + neg const.
    let (r_p2, p_p2) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    b.set_region_results(r_p2, &[p_p2[1]])?;
    let (n_p2, _) = b.emit_lambda(rid, r_p2, 2, 1, &[], f_fn_int(), sp())?;

    // (e) Swizzle DAG diamond `(k & 1) ^ (k & 1)`, `k | k`, negative const `-1`, non-const Shr, out-of-range Shr.
    let dom_no_iv = DomainSummary {
        interval: None,
        congruence: None,
        finite_set: None,
        is_bottom: false,
    };
    let mut f_no_iv = f_int();
    f_no_iv.domain = Some(dom_no_iv);
    let (r_sw_dia, p_sw_dia) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_no_iv)])?;
    let (_, sc1) = b.emit_const(r_sw_dia, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, st) = b.emit_prim(r_sw_dia, PrimOp::BitAnd, &[p_sw_dia[0], sc1], f_int(), sp())?;
    let (_, sx) = b.emit_prim(r_sw_dia, PrimOp::BitXor, &[st, st], f_int(), sp())?;
    b.set_region_results(r_sw_dia, &[sx])?;
    let (n_sw_dia, _) = b.emit_lambda(rid, r_sw_dia, 1, 1, &[], f_fn_int(), sp())?;

    let mut f_half_iv = f_int();
    f_half_iv.domain = Some(DomainSummary::from_interval(IntInterval {
        lo: None,
        hi: Some(Int::from(3)),
    }));
    let (r_sw_or, p_sw_or) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_half_iv)])?;
    let (_, sor) = b.emit_prim(
        r_sw_or,
        PrimOp::BitOr,
        &[p_sw_or[0], p_sw_or[0]],
        f_int(),
        sp(),
    )?;
    b.set_region_results(r_sw_or, &[sor])?;
    let (n_sw_or, _) = b.emit_lambda(rid, r_sw_or, 1, 1, &[], f_fn_int(), sp())?;

    let (r_sw_neg, p_sw_neg) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, cm1) = b.emit_const(r_sw_neg, ConstVal::Int(Int::from(-1)), f_int(), sp())?;
    let (_, sne) = b.emit_prim(r_sw_neg, PrimOp::BitXor, &[p_sw_neg[0], cm1], f_int(), sp())?;
    b.set_region_results(r_sw_neg, &[sne])?;
    let (n_sw_neg, _) = b.emit_lambda(rid, r_sw_neg, 1, 1, &[], f_fn_int(), sp())?;

    let (r_sw_sh, p_sw_sh) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, shc1) = b.emit_const(r_sw_sh, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, shlo) = b.emit_prim(r_sw_sh, PrimOp::BitAnd, &[p_sw_sh[0], shc1], f_int(), sp())?;
    let (_, shv) = b.emit_prim(r_sw_sh, PrimOp::Shr, &[shlo, shlo], f_int(), sp())?;
    b.set_region_results(r_sw_sh, &[shv])?;
    let (n_sw_sh, _) = b.emit_lambda(rid, r_sw_sh, 1, 1, &[], f_fn_int(), sp())?;

    let (r_sw_bigsh, p_sw_bigsh) =
        b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, bsh1) = b.emit_const(r_sw_bigsh, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, bsh2) = b.emit_const(r_sw_bigsh, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, bslo) = b.emit_prim(
        r_sw_bigsh,
        PrimOp::BitAnd,
        &[p_sw_bigsh[0], bsh1],
        f_int(),
        sp(),
    )?;
    let (_, bsv) = b.emit_prim(r_sw_bigsh, PrimOp::Shl, &[bslo, bsh2], f_int(), sp())?;
    b.set_region_results(r_sw_bigsh, &[bsv])?;
    let (n_sw_bigsh, _) = b.emit_lambda(rid, r_sw_bigsh, 1, 1, &[], f_fn_int(), sp())?;

    let (r_sw_id_no_dom, p_sw_id) =
        b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(r_sw_id_no_dom, &[p_sw_id[0]])?;
    let (n_sw_id, _) = b.emit_lambda(rid, r_sw_id_no_dom, 1, 1, &[], f_fn_int(), sp())?;

    b.set_region_results(rid, &[ps[0]])?;
    let m = b.finish();

    let c_aff = make_cert(
        ZirCatalogEntry::StrictMonotone,
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(4),
            offset: Int::from(4),
        },
        &interner,
    );
    assert!(verify_reindex_cert_and_key_fn(
        &m, n_aff, r_aff, 1, &c_aff, &interner
    ));
    assert!(!verify_reindex_cert_and_key_fn(
        &m, n_aff, r_aff, 9, &c_aff, &interner
    ));
    let mut bad_dig = c_aff.clone();
    bad_dig.digest = Digest::ZERO;
    assert!(!verify_reindex_cert_and_key_fn(
        &m, n_aff, r_aff, 1, &bad_dig, &interner
    ));
    let bad_struct = make_cert(
        ZirCatalogEntry::Identity,
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::zero(),
            offset: Int::zero(),
        },
        &interner,
    );
    assert!(!verify_reindex_cert_and_key_fn(
        &m,
        n_aff,
        r_aff,
        1,
        &bad_struct,
        &interner
    ));
    assert!(!verify_reindex_cert_and_key_fn(
        &m, n_out, r_out, 1, &c_aff, &interner
    ));
    assert!(!verify_reindex_cert_and_key_fn(
        &m, n_bool, r_bool, 1, &c_aff, &interner
    ));
    assert!(!verify_reindex_cert_and_key_fn(
        &m, n_p2, r_p2, 2, &c_aff, &interner
    ));

    let c_sw2 = make_cert(
        ZirCatalogEntry::BitSwizzleAffine,
        ZirWitnessDetail::BitSwizzle {
            width_bits: 2,
            basis_masks: vec![0b01, 0b10],
            inverse_masks: vec![0b01, 0b10],
            outer_affine: None,
        },
        &interner,
    );
    for (nid, body, pc) in [
        (n_out, r_out, 1),
        (n_bool, r_bool, 1),
        (n_p2, r_p2, 2),
        (n_sw_dia, r_sw_dia, 1),
        (n_sw_or, r_sw_or, 1),
        (n_sw_neg, r_sw_neg, 1),
        (n_sw_sh, r_sw_sh, 1),
        (n_sw_bigsh, r_sw_bigsh, 1),
        (n_sw_id, r_sw_id_no_dom, 1),
    ] {
        assert!(!verify_reindex_cert_and_key_fn(
            &m, nid, body, pc, &c_sw2, &interner
        ));
    }
    // Check `domain_proves_range_0_to_pow2` with `interval: None` and `lo: None`.
    let (r_id_no_iv, p_ni) = b_id_lambda_with_dom(
        &mut interner,
        Some(DomainSummary {
            interval: None,
            congruence: None,
            finite_set: None,
            is_bottom: false,
        }),
    )?;
    assert!(!verify_reindex_cert_and_key_fn(
        &r_id_no_iv,
        p_ni.0,
        p_ni.1,
        1,
        &c_sw2,
        &interner
    ));
    let (r_id_no_lo, p_nl) = b_id_lambda_with_dom(
        &mut interner,
        Some(DomainSummary::from_interval(IntInterval {
            lo: None,
            hi: Some(Int::from(3)),
        })),
    )?;
    assert!(!verify_reindex_cert_and_key_fn(
        &r_id_no_lo,
        p_nl.0,
        p_nl.1,
        1,
        &c_sw2,
        &interner
    ));
    let c_perm = make_cert(
        ZirCatalogEntry::TuplePermute,
        ZirWitnessDetail::Permutation(vec![1, 0]),
        &interner,
    );
    assert!(!verify_reindex_cert_and_key_fn(
        &m, n_out, r_out, 1, &c_perm, &interner
    ));
    Ok(())
}

fn b_id_lambda_with_dom(
    interner: &mut Interner,
    dom: Option<DomainSummary>,
) -> Result<(ZirModule, (NodeId, RegionId)), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        interner.intern("dom_l"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let mut kf = f_int();
    kf.domain = dom;
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(kf)])?;
    b.set_region_results(lr, &[lp[0]])?;
    let (ln, _) = b.emit_lambda(rid, lr, 1, 1, &[], f_fn_int(), sp())?;
    b.set_region_results(rid, &[ps[0]])?;
    Ok((b.finish(), (ln, lr)))
}

#[test]
fn verify_reindex_int_covers_map_remove_chained_reindex_theta_gamma_and_prims() -> TestRes {
    let mut interner = Interner::new();
    let fmain = interner.intern("pure_map_chain");
    let mut id_cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    id_cert.digest = alpha_hash_cert(&id_cert, &interner);
    let spec = ReindexEmitSpec {
        move_kind: RemapMoveKind::Repack,
        cert: id_cert,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
        keypath: None,
    };

    // 1. Positive: MapMake(pure arithmetic/bitwise value) -> MapSet -> MapRemove -> Theta map loop
    //    -> Gamma branch map -> Reindex1(has_val_fn: false) -> Reindex2 -> MapValues -> guarded fold
    //    with a Theta-computed pure Int `init_acc`.
    let build_base = |b: &mut ModuleBuilder| -> Result<_, Box<dyn Error>> {
        let (fid, rid, ps) = b.begin_function(
            fmain,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_bool())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, v1) = b.emit_prim(rid, PrimOp::Sub, &[ps[0], c1], f_int(), sp())?;
        let (_, v2) = b.emit_prim(rid, PrimOp::Neg, &[v1], f_int(), sp())?;
        let (_, v3) = b.emit_prim(rid, PrimOp::Abs, &[v2], f_int(), sp())?;
        let (_, v4) = b.emit_prim(rid, PrimOp::BitNot, &[v3], f_int(), sp())?;
        let (_, v5) = b.emit_prim(rid, PrimOp::BitOr, &[v4, c1], f_int(), sp())?;
        let (_, m0) = b.emit_prim(rid, PrimOp::MapMake, &[c1, v5], f_map_int(), sp())?;
        let (_, m1) = b.emit_prim(rid, PrimOp::MapSet, &[m0, ps[0], v3], f_map_int(), sp())?;
        let (_, m2) = b.emit_prim(rid, PrimOp::MapRemove, &[m1, c1], f_map_int(), sp())?;

        // Theta loop updating map & pure int accumulator.
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(f_map_int()), ParamSpec::new(f_int())],
        )?;
        let (_, f_false) = b.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
        let (_, next_i) = b.emit_prim(tb, PrimOp::Add, &[tp[1], c1], f_int(), sp())?;
        let (_, next_m) = b.emit_prim(
            tb,
            PrimOp::MapSet,
            &[tp[0], next_i, next_i],
            f_map_int(),
            sp(),
        )?;
        b.set_region_results(tb, &[f_false, next_m, next_i])?;
        let (_, to) = b.emit_theta(rid, tb, &[m2, c1], &[f_map_int(), f_int()], sp())?;

        // Gamma selecting map from GammaBranch param.
        let (gb0, gbp0) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_map_int())])?;
        b.set_region_results(gb0, &[gbp0[0]])?;
        let (gb1, gbp1) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_map_int())])?;
        b.set_region_results(gb1, &[gbp1[0]])?;
        let (_, mg) = b.emit_gamma(rid, ps[1], &[to[0]], &[gb0, gb1], &[f_map_int()], sp())?;

        let (kf1r, kf1p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(kf1r, &[kf1p[0]])?;
        let (_, kf1) = b.emit_lambda(rid, kf1r, 1, 1, &[], f_fn_int(), sp())?;
        let (_, m_re1) = b.emit_reindex(rid, mg[0], kf1, None, spec.clone(), f_map_int(), sp())?;
        Ok((fid, rid, m_re1, to[1]))
    };

    let mut b = ModuleBuilder::new();
    let (efid, erid, m_re1, init_acc) = build_base(&mut b)?;
    let (kf2r, kf2p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(kf2r, &[kf2p[0]])?;
    let (_, kf2) = b.emit_lambda(erid, kf2r, 1, 1, &[], f_fn_int(), sp())?;
    let (rn, mid) = b.emit_reindex(erid, m_re1, kf2, None, spec.clone(), f_map_int(), sp())?;
    let (mvn, vals) = b.emit_prim(erid, PrimOp::MapValues, &[mid], f_arr_int(), sp())?;
    let (fn_n, ans) = emit_guarded_fold(&mut b, erid, vals, init_acc)?;
    b.set_region_results(erid, &[ans])?;
    let before = b.finish();

    let mut a = ModuleBuilder::new();
    let (_, arid, am_re1, ainit_acc) = build_base(&mut a)?;
    let (amvn, avals) = a.emit_prim(arid, PrimOp::MapValues, &[am_re1], f_arr_int(), sp())?;
    let (_, aans) = emit_guarded_fold(&mut a, arid, avals, ainit_acc)?;
    a.set_region_results(arid, &[aans])?;
    let after = a.finish();

    let w = RecFuseWitness::RecContainerFuse {
        sub_kind: ContainerFuseSubKind::ReindexMapFold,
        caller_func: efid,
        caller_region: erid,
        producer_node: rn,
        consumer_node: mvn,
        intermediate_value: mid,
        aux_node: Some(fn_n),
        fused_node: amvn,
        is_affine_layout: true,
        uses_linear_stride: false,
        deforested_allocs: 1,
    };
    let cert = sign_step(&before, &after, w, &interner)?;
    verify_rec_fuse_cert(&before, &after, &cert, &interner)?;

    // 2. Negative: Theta inserting failure atom into Map(Int, Int) rejected as FailureOrderViolation.
    let boom = interner.intern("boom");
    let mut bn = ModuleBuilder::new();
    let (nfid, nrid, nps) = bn.begin_function(fmain, &[ParamSpec::new(f_map_int())], true, sp())?;
    bn.set_entry(nfid);
    let (ntb, ntp) = bn.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_map_int())])?;
    let (_, nf) = bn.emit_const(ntb, ConstVal::Bool(false), f_bool(), sp())?;
    let (_, nk) = bn.emit_const(ntb, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, nat) = bn.emit_const(ntb, ConstVal::Atom(boom), f_int(), sp())?;
    let (_, nms) = bn.emit_prim(ntb, PrimOp::MapSet, &[ntp[0], nk, nat], f_map_int(), sp())?;
    bn.set_region_results(ntb, &[nf, nms])?;
    let (_, nto) = bn.emit_theta(nrid, ntb, &[nps[0]], &[f_map_int()], sp())?;
    let (nkfr, nkfp) = bn.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    bn.set_region_results(nkfr, &[nkfp[0]])?;
    let (_, nkf) = bn.emit_lambda(nrid, nkfr, 1, 1, &[], f_fn_int(), sp())?;
    let (nrn, nmid) = bn.emit_reindex(nrid, nto[0], nkf, None, spec, f_map_int(), sp())?;
    let (nmvn, nvals) = bn.emit_prim(nrid, PrimOp::MapValues, &[nmid], f_arr_int(), sp())?;
    let (_, nz) = bn.emit_const(nrid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (nfn, nans) = emit_guarded_fold(&mut bn, nrid, nvals, nz)?;
    bn.set_region_results(nrid, &[nans])?;
    let bad_m = bn.finish();
    let bw = RecFuseWitness::RecContainerFuse {
        sub_kind: ContainerFuseSubKind::ReindexMapFold,
        caller_func: nfid,
        caller_region: nrid,
        producer_node: nrn,
        consumer_node: nmvn,
        intermediate_value: nmid,
        aux_node: Some(nfn),
        fused_node: NodeId(0),
        is_affine_layout: true,
        uses_linear_stride: false,
        deforested_allocs: 1,
    };
    let bc = sign_step(&bad_m, &bad_m, bw, &interner)?;
    assert!(matches!(
        verify_rec_fuse_cert(&bad_m, &bad_m, &bc, &interner),
        Err(RecFuseCheckError::FailureOrderViolation { .. })
    ));

    // 3. Direct edge coverage for `verify_reindex_map_and_init_pure_int` & `RecFuseModuleHasher`:
    //    DAG diamond in `init_acc`, `Reindex(has_val_fn: true)`, `Apply` map, `Div` init,
    //    non-Map, State-key Map, Unknown-val Map, and `Lambda` param predecessor.
    let io = interner.intern("io");
    let f_st_map = EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::State(io)),
        Box::new(ZirType::Int),
    ));
    let f_unk_map = EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::Unknown),
    ));
    let f_unk = EdgeFact::typed(ZirType::Unknown);

    let mut id_cert2 = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    id_cert2.digest = alpha_hash_cert(&id_cert2, &interner);
    let spec2 = ReindexEmitSpec {
        move_kind: RemapMoveKind::Repack,
        cert: id_cert2,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
        keypath: None,
    };

    let mut bd = ModuleBuilder::new();
    let (h_fid, h_rid, h_ps) = bd.begin_function(
        interner.intern("mk_map"),
        &[ParamSpec::new(f_map_int())],
        false,
        sp(),
    )?;
    bd.set_region_results(h_rid, &[h_ps[0]])?;

    let (dfid, drid, dps) = bd.begin_function(
        interner.intern("direct_int_cov"),
        &[
            ParamSpec::new(f_map_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_st_map),
            ParamSpec::new(f_unk_map),
            ParamSpec::new(f_unk),
        ],
        true,
        sp(),
    )?;
    bd.set_entry(dfid);
    // Diamond init_acc: `t = p1 + 1; t + t`.
    let (_, dc1) = bd.emit_const(drid, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, dt) = bd.emit_prim(drid, PrimOp::Add, &[dps[1], dc1], f_int(), sp())?;
    let (_, d_dia) = bd.emit_prim(drid, PrimOp::Add, &[dt, dt], f_int(), sp())?;
    let (_, d_div) = bd.emit_prim(drid, PrimOp::Div, &[dps[1], dc1], f_int(), sp())?;
    let (_, d_app) = bd.emit_apply(
        drid,
        ApplyTarget::Direct(h_fid),
        &[dps[0]],
        &[f_map_int()],
        sp(),
    )?;
    let (kfr, kfp) = bd.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    bd.set_region_results(kfr, &[kfp[0]])?;
    let (_, kf) = bd.emit_lambda(drid, kfr, 1, 1, &[], f_fn_int(), sp())?;
    let (vfr, vfp) = bd.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    bd.set_region_results(vfr, &[vfp[0]])?;
    let (_, vf) = bd.emit_lambda(drid, vfr, 1, 1, &[], f_fn_int(), sp())?;
    let (_, m_vfn) = bd.emit_reindex(drid, dps[0], kf, Some(vf), spec2, f_map_int(), sp())?;
    let (l_r, l_p) = bd.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_map_int()), ParamSpec::new(f_int())],
    )?;
    bd.set_region_results(l_r, &[l_p[1]])?;
    let _ = bd.emit_lambda(drid, l_r, 2, 1, &[], f_fn_int(), sp())?;
    bd.set_region_results(drid, &[d_dia])?;
    let dm = bd.finish();
    let mut rmap = vec![None; dm.nodes.len()];
    for (i, info) in dm.remaps.iter().enumerate() {
        rmap[info.node.0 as usize] = Some(i);
    }

    assert!(verify_reindex_map_and_init_pure_int(
        &dm, drid, dps[0], d_dia, &rmap
    ));
    assert!(!verify_reindex_map_and_init_pure_int(
        &dm, drid, dps[1], d_dia, &rmap
    ));
    assert!(!verify_reindex_map_and_init_pure_int(
        &dm, drid, dps[2], d_dia, &rmap
    ));
    assert!(!verify_reindex_map_and_init_pure_int(
        &dm, drid, dps[3], d_dia, &rmap
    ));
    assert!(!verify_reindex_map_and_init_pure_int(
        &dm, drid, d_app[0], d_dia, &rmap
    ));
    assert!(!verify_reindex_map_and_init_pure_int(
        &dm, drid, m_vfn, d_dia, &rmap
    ));
    assert!(!verify_reindex_map_and_init_pure_int(
        &dm, drid, dps[0], dps[4], &rmap
    ));
    assert!(!verify_reindex_map_and_init_pure_int(
        &dm, drid, dps[0], d_div, &rmap
    ));
    assert!(!verify_reindex_map_and_init_pure_int(
        &dm, drid, l_p[0], d_dia, &rmap
    ));
    assert!(!verify_reindex_map_and_init_pure_int(
        &dm, drid, dps[0], l_p[1], &rmap
    ));

    // 4. `RecFuseModuleHasher`: mismatched expected digest -> fallback + mid-run `Ok(None)` fallback.
    let orders = compute_module_region_orders(&dm)?;
    let kp_idx = vec![None; dm.values.len()];
    let mut h_mismatch =
        RecFuseModuleHasher::new(&dm, &orders, &rmap, &kp_idx, Digest::ZERO, &interner)?;
    let d_fb = h_mismatch.update_func(&dm, &orders, &rmap, &kp_idx, dfid, &interner)?;
    assert_eq!(d_fb, alpha_hash_module(&dm, &interner)?);

    // Initialize incremental hasher on a clean 2-func module, then call `update_func` with
    // `dm` (which has both meta + direct call in `dfid`) so `hash_one_func` returns `Ok(None)`!
    let mut bc_mod = ModuleBuilder::new();
    let (c0, cr0, cp0) = bc_mod.begin_function(
        interner.intern("c0"),
        &[ParamSpec::new(f_int())],
        false,
        sp(),
    )?;
    bc_mod.set_region_results(cr0, &[cp0[0]])?;
    let (c1, cr1, cp1) = bc_mod.begin_function(
        interner.intern("c1"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    bc_mod.set_entry(c1);
    let (_, co) = bc_mod.emit_apply(cr1, ApplyTarget::Direct(c0), &[cp1[0]], &[f_int()], sp())?;
    bc_mod.set_region_results(cr1, &[co[0]])?;
    let clean_m = bc_mod.finish();
    let clean_orders = compute_module_region_orders(&clean_m)?;
    let clean_rmap = vec![None; clean_m.nodes.len()];
    let clean_kp = vec![None; clean_m.values.len()];
    let clean_d = alpha_hash_module(&clean_m, &interner)?;
    let mut h_inc = RecFuseModuleHasher::new(
        &clean_m,
        &clean_orders,
        &clean_rmap,
        &clean_kp,
        clean_d,
        &interner,
    )?;
    let d_mid_fb = h_inc.update_func(&dm, &orders, &rmap, &kp_idx, dfid, &interner)?;
    assert_eq!(d_mid_fb, alpha_hash_module(&dm, &interner)?);
    Ok(())
}
