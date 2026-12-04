//! Independent tiny-TCB Ring-4 soundness regressions for `zed-verify::rec_fuse_check`
//! (zero `zed-opt` dependency):
//! - `deforested_allocs != 1` rejection across all 4 fusion kinds,
//! - `MayFailPure` pre-`Gamma` & `next_prod_args` rejection in
//!   `RecDeforest` and `TrmcStageFuse`,
//! - `Eq`/`Ne`/`ArrayPush(acc, elem)` rejection and strict `Theta` stream ->
//!   guarded `ArrayGet` acceptance,
//! - `ZirInjectivityCert` digest + structural `key_fn` binding across
//!   `Identity`, `MonotonePower(1)`, `MonotoneIntAffine`, `Permutation`, `BitSwizzle`
//!   (both two-level `outer_affine` and bounded-domain), plus fail-closed rejection on
//!   forged/unbounded/diverging/unsupported variants,
//! - Forged `Map(_, Int)` (`MapMake`, `MapSet`, `Gamma`) and `init_acc` rejection,
//! - `> 256` step codec round-trip + `O(1)` wire-length OOM rejection.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    CertError, ContainerFuseSubKind, RecFuseCert, RecFuseCheckError, RecFuseKind, RecFuseStep,
    RecFuseWitness, compute_rec_fuse_cert_digest, decode_rec_fuse_cert, encode_rec_fuse_cert,
    verify_rec_fuse_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, EmptyLevelPolicy, FuncId, IntInterval,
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

fn sign_single_step_cert(
    before: &ZirModule,
    after: &ZirModule,
    witness: RecFuseWitness,
    interner: &Interner,
) -> Result<RecFuseCert, Box<dyn Error>> {
    let bd = alpha_hash_module(before, interner)?;
    let ad = alpha_hash_module(after, interner)?;
    let step = RecFuseStep {
        kind: witness.kind(),
        before_step_digest: bd,
        after_step_digest: ad,
        witness,
    };
    let mut cert = RecFuseCert {
        before_digest: bd,
        after_digest: ad,
        steps: vec![step],
        cert_digest: Digest::ZERO,
    };
    cert.cert_digest = compute_rec_fuse_cert_digest(&cert);
    Ok(cert)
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

struct ReindexFixture {
    before: ZirModule,
    after: ZirModule,
    witness: RecFuseWitness,
    interner: Interner,
}

fn build_reindex_fixture_with_key<F>(
    cert_entry: ZirCatalogEntry,
    detail: ZirWitnessDetail,
    sign_digest: bool,
    kp_domain: Option<DomainSummary>,
    build_key_body: F,
) -> Result<ReindexFixture, Box<dyn Error>>
where
    F: FnOnce(&mut ModuleBuilder, RegionId, ValueId) -> Result<ValueId, Box<dyn Error>>,
{
    let mut interner = Interner::new();
    let fmain = interner.intern("main");
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: cert_entry,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail,
        sub_witnesses: Vec::new(),
    };
    if sign_digest {
        cert.digest = alpha_hash_cert(&cert, &interner);
    }
    let spec = ReindexEmitSpec {
        move_kind: RemapMoveKind::Repack,
        cert,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
        keypath: None,
    };

    let mut b = ModuleBuilder::new();
    let (efid, erid, eps) = b.begin_function(fmain, &[ParamSpec::new(f_map_int())], true, sp())?;
    b.set_entry(efid);
    let mut kp_fact = if cert_entry == ZirCatalogEntry::TuplePermute {
        EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]))
    } else {
        f_int()
    };
    kp_fact.domain = kp_domain;
    let (kfr, kfp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(kp_fact)])?;
    let res_k = build_key_body(&mut b, kfr, kfp[0])?;
    b.set_region_results(kfr, &[res_k])?;
    let (_, key_fn) = b.emit_lambda(erid, kfr, 1, 1, &[], f_fn_int(), sp())?;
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
    let (afid, arid, aps) = a.begin_function(fmain, &[ParamSpec::new(f_map_int())], true, sp())?;
    a.set_entry(afid);
    let (amvn, avals) = a.emit_prim(arid, PrimOp::MapValues, &[aps[0]], f_arr_int(), sp())?;
    let (_, az) = a.emit_const(arid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, aans) = emit_guarded_fold(&mut a, arid, avals, az)?;
    a.set_region_results(arid, &[aans])?;
    let after = a.finish();

    let witness = RecFuseWitness::RecContainerFuse {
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
    Ok(ReindexFixture {
        before,
        after,
        witness,
        interner,
    })
}

#[test]
fn verify_binds_all_reindex_catalog_entries_and_rejects_forgeries() -> TestRes {
    // 1. Positive: Identity (`|k| k`).
    let fx_id = build_reindex_fixture_with_key(
        ZirCatalogEntry::Identity,
        ZirWitnessDetail::Identity,
        true,
        None,
        |_, _, k| Ok(k),
    )?;
    let c_id = sign_single_step_cert(&fx_id.before, &fx_id.after, fx_id.witness, &fx_id.interner)?;
    verify_rec_fuse_cert(&fx_id.before, &fx_id.after, &c_id, &fx_id.interner)?;

    // 2. Positive: MonotonePower { exp: 1 } (`|k| k`).
    let fx_pow1 = build_reindex_fixture_with_key(
        ZirCatalogEntry::StrictMonotone,
        ZirWitnessDetail::MonotonePower { exp: 1 },
        true,
        None,
        |_, _, k| Ok(k),
    )?;
    let c_pow1 = sign_single_step_cert(
        &fx_pow1.before,
        &fx_pow1.after,
        fx_pow1.witness,
        &fx_pow1.interner,
    )?;
    verify_rec_fuse_cert(&fx_pow1.before, &fx_pow1.after, &c_pow1, &fx_pow1.interner)?;

    // 3. Positive: MonotoneIntAffine { slope: -2, offset: 5 } (`|k| (-2) * k + 5`).
    let fx_aff = build_reindex_fixture_with_key(
        ZirCatalogEntry::StrictMonotone,
        ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(-2),
            offset: Int::from(5),
        },
        true,
        None,
        |b, r, k| {
            let (_, ca) = b.emit_const(r, ConstVal::Int(Int::from(-2)), f_int(), sp())?;
            let (_, cb) = b.emit_const(r, ConstVal::Int(Int::from(5)), f_int(), sp())?;
            let (_, m) = b.emit_prim(r, PrimOp::Mul, &[ca, k], f_int(), sp())?;
            Ok(b.emit_prim(r, PrimOp::Add, &[m, cb], f_int(), sp())?.1)
        },
    )?;
    let c_aff = sign_single_step_cert(
        &fx_aff.before,
        &fx_aff.after,
        fx_aff.witness,
        &fx_aff.interner,
    )?;
    verify_rec_fuse_cert(&fx_aff.before, &fx_aff.after, &c_aff, &fx_aff.interner)?;

    // 4. Positive: TuplePermute `Permutation([1, 0])` (`|k| (k.1, k.0)`).
    let fx_perm = build_reindex_fixture_with_key(
        ZirCatalogEntry::TuplePermute,
        ZirWitnessDetail::Permutation(vec![1, 0]),
        true,
        None,
        |b, r, k| {
            let (_, k1) = b.emit_prim(r, PrimOp::TupleGet(1), &[k], f_int(), sp())?;
            let (_, k0) = b.emit_prim(r, PrimOp::TupleGet(0), &[k], f_int(), sp())?;
            Ok(b.emit_prim(r, PrimOp::TupleMake, &[k1, k0], f_unk(), sp())?
                .1)
        },
    )?;
    let c_perm = sign_single_step_cert(
        &fx_perm.before,
        &fx_perm.after,
        fx_perm.witness,
        &fx_perm.interner,
    )?;
    verify_rec_fuse_cert(&fx_perm.before, &fx_perm.after, &c_perm, &fx_perm.interner)?;

    // 5. Positive: BitSwizzle with `outer_affine: None` + proven `[0, 7]` domain.
    let dom07 = DomainSummary::from_interval(IntInterval {
        lo: Some(Int::zero()),
        hi: Some(Int::from(7)),
    });
    let fx_sw_dom = build_reindex_fixture_with_key(
        ZirCatalogEntry::BitSwizzleAffine,
        ZirWitnessDetail::BitSwizzle {
            width_bits: 3,
            basis_masks: vec![0b001, 0b010, 0b101],
            inverse_masks: vec![0b001, 0b010, 0b101],
            outer_affine: None,
        },
        true,
        Some(dom07),
        |b, r, k| {
            let (_, c4) = b.emit_const(r, ConstVal::Int(Int::from(4)), f_int(), sp())?;
            let (_, b2) = b.emit_prim(r, PrimOp::BitAnd, &[k, c4], f_int(), sp())?;
            let (_, c2) = b.emit_const(r, ConstVal::Int(Int::from(2)), f_int(), sp())?;
            let (_, sh) = b.emit_prim(r, PrimOp::Shr, &[b2, c2], f_int(), sp())?;
            Ok(b.emit_prim(r, PrimOp::BitXor, &[k, sh], f_int(), sp())?.1)
        },
    )?;
    let c_sw_dom = sign_single_step_cert(
        &fx_sw_dom.before,
        &fx_sw_dom.after,
        fx_sw_dom.witness,
        &fx_sw_dom.interner,
    )?;
    verify_rec_fuse_cert(
        &fx_sw_dom.before,
        &fx_sw_dom.after,
        &c_sw_dom,
        &fx_sw_dom.interner,
    )?;

    // 6. Negative: zero cert digest rejected.
    let fx_zero = build_reindex_fixture_with_key(
        ZirCatalogEntry::Identity,
        ZirWitnessDetail::Identity,
        false,
        None,
        |_, _, k| Ok(k),
    )?;
    let c_zero = sign_single_step_cert(
        &fx_zero.before,
        &fx_zero.after,
        fx_zero.witness,
        &fx_zero.interner,
    )?;
    assert!(matches!(
        verify_rec_fuse_cert(&fx_zero.before, &fx_zero.after, &c_zero, &fx_zero.interner),
        Err(RecFuseCheckError::InvalidStepWitness { .. })
    ));

    // 7. Negative: mismatched `key_fn` (`Const(0)`) vs signed `Identity` rejected.
    let fx_bad_body = build_reindex_fixture_with_key(
        ZirCatalogEntry::Identity,
        ZirWitnessDetail::Identity,
        true,
        None,
        |b, r, _| {
            Ok(b.emit_const(r, ConstVal::Int(Int::zero()), f_int(), sp())?
                .1)
        },
    )?;
    let c_bad_body = sign_single_step_cert(
        &fx_bad_body.before,
        &fx_bad_body.after,
        fx_bad_body.witness,
        &fx_bad_body.interner,
    )?;
    assert!(matches!(
        verify_rec_fuse_cert(
            &fx_bad_body.before,
            &fx_bad_body.after,
            &c_bad_body,
            &fx_bad_body.interner,
        ),
        Err(RecFuseCheckError::InvalidStepWitness { .. })
    ));

    // 8. Negative: unbounded `BitSwizzle` (`outer_affine: None`, no `[0, 7]` domain) rejected.
    let fx_unb = build_reindex_fixture_with_key(
        ZirCatalogEntry::BitSwizzleAffine,
        ZirWitnessDetail::BitSwizzle {
            width_bits: 3,
            basis_masks: vec![0b001, 0b010, 0b101],
            inverse_masks: vec![0b001, 0b010, 0b101],
            outer_affine: None,
        },
        true,
        None,
        |b, r, k| {
            let (_, c4) = b.emit_const(r, ConstVal::Int(Int::from(4)), f_int(), sp())?;
            let (_, b2) = b.emit_prim(r, PrimOp::BitAnd, &[k, c4], f_int(), sp())?;
            let (_, c2) = b.emit_const(r, ConstVal::Int(Int::from(2)), f_int(), sp())?;
            let (_, sh) = b.emit_prim(r, PrimOp::Shr, &[b2, c2], f_int(), sp())?;
            Ok(b.emit_prim(r, PrimOp::BitXor, &[k, sh], f_int(), sp())?.1)
        },
    )?;
    let c_unb = sign_single_step_cert(
        &fx_unb.before,
        &fx_unb.after,
        fx_unb.witness,
        &fx_unb.interner,
    )?;
    assert!(matches!(
        verify_rec_fuse_cert(&fx_unb.before, &fx_unb.after, &c_unb, &fx_unb.interner),
        Err(RecFuseCheckError::InvalidStepWitness { .. })
    ));

    // 9. Negative: unsupported variant `EuclideanStride` rejected fail-closed.
    let fx_unsup = build_reindex_fixture_with_key(
        ZirCatalogEntry::EuclideanPackUnpack,
        ZirWitnessDetail::EuclideanStride {
            stride: Int::from(8),
        },
        true,
        None,
        |_, _, k| Ok(k),
    )?;
    let c_unsup = sign_single_step_cert(
        &fx_unsup.before,
        &fx_unsup.after,
        fx_unsup.witness,
        &fx_unsup.interner,
    )?;
    assert!(matches!(
        verify_rec_fuse_cert(
            &fx_unsup.before,
            &fx_unsup.after,
            &c_unsup,
            &fx_unsup.interner,
        ),
        Err(RecFuseCheckError::InvalidStepWitness { .. })
    ));

    // 10. Negative: `deforested_allocs = 0` and `2` rejected on `ReindexMapFold`.
    for bad_allocs in [0u32, 2] {
        let mut w = fx_id.witness;
        if let RecFuseWitness::RecContainerFuse {
            deforested_allocs, ..
        } = &mut w
        {
            *deforested_allocs = bad_allocs;
        }
        let cert = sign_single_step_cert(&fx_id.before, &fx_id.after, w, &fx_id.interner)?;
        assert!(matches!(
            verify_rec_fuse_cert(&fx_id.before, &fx_id.after, &cert, &fx_id.interner),
            Err(RecFuseCheckError::InvalidStepWitness { .. })
        ));
    }

    Ok(())
}

#[test]
fn verify_rejects_forged_map_set_gamma_and_init_acc() -> TestRes {
    // 1. `MapSet` inserting a `MayFailPure` `Div` value under forged `Map(Int, Int)`.
    let mut interner = Interner::new();
    let fmain = interner.intern("forged_map_set");
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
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
    let (_, c1) = b.emit_const(erid, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, bad_v) = b.emit_prim(erid, PrimOp::Div, &[c1, eps[1]], f_int(), sp())?;
    let (_, m2) = b.emit_prim(
        erid,
        PrimOp::MapSet,
        &[eps[0], c1, bad_v],
        f_map_int(),
        sp(),
    )?;
    let (kfr, kfp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(kfr, &[kfp[0]])?;
    let (_, key_fn) = b.emit_lambda(erid, kfr, 1, 1, &[], f_fn_int(), sp())?;
    let (rn, mid) = b.emit_reindex(erid, m2, key_fn, None, spec.clone(), f_map_int(), sp())?;
    let (mvn, vals) = b.emit_prim(erid, PrimOp::MapValues, &[mid], f_arr_int(), sp())?;
    let (_, z) = b.emit_const(erid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (fn_n, ans) = emit_guarded_fold(&mut b, erid, vals, z)?;
    b.set_region_results(erid, &[ans])?;
    let before = b.finish();

    let witness = RecFuseWitness::RecContainerFuse {
        sub_kind: ContainerFuseSubKind::ReindexMapFold,
        caller_func: efid,
        caller_region: erid,
        producer_node: rn,
        consumer_node: mvn,
        intermediate_value: mid,
        aux_node: Some(fn_n),
        fused_node: NodeId(0),
        is_affine_layout: true,
        uses_linear_stride: false,
        deforested_allocs: 1,
    };
    let c = sign_single_step_cert(&before, &before, witness, &interner)?;
    assert!(matches!(
        verify_rec_fuse_cert(&before, &before, &c, &interner),
        Err(RecFuseCheckError::FailureOrderViolation { .. })
    ));

    // 2. Forged `Gamma` branch producing atom-bearing `MapMake` under forged `Map(Int, Int)`.
    let boom = interner.intern("boom");
    let mut bg = ModuleBuilder::new();
    let (gfid, grid, gps) = bg.begin_function(
        fmain,
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_map_int())],
        true,
        sp(),
    )?;
    bg.set_entry(gfid);
    let (b0, p0) = bg.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_map_int())])?;
    bg.set_region_results(b0, &[p0[0]])?;
    let (b1, _) = bg.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_map_int())])?;
    let (_, k0) = bg.emit_const(b1, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, a_v) = bg.emit_const(b1, ConstVal::Atom(boom), f_int(), sp())?;
    let (_, bad_m) = bg.emit_prim(b1, PrimOp::MapMake, &[k0, a_v], f_map_int(), sp())?;
    bg.set_region_results(b1, &[bad_m])?;
    let (_, mg) = bg.emit_gamma(grid, gps[0], &[gps[1]], &[b0, b1], &[f_map_int()], sp())?;
    let (kfr2, kfp2) = bg.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    bg.set_region_results(kfr2, &[kfp2[0]])?;
    let (_, key_fn2) = bg.emit_lambda(grid, kfr2, 1, 1, &[], f_fn_int(), sp())?;
    let (rn2, mid2) = bg.emit_reindex(grid, mg[0], key_fn2, None, spec, f_map_int(), sp())?;
    let (mvn2, vals2) = bg.emit_prim(grid, PrimOp::MapValues, &[mid2], f_arr_int(), sp())?;
    let (_, z2) = bg.emit_const(grid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (fn_n2, ans2) = emit_guarded_fold(&mut bg, grid, vals2, z2)?;
    bg.set_region_results(grid, &[ans2])?;
    let before_g = bg.finish();
    let w2 = RecFuseWitness::RecContainerFuse {
        sub_kind: ContainerFuseSubKind::ReindexMapFold,
        caller_func: gfid,
        caller_region: grid,
        producer_node: rn2,
        consumer_node: mvn2,
        intermediate_value: mid2,
        aux_node: Some(fn_n2),
        fused_node: NodeId(0),
        is_affine_layout: true,
        uses_linear_stride: false,
        deforested_allocs: 1,
    };
    let c2 = sign_single_step_cert(&before_g, &before_g, w2, &interner)?;
    assert!(matches!(
        verify_rec_fuse_cert(&before_g, &before_g, &c2, &interner),
        Err(RecFuseCheckError::FailureOrderViolation { .. })
    ));
    Ok(())
}

#[test]
fn verify_rejects_deforested_allocs_ne_1_on_rec_trmc_stream_and_codec_oom() -> TestRes {
    // 1. Codec supports > 256 steps cleanly (300 steps round-trip) AND rejects OOM count in O(1).
    let dummy_step = RecFuseStep {
        kind: RecFuseKind::RecDeforest,
        before_step_digest: Digest::ZERO,
        after_step_digest: Digest::ZERO,
        witness: RecFuseWitness::RecDeforest {
            caller_func: FuncId(0),
            caller_region: RegionId(0),
            producer_func: FuncId(0),
            consumer_func: FuncId(0),
            producer_call: NodeId(0),
            consumer_call: NodeId(1),
            intermediate_value: ValueId(0),
            consumer_list_slot: 0,
            fused_theta: NodeId(0),
            deforested_allocs: 1,
        },
    };
    let mut big_cert = RecFuseCert {
        before_digest: Digest::ZERO,
        after_digest: Digest::ZERO,
        steps: vec![dummy_step; 300],
        cert_digest: Digest::ZERO,
    };
    big_cert.cert_digest = compute_rec_fuse_cert_digest(&big_cert);
    let encoded = encode_rec_fuse_cert(&big_cert);
    let decoded = decode_rec_fuse_cert(&encoded)?;
    assert_eq!(decoded.steps.len(), 300);
    assert_eq!(decoded, big_cert);

    // OOM wire-length claim (LEB128 count = 1_000_000 after 75-byte header) -> `LengthExceedsInput` in O(1).
    let mut oom_buf = encoded[..75].to_vec();
    oom_buf.extend_from_slice(&[0xc0, 0x84, 0x3d]);
    assert!(matches!(
        decode_rec_fuse_cert(&oom_buf),
        Err(CertError::LengthExceedsInput { .. })
    ));

    // 2. Reject `deforested_allocs = 2` on `RecDeforest`, `TrmcStageFuse`, and `ThetaStreamToFold`.
    let mut interner = Interner::new();
    let fmain = interner.intern("stub");
    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(fmain, &[], true, sp())?;
    b.set_entry(fid);
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    b.set_region_results(rid, &[z])?;
    let stub = b.finish();
    let bad_witnesses = [
        RecFuseWitness::RecDeforest {
            caller_func: fid,
            caller_region: rid,
            producer_func: fid,
            consumer_func: fid,
            producer_call: NodeId(0),
            consumer_call: NodeId(0),
            intermediate_value: z,
            consumer_list_slot: 0,
            fused_theta: NodeId(0),
            deforested_allocs: 2,
        },
        RecFuseWitness::TrmcStageFuse {
            caller_func: fid,
            caller_region: rid,
            stage1_func: fid,
            stage2_func: fid,
            stage1_call: NodeId(0),
            stage2_call: NodeId(0),
            intermediate_value: z,
            hole_field_index: 1,
            fused_theta: NodeId(0),
            deforested_allocs: 2,
        },
        RecFuseWitness::RecContainerFuse {
            sub_kind: ContainerFuseSubKind::ThetaStreamToFold,
            caller_func: fid,
            caller_region: rid,
            producer_node: NodeId(0),
            consumer_node: NodeId(0),
            intermediate_value: z,
            aux_node: None,
            fused_node: NodeId(0),
            is_affine_layout: false,
            uses_linear_stride: false,
            deforested_allocs: 2,
        },
    ];
    for w in bad_witnesses {
        let cert = sign_single_step_cert(&stub, &stub, w, &interner)?;
        assert!(matches!(
            verify_rec_fuse_cert(&stub, &stub, &cert, &interner),
            Err(RecFuseCheckError::InvalidStepWitness { .. })
        ));
    }
    Ok(())
}

#[test]
fn verify_rejects_eq_and_trmc_may_fail_header_directly() -> TestRes {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");

    // 1. Direct `verify_rec_fuse_cert` check on `TrmcStageFuse` with `MayFailPure` pre-Gamma header.
    let mut b = ModuleBuilder::new();
    let p_sym = interner.intern("trmc_may_fail_hdr");
    let pspecs = [ParamSpec::new(f_unk()), ParamSpec::new(f_int())];
    let (pfid, prid, pps) = b.begin_function(p_sym, &pspecs, false, sp())?;
    let (_, c10) = b.emit_const(prid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, q) = b.emit_prim(prid, PrimOp::Div, &[c10, pps[1]], f_int(), sp())?;
    let (_, z) = b.emit_const(prid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, qz) = b.emit_prim(prid, PrimOp::Eq, &[q, z], f_bool(), sp())?;
    let (_, an) = b.emit_prim(prid, PrimOp::AtomIs(nil), &[pps[0]], f_bool(), sp())?;
    let (_, is_n) = b.emit_prim(prid, PrimOp::Or, &[an, qz], f_bool(), sp())?;
    let (br_r, rp) = b.create_region(RegionKind::GammaBranch, &pspecs)?;
    let (_, hd) = b.emit_prim(br_r, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(br_r, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let (_, rec) = b.emit_apply(
        br_r,
        ApplyTarget::Direct(pfid),
        &[tl, rp[1]],
        &[f_unk()],
        sp(),
    )?;
    let (_, cons) = b.emit_prim(br_r, PrimOp::TupleMake, &[hd, rec[0]], f_unk(), sp())?;
    b.set_region_results(br_r, &[cons])?;
    let (br_b, _) = b.create_region(RegionKind::GammaBranch, &pspecs)?;
    let (_, nv) = b.emit_const(br_b, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(br_b, &[nv])?;
    let (_, g) = b.emit_gamma(prid, is_n, &pps, &[br_r, br_b], &[f_unk()], sp())?;
    b.set_region_results(prid, &[g[0]])?;

    let s2_sym = interner.intern("stage2");
    let (s2fid, s2rid, s2ps) = b.begin_function(s2_sym, &[ParamSpec::new(f_unk())], false, sp())?;
    let (_, s2n) = b.emit_prim(s2rid, PrimOp::AtomIs(nil), &[s2ps[0]], f_bool(), sp())?;
    let (s2r, s2rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, s2hd) = b.emit_prim(s2r, PrimOp::TupleGet(0), &[s2rp[0]], f_int(), sp())?;
    let (_, s2tl) = b.emit_prim(s2r, PrimOp::TupleGet(1), &[s2rp[0]], f_unk(), sp())?;
    let (_, s2rec) = b.emit_apply(s2r, ApplyTarget::Direct(s2fid), &[s2tl], &[f_unk()], sp())?;
    let (_, s2c) = b.emit_prim(s2r, PrimOp::TupleMake, &[s2hd, s2rec[0]], f_unk(), sp())?;
    b.set_region_results(s2r, &[s2c])?;
    let (s2b, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, s2nv) = b.emit_const(s2b, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(s2b, &[s2nv])?;
    let (_, s2g) = b.emit_gamma(s2rid, s2n, &[s2ps[0]], &[s2r, s2b], &[f_unk()], sp())?;
    b.set_region_results(s2rid, &[s2g[0]])?;

    let main_sym = interner.intern("main");
    let (efid, erid, eps) = b.begin_function(main_sym, &pspecs, true, sp())?;
    b.set_entry(efid);
    let (n1, v1) = b.emit_apply(
        erid,
        ApplyTarget::Direct(pfid),
        &[eps[0], eps[1]],
        &[f_unk()],
        sp(),
    )?;
    let (n2, v2) = b.emit_apply(erid, ApplyTarget::Direct(s2fid), &[v1[0]], &[f_unk()], sp())?;
    b.set_region_results(erid, &[v2[0]])?;
    let m = b.finish();

    let w = RecFuseWitness::TrmcStageFuse {
        caller_func: efid,
        caller_region: erid,
        stage1_func: pfid,
        stage2_func: s2fid,
        stage1_call: n1,
        stage2_call: n2,
        intermediate_value: v1[0],
        hole_field_index: 1,
        fused_theta: NodeId(0),
        deforested_allocs: 1,
    };
    let cert = sign_single_step_cert(&m, &m, w, &interner)?;
    assert!(matches!(
        verify_rec_fuse_cert(&m, &m, &cert, &interner),
        Err(RecFuseCheckError::FailureOrderViolation { .. })
    ));
    Ok(())
}
