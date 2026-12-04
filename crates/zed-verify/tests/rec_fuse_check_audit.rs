//! Standalone TCB audit and adversarial tamper-rejection suite for
//! `zed-verify::rec_fuse_check` (zero dependency on `zed-opt`).
//!
//! Exercises:
//! 1. Positive verification of `ReindexMapFold` (Entry-5 affine + Entry-10 GF(2) XOR
//!    non-affine swizzle) and identity certificates.
//! 2. Exhaustive adversarial tamper rejections across every `RecFuseCheckError` variant
//!    (forged digests, broken chains, escaped/aliased intermediates, keypath-pinned
//!    intermediates, impure/state-bearing reorder, failure-atom violations, missing
//!    `Unique -> Shared` downgrade, corrupted TRMC linearity, and non-affine Entry-10
//!    XOR swizzle claiming `uses_linear_stride = true`).
//! 3. Canonical binary codec round-trips + full byte-by-byte prefix truncation across
//!    all 3 witness kinds and anti-OOM step-count guard.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    CERT_FORMAT_VERSION, CERT_MAGIC, ContainerFuseSubKind, KIND_REC_FUSE_CERT, MAX_REC_FUSE_STEPS,
    RecFuseCert, RecFuseCheckError, RecFuseKind, RecFuseStep, RecFuseWitness,
    compute_rec_fuse_cert_digest, decode_rec_fuse_cert, encode_rec_fuse_cert, verify_rec_fuse_cert,
    verify_rec_fuse_step,
};
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, FuncId, KeyPath, KeyStep,
    LineageTransform, ModuleBuilder, NodeId, OriginDescriptor, ParamSpec, PortOp, PrimOp, RegionId,
    RegionKind, ReindexEmitSpec, RemapMoveKind, ValueId, ValueKeyPath,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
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

fn sign_cert(before_digest: Digest, after_digest: Digest, steps: Vec<RecFuseStep>) -> RecFuseCert {
    let mut cert = RecFuseCert {
        before_digest,
        after_digest,
        steps,
        cert_digest: zdig(),
    };
    cert.cert_digest = compute_rec_fuse_cert_digest(&cert);
    cert
}

fn affine_cert(interner: &Interner) -> ZirInjectivityCert {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zdig(),
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(2),
            offset: Int::from(1),
        },
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

fn xor_swizzle_cert(interner: &Interner) -> ZirInjectivityCert {
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::BitSwizzleAffine,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zdig(),
        detail: ZirWitnessDetail::BitSwizzle {
            width_bits: 3,
            basis_masks: vec![0b001, 0b010, 0b101],
            inverse_masks: vec![0b001, 0b010, 0b101],
            outer_affine: Some((Int::from(8), Int::zero())),
        },
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, interner);
    cert
}

fn emit_guarded_fold(
    b: &mut ModuleBuilder,
    rid: RegionId,
    arr_val: ValueId,
    init_acc: ValueId,
    op: PrimOp,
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
    let (_, nacc) = b.emit_prim(tb, op, &[tp[1], elem], f_int(), sp())?;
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

struct ReindexPair {
    before: ZirModule,
    after: ZirModule,
    cert: RecFuseCert,
    interner: Interner,
    reindex_node: NodeId,
    mid_val: ValueId,
}

fn build_reindex_pair(
    affine: bool,
    op: PrimOp,
    uses_linear_stride: bool,
    fallible_key_fn: bool,
    pin_keypath: bool,
    extra_use: bool,
) -> Result<ReindexPair, Box<dyn Error>> {
    let mut interner = Interner::new();
    let main_sym = interner.intern("main");

    let mut b = ModuleBuilder::new();
    let (efid, erid, eps) =
        b.begin_function(main_sym, &[ParamSpec::new(f_map_int())], true, sp())?;
    b.set_entry(efid);
    let (kfr, kfp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let nk = if fallible_key_fn {
        let (_, c2) = b.emit_const(kfr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        b.emit_prim(kfr, PrimOp::Div, &[kfp[0], c2], f_int(), sp())?
            .1
    } else if affine {
        let (_, c2) = b.emit_const(kfr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, c1) = b.emit_const(kfr, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, m) = b.emit_prim(kfr, PrimOp::Mul, &[kfp[0], c2], f_int(), sp())?;
        b.emit_prim(kfr, PrimOp::Add, &[m, c1], f_int(), sp())?.1
    } else {
        let (_, c4) = b.emit_const(kfr, ConstVal::Int(Int::from(4)), f_int(), sp())?;
        let (_, c2) = b.emit_const(kfr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, b2) = b.emit_prim(kfr, PrimOp::BitAnd, &[kfp[0], c4], f_int(), sp())?;
        let (_, sh) = b.emit_prim(kfr, PrimOp::Shr, &[b2, c2], f_int(), sp())?;
        b.emit_prim(kfr, PrimOp::BitXor, &[kfp[0], sh], f_int(), sp())?
            .1
    };
    b.set_region_results(kfr, &[nk])?;
    let (_, key_fn) = b.emit_lambda(erid, kfr, 1, 1, &[], f_fn_int(), sp())?;
    let spec = ReindexEmitSpec {
        move_kind: RemapMoveKind::Repack,
        cert: if affine {
            affine_cert(&interner)
        } else {
            xor_swizzle_cert(&interner)
        },
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
        keypath: None,
    };
    let (rn, mid) = b.emit_reindex(erid, eps[0], key_fn, None, spec, f_map_int(), sp())?;
    if pin_keypath {
        let f_sym = interner.intern("k");
        b.attach_keypath(ValueKeyPath::derived(
            mid,
            eps[0],
            LineageTransform::Preserve,
            KeyPath::root().child(KeyStep::Field(f_sym)),
            OriginDescriptor::synthetic(),
        ))?;
    }
    let (mvn, vals) = b.emit_prim(erid, PrimOp::MapValues, &[mid], f_arr_int(), sp())?;
    let (_, z) = b.emit_const(erid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (fn_n, ans) = emit_guarded_fold(&mut b, erid, vals, z, op)?;
    let out_v = if extra_use {
        let (_, l2) = b.emit_prim(erid, PrimOp::MapLen, &[mid], f_int(), sp())?;
        b.emit_prim(erid, PrimOp::Add, &[ans, l2], f_int(), sp())?.1
    } else {
        ans
    };
    b.set_region_results(erid, &[out_v])?;
    let before = b.finish();

    let mut a = ModuleBuilder::new();
    let (afid, arid, aps) =
        a.begin_function(main_sym, &[ParamSpec::new(f_map_int())], true, sp())?;
    a.set_entry(afid);
    let (amvn, avals) = a.emit_prim(arid, PrimOp::MapValues, &[aps[0]], f_arr_int(), sp())?;
    let (_, az) = a.emit_const(arid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, aans) = emit_guarded_fold(&mut a, arid, avals, az, op)?;
    a.set_region_results(arid, &[aans])?;
    let after = a.finish();

    let before_digest = alpha_hash_module(&before, &interner)?;
    let after_digest = alpha_hash_module(&after, &interner)?;
    let step = RecFuseStep {
        kind: RecFuseKind::RecContainerFuse,
        before_step_digest: before_digest,
        after_step_digest: after_digest,
        witness: RecFuseWitness::RecContainerFuse {
            sub_kind: ContainerFuseSubKind::ReindexMapFold,
            caller_func: efid,
            caller_region: erid,
            producer_node: rn,
            consumer_node: mvn,
            intermediate_value: mid,
            aux_node: Some(fn_n),
            fused_node: amvn,
            is_affine_layout: affine,
            uses_linear_stride,
            deforested_allocs: 1,
        },
    };
    let cert = sign_cert(before_digest, after_digest, vec![step]);
    Ok(ReindexPair {
        before,
        after,
        cert,
        interner,
        reindex_node: rn,
        mid_val: mid,
    })
}

#[test]
fn valid_reindex_affine_and_entry10_swizzle_and_non_affine_stride_reject() -> TestRes {
    // 1. Valid Entry-5 affine with linear stride -> PASS.
    let aff = build_reindex_pair(true, PrimOp::Add, true, false, false, false)?;
    let rep = verify_rec_fuse_cert(&aff.before, &aff.after, &aff.cert, &aff.interner)?;
    assert_eq!(rep.container_stage_steps, 1);
    assert_eq!(rep.total_deforested_allocs, 1);
    verify_rec_fuse_step(&aff.before, &aff.after, &aff.cert.steps[0], &aff.interner)?;

    // 2. Valid Entry-10 GF(2) XOR non-affine swizzle with uses_linear_stride=false -> PASS.
    let swz = build_reindex_pair(false, PrimOp::BitXor, false, false, false, false)?;
    let rep_s = verify_rec_fuse_cert(&swz.before, &swz.after, &swz.cert, &swz.interner)?;
    assert_eq!(rep_s.container_stage_steps, 1);

    // 3. Normative Entry-10 guard: non-affine XOR swizzle claiming uses_linear_stride=true -> REJECT!
    let bad_stride = build_reindex_pair(false, PrimOp::Add, true, false, false, false)?;
    let err = verify_rec_fuse_cert(
        &bad_stride.before,
        &bad_stride.after,
        &bad_stride.cert,
        &bad_stride.interner,
    );
    assert!(matches!(
        err,
        Err(RecFuseCheckError::NonAffineSwizzleStride {
            step_index: 0,
            node
        }) if node == bad_stride.reindex_node
    ));

    // 4. Forged `is_affine_layout = true` on a non-affine XOR swizzle -> REJECT!
    let mut forged_steps = swz.cert.steps.clone();
    if let RecFuseWitness::RecContainerFuse {
        ref mut is_affine_layout,
        ..
    } = forged_steps[0].witness
    {
        *is_affine_layout = true;
    }
    let forged = sign_cert(swz.cert.before_digest, swz.cert.after_digest, forged_steps);
    assert!(matches!(
        verify_rec_fuse_cert(&swz.before, &swz.after, &forged, &swz.interner),
        Err(RecFuseCheckError::NonAffineSwizzleStride { step_index: 0, .. })
    ));

    // 5. Non-commutative `Sub` fold -> FailureOrderViolation!
    let bad_sub = build_reindex_pair(true, PrimOp::Sub, true, false, false, false)?;
    assert!(matches!(
        verify_rec_fuse_cert(
            &bad_sub.before,
            &bad_sub.after,
            &bad_sub.cert,
            &bad_sub.interner
        ),
        Err(RecFuseCheckError::FailureOrderViolation { step_index: 0, .. })
    ));

    // 6. Fallible `key_fn` (`Div`) -> FailureOrderViolation!
    let bad_kf = build_reindex_pair(true, PrimOp::Add, true, true, false, false)?;
    assert!(matches!(
        verify_rec_fuse_cert(
            &bad_kf.before,
            &bad_kf.after,
            &bad_kf.cert,
            &bad_kf.interner
        ),
        Err(RecFuseCheckError::FailureOrderViolation { step_index: 0, .. })
    ));

    // 7. Keypath-pinned intermediate -> IntermediateEscapes!
    let bad_kp = build_reindex_pair(true, PrimOp::Add, true, false, true, false)?;
    assert!(matches!(
        verify_rec_fuse_cert(
            &bad_kp.before,
            &bad_kp.after,
            &bad_kp.cert,
            &bad_kp.interner
        ),
        Err(RecFuseCheckError::IntermediateEscapes {
            step_index: 0,
            value
        }) if value == bad_kp.mid_val
    ));

    // 8. Escaping intermediate used twice -> IntermediateEscapes!
    let bad_esc = build_reindex_pair(true, PrimOp::Add, true, false, false, true)?;
    assert!(matches!(
        verify_rec_fuse_cert(
            &bad_esc.before,
            &bad_esc.after,
            &bad_esc.cert,
            &bad_esc.interner
        ),
        Err(RecFuseCheckError::IntermediateEscapes {
            step_index: 0,
            value
        }) if value == bad_esc.mid_val
    ));
    Ok(())
}

#[test]
fn certificate_integrity_chain_and_module_soundness_rejections() -> TestRes {
    let aff = build_reindex_pair(true, PrimOp::Add, true, false, false, false)?;

    // 1. Identity cert (0 steps) on unchanged module passes; on changed module fails.
    let id_dig = alpha_hash_module(&aff.before, &aff.interner)?;
    let id_cert = sign_cert(id_dig, id_dig, Vec::new());
    assert!(verify_rec_fuse_cert(&aff.before, &aff.before, &id_cert, &aff.interner).is_ok());
    assert!(matches!(
        verify_rec_fuse_cert(&aff.before, &aff.after, &id_cert, &aff.interner),
        Err(RecFuseCheckError::AfterDigestMismatch)
    ));

    // 2. Tampered cert_digest -> CertDigestMismatch.
    let mut bad = aff.cert.clone();
    bad.cert_digest = zdig();
    assert!(matches!(
        verify_rec_fuse_cert(&aff.before, &aff.after, &bad, &aff.interner),
        Err(RecFuseCheckError::CertDigestMismatch)
    ));

    // 3. Tampered before_digest -> BeforeDigestMismatch.
    let bad_b = sign_cert(zdig(), aff.cert.after_digest, aff.cert.steps.clone());
    assert!(matches!(
        verify_rec_fuse_cert(&aff.before, &aff.after, &bad_b, &aff.interner),
        Err(RecFuseCheckError::BeforeDigestMismatch)
    ));

    // 4. Tampered after_digest -> AfterDigestMismatch.
    let bad_a = sign_cert(aff.cert.before_digest, zdig(), aff.cert.steps.clone());
    assert!(matches!(
        verify_rec_fuse_cert(&aff.before, &aff.after, &bad_a, &aff.interner),
        Err(RecFuseCheckError::AfterDigestMismatch)
    ));

    // 5. Broken step chain (step[0].before_step_digest != cert.before_digest).
    let mut chain_steps = aff.cert.steps.clone();
    chain_steps[0].before_step_digest = zdig();
    let bad_chain = sign_cert(aff.cert.before_digest, aff.cert.after_digest, chain_steps);
    assert!(matches!(
        verify_rec_fuse_cert(&aff.before, &aff.after, &bad_chain, &aff.interner),
        Err(RecFuseCheckError::StepChainBroken { step_index: 0 })
    ));

    // 6. Step kind mismatch (step.kind != witness.kind()).
    let mut kind_steps = aff.cert.steps.clone();
    kind_steps[0].kind = RecFuseKind::RecDeforest;
    let bad_kind = sign_cert(aff.cert.before_digest, aff.cert.after_digest, kind_steps);
    assert!(matches!(
        verify_rec_fuse_cert(&aff.before, &aff.after, &bad_kind, &aff.interner),
        Err(RecFuseCheckError::InvalidStepWitness { step_index: 0, .. })
    ));

    // 7. Replay digest mismatch (tampered `after` constant, with re-signed cert digests).
    let mut wrong_after = aff.after.clone();
    let new_c = wrong_after.consts.push(ConstVal::Int(Int::from(99)));
    for (_, n) in wrong_after.nodes.iter_enumerated_mut() {
        if matches!(n.kind, zed_zir::NodeKind::Const(_)) {
            n.kind = zed_zir::NodeKind::Const(new_c);
            break;
        }
    }
    let wrong_dig = alpha_hash_module(&wrong_after, &aff.interner)?;
    let mut wrong_steps = aff.cert.steps.clone();
    wrong_steps[0].after_step_digest = wrong_dig;
    let wrong_cert = sign_cert(aff.cert.before_digest, wrong_dig, wrong_steps);
    assert!(matches!(
        verify_rec_fuse_cert(&aff.before, &wrong_after, &wrong_cert, &aff.interner),
        Err(RecFuseCheckError::ReplayDigestMismatch { step_index: 0 })
    ));

    // 8. Multi-use `AliasClass::Unique` node output in module -> MultiUseUniqueViolation!
    let mut interner = Interner::new();
    let mut bu = ModuleBuilder::new();
    let main_sym = interner.intern("main");
    let fu = EdgeFact {
        alias: AliasClass::Unique,
        ..f_unk()
    };
    let (uf, ur, up) = bu.begin_function(main_sym, &[ParamSpec::new(f_int())], true, sp())?;
    bu.set_entry(uf);
    let (_, cell) = bu.emit_prim(ur, PrimOp::TupleMake, &[up[0], up[0]], fu, sp())?;
    let (_, dbl) = bu.emit_prim(ur, PrimOp::TupleMake, &[cell, cell], f_unk(), sp())?;
    bu.set_region_results(ur, &[dbl])?;
    let u_mod = bu.finish();
    let u_dig = alpha_hash_module(&u_mod, &interner)?;
    let u_cert = sign_cert(u_dig, u_dig, Vec::new());
    assert!(matches!(
        verify_rec_fuse_cert(&u_mod, &u_mod, &u_cert, &interner),
        Err(RecFuseCheckError::MultiUseUniqueViolation { value }) if value == cell
    ));

    // 9. Derived `deforested_allocs` inflation (`2` / `999_999` vs derived `1`) rejected.
    for bogus_allocs in [2u32, 999_999u32] {
        let mut inf_steps = aff.cert.steps.clone();
        if let RecFuseWitness::RecContainerFuse {
            ref mut deforested_allocs,
            ..
        } = inf_steps[0].witness
        {
            *deforested_allocs = bogus_allocs;
        }
        let inf_cert = sign_cert(aff.cert.before_digest, aff.cert.after_digest, inf_steps);
        assert!(matches!(
            verify_rec_fuse_cert(&aff.before, &aff.after, &inf_cert, &aff.interner),
            Err(RecFuseCheckError::InvalidStepWitness { step_index: 0, .. })
        ));
    }

    // 10. Invalid `deforested_allocs == 0` and mismatched `fused_node`.
    let mut za_steps = aff.cert.steps.clone();
    if let RecFuseWitness::RecContainerFuse {
        ref mut deforested_allocs,
        ..
    } = za_steps[0].witness
    {
        *deforested_allocs = 0;
    }
    let zero_alloc = sign_cert(aff.cert.before_digest, aff.cert.after_digest, za_steps);
    assert!(matches!(
        verify_rec_fuse_cert(&aff.before, &aff.after, &zero_alloc, &aff.interner),
        Err(RecFuseCheckError::InvalidStepWitness { step_index: 0, .. })
    ));

    let mut wf_steps = aff.cert.steps.clone();
    if let RecFuseWitness::RecContainerFuse {
        ref mut fused_node, ..
    } = wf_steps[0].witness
    {
        *fused_node = NodeId(999);
    }
    let wrong_fused = sign_cert(aff.cert.before_digest, aff.cert.after_digest, wf_steps);
    assert!(matches!(
        verify_rec_fuse_cert(&aff.before, &aff.after, &wrong_fused, &aff.interner),
        Err(RecFuseCheckError::InvalidStepWitness { step_index: 0, .. })
    ));
    Ok(())
}

fn build_trmc_and_deforest_adversarial(
    interner: &mut Interner,
    corrupt_mode: u8,
) -> Result<(ZirModule, RecFuseStep), Box<dyn Error>> {
    let nil = interner.intern("nil");
    let mut b = ModuleBuilder::new();
    let map_sym = interner.intern("map_list");
    let (mfid, mrid, mps) = b.begin_function(map_sym, &[ParamSpec::new(f_unk())], false, sp())?;
    let (_, is_n) = b.emit_prim(mrid, PrimOp::AtomIs(nil), &[mps[0]], f_bool(), sp())?;
    let (br_r, rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, hd) = b.emit_prim(br_r, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(br_r, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let mapped = if corrupt_mode == 1 {
        let port = interner.intern("io");
        let st_ty = EdgeFact::typed(ZirType::State(port));
        let (_, st0) = b.emit_const(br_r, ConstVal::Unit, st_ty.clone(), sp())?;
        let (_, pc) =
            b.emit_port_call(br_r, port, PortOp::Read, &[st0], &[f_int(), st_ty], sp())?;
        pc[0]
    } else if corrupt_mode == 2 {
        let (_, c2) = b.emit_const(br_r, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        b.emit_prim(br_r, PrimOp::Div, &[hd, c2], f_int(), sp())?.1
    } else {
        hd
    };
    let (_, rec) = b.emit_apply(br_r, ApplyTarget::Direct(mfid), &[tl], &[f_unk()], sp())?;
    let cons = if corrupt_mode == 3 {
        b.emit_prim(br_r, PrimOp::TupleMake, &[rec[0], mapped], f_unk(), sp())?
            .1
    } else {
        b.emit_prim(br_r, PrimOp::TupleMake, &[mapped, rec[0]], f_unk(), sp())?
            .1
    };
    b.set_region_results(br_r, &[cons])?;
    let (br_b, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, nv) = b.emit_const(br_b, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(br_b, &[nv])?;
    let (_, g) = b.emit_gamma(mrid, is_n, &[mps[0]], &[br_r, br_b], &[f_unk()], sp())?;
    b.set_region_results(mrid, &[g[0]])?;

    let sum_sym = interner.intern("sum_list");
    let s_specs = [ParamSpec::new(f_unk()), ParamSpec::new(f_int())];
    let (sfid, srid, sps) = b.begin_function(sum_sym, &s_specs, false, sp())?;
    let other_nil = if corrupt_mode == 4 {
        interner.intern("empty")
    } else {
        nil
    };
    let (_, sis) = b.emit_prim(srid, PrimOp::AtomIs(other_nil), &[sps[0]], f_bool(), sp())?;
    let (sr, srp) = b.create_region(RegionKind::GammaBranch, &s_specs)?;
    let (_, shd) = b.emit_prim(sr, PrimOp::TupleGet(0), &[srp[0]], f_int(), sp())?;
    let (_, stl) = b.emit_prim(sr, PrimOp::TupleGet(1), &[srp[0]], f_unk(), sp())?;
    let nacc = if corrupt_mode == 2 {
        b.emit_prim(sr, PrimOp::Div, &[srp[1], shd], f_int(), sp())?
            .1
    } else {
        b.emit_prim(sr, PrimOp::Add, &[srp[1], shd], f_int(), sp())?
            .1
    };
    let (_, stail) = b.emit_apply(
        sr,
        ApplyTarget::Direct(sfid),
        &[stl, nacc],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(sr, &[stail[0]])?;
    let (sb, sbp) = b.create_region(RegionKind::GammaBranch, &s_specs)?;
    b.set_region_results(sb, &[sbp[1]])?;
    let (_, sg) = b.emit_gamma(srid, sis, &sps, &[sr, sb], &[f_int()], sp())?;
    b.set_region_results(srid, &[sg[0]])?;

    let main_sym = interner.intern("main");
    let (efid, erid, eps) = b.begin_function(main_sym, &[ParamSpec::new(f_unk())], true, sp())?;
    b.set_entry(efid);
    let (pn, mid) = b.emit_apply(erid, ApplyTarget::Direct(mfid), &[eps[0]], &[f_unk()], sp())?;
    let (_, z0) = b.emit_const(erid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (cn, ans) = b.emit_apply(
        erid,
        ApplyTarget::Direct(sfid),
        &[mid[0], z0],
        &[f_int()],
        sp(),
    )?;
    let final_v = if corrupt_mode == 5 {
        b.emit_prim(erid, PrimOp::TupleMake, &[ans[0], mid[0]], f_unk(), sp())?
            .1
    } else {
        ans[0]
    };
    b.set_region_results(erid, &[final_v])?;
    let module = b.finish();
    let d = alpha_hash_module(&module, interner)?;
    let step = RecFuseStep {
        kind: RecFuseKind::RecDeforest,
        before_step_digest: d,
        after_step_digest: d,
        witness: RecFuseWitness::RecDeforest {
            caller_func: efid,
            caller_region: erid,
            producer_func: mfid,
            consumer_func: sfid,
            producer_call: pn,
            consumer_call: cn,
            intermediate_value: mid[0],
            consumer_list_slot: 0,
            fused_theta: cn,
            deforested_allocs: 1,
        },
    };
    Ok((module, step))
}

#[test]
fn deforest_and_trmc_adversarial_precondition_rejections() -> TestRes {
    // 1. Impure PortCall / State inside TRMC producer -> ImpureReorderForbidden.
    let mut i1 = Interner::new();
    let (m1, s1) = build_trmc_and_deforest_adversarial(&mut i1, 1)?;
    assert!(matches!(
        verify_rec_fuse_step(&m1, &m1, &s1, &i1),
        Err(RecFuseCheckError::ImpureReorderForbidden { step_index: 0, .. })
    ));

    // 2. Both producer & consumer MayFailPure (`Div`) -> FailureOrderViolation.
    let mut i2 = Interner::new();
    let (m2, s2) = build_trmc_and_deforest_adversarial(&mut i2, 2)?;
    assert!(matches!(
        verify_rec_fuse_step(&m2, &m2, &s2, &i2),
        Err(RecFuseCheckError::FailureOrderViolation { step_index: 0, .. })
    ));

    // 3. Corrupted TRMC hole slot (rec in slot 0 instead of slot 1) -> InvalidTrmcLinearity.
    let mut i3 = Interner::new();
    let (m3, s3) = build_trmc_and_deforest_adversarial(&mut i3, 3)?;
    assert!(matches!(
        verify_rec_fuse_step(&m3, &m3, &s3, &i3),
        Err(RecFuseCheckError::InvalidTrmcLinearity { step_index: 0, .. })
    ));

    // 4. Mismatched nil sentinel between producer & consumer -> FailureOrderViolation.
    let mut i4 = Interner::new();
    let (m4, s4) = build_trmc_and_deforest_adversarial(&mut i4, 4)?;
    assert!(matches!(
        verify_rec_fuse_step(&m4, &m4, &s4, &i4),
        Err(RecFuseCheckError::FailureOrderViolation { step_index: 0, .. })
    ));

    // 5. Intermediate escapes (multi-use) -> IntermediateEscapes.
    let mut i5 = Interner::new();
    let (m5, s5) = build_trmc_and_deforest_adversarial(&mut i5, 5)?;
    assert!(matches!(
        verify_rec_fuse_step(&m5, &m5, &s5, &i5),
        Err(RecFuseCheckError::IntermediateEscapes { step_index: 0, .. })
    ));

    // 6. TrmcStageFuse with hole_field_index != 1 -> InvalidTrmcLinearity.
    let bad_hole = RecFuseStep {
        kind: RecFuseKind::TrmcStageFuse,
        before_step_digest: s3.before_step_digest,
        after_step_digest: s3.after_step_digest,
        witness: RecFuseWitness::TrmcStageFuse {
            caller_func: FuncId(2),
            caller_region: RegionId(6),
            stage1_func: FuncId(0),
            stage2_func: FuncId(0),
            stage1_call: NodeId(0),
            stage2_call: NodeId(1),
            intermediate_value: ValueId(0),
            fused_theta: NodeId(1),
            hole_field_index: 0,
            deforested_allocs: 1,
        },
    };
    assert!(matches!(
        verify_rec_fuse_step(&m3, &m3, &bad_hole, &i3),
        Err(RecFuseCheckError::InvalidTrmcLinearity { step_index: 0, .. })
    ));
    Ok(())
}

#[test]
fn canonical_codec_roundtrip_truncation_and_anti_oom_fuzz() -> TestRes {
    let d0 = Digest::from_bytes([0x11; 32]);
    let d1 = Digest::from_bytes([0x22; 32]);
    let d2 = Digest::from_bytes([0x33; 32]);
    let d3 = Digest::from_bytes([0x44; 32]);
    let steps = vec![
        RecFuseStep {
            kind: RecFuseKind::RecDeforest,
            before_step_digest: d0,
            after_step_digest: d1,
            witness: RecFuseWitness::RecDeforest {
                caller_func: FuncId(2),
                caller_region: RegionId(6),
                producer_func: FuncId(0),
                consumer_func: FuncId(1),
                producer_call: NodeId(10),
                consumer_call: NodeId(12),
                intermediate_value: ValueId(15),
                consumer_list_slot: 0,
                fused_theta: NodeId(20),
                deforested_allocs: 1,
            },
        },
        RecFuseStep {
            kind: RecFuseKind::TrmcStageFuse,
            before_step_digest: d1,
            after_step_digest: d2,
            witness: RecFuseWitness::TrmcStageFuse {
                caller_func: FuncId(2),
                caller_region: RegionId(6),
                stage1_func: FuncId(0),
                stage2_func: FuncId(3),
                stage1_call: NodeId(11),
                stage2_call: NodeId(13),
                intermediate_value: ValueId(16),
                fused_theta: NodeId(21),
                hole_field_index: 1,
                deforested_allocs: 2,
            },
        },
        RecFuseStep {
            kind: RecFuseKind::RecContainerFuse,
            before_step_digest: d2,
            after_step_digest: d3,
            witness: RecFuseWitness::RecContainerFuse {
                sub_kind: ContainerFuseSubKind::ThetaStreamToFold,
                caller_func: FuncId(4),
                caller_region: RegionId(12),
                producer_node: NodeId(30),
                consumer_node: NodeId(35),
                intermediate_value: ValueId(40),
                aux_node: Some(NodeId(31)),
                fused_node: NodeId(36),
                is_affine_layout: false,
                uses_linear_stride: false,
                deforested_allocs: 1,
            },
        },
        RecFuseStep {
            kind: RecFuseKind::RecContainerFuse,
            before_step_digest: d3,
            after_step_digest: d3,
            witness: RecFuseWitness::RecContainerFuse {
                sub_kind: ContainerFuseSubKind::ReindexMapFold,
                caller_func: FuncId(5),
                caller_region: RegionId(14),
                producer_node: NodeId(41),
                consumer_node: NodeId(42),
                intermediate_value: ValueId(45),
                aux_node: None,
                fused_node: NodeId(43),
                is_affine_layout: true,
                uses_linear_stride: true,
                deforested_allocs: 1,
            },
        },
    ];
    let cert = sign_cert(d0, d3, steps);

    // 1. Canonical encode/decode round-trip.
    let bytes = encode_rec_fuse_cert(&cert);
    let decoded = decode_rec_fuse_cert(&bytes)?;
    assert_eq!(decoded, cert);
    assert_eq!(encode_rec_fuse_cert(&decoded), bytes);

    // 2. Every single strict prefix truncation `0..bytes.len()` MUST fail cleanly!
    for cut in 0..bytes.len() {
        assert!(
            decode_rec_fuse_cert(&bytes[..cut]).is_err(),
            "truncated prefix at byte {cut} must fail"
        );
    }

    // 3. Trailing garbage byte MUST fail.
    let mut trailing = bytes.clone();
    trailing.push(0x00);
    assert!(decode_rec_fuse_cert(&trailing).is_err());

    // 4. Bad magic, bad version, bad kind tag.
    let mut bad_magic = bytes.clone();
    bad_magic[0] ^= 0xFF;
    assert!(decode_rec_fuse_cert(&bad_magic).is_err());

    let mut bad_ver = bytes.clone();
    bad_ver[8] = (CERT_FORMAT_VERSION + 1) as u8;
    assert!(decode_rec_fuse_cert(&bad_ver).is_err());

    let mut bad_kind = bytes.clone();
    bad_kind[10] = KIND_REC_FUSE_CERT + 1;
    assert!(decode_rec_fuse_cert(&bad_kind).is_err());

    // 5. Anti-OOM step-count guard: tiny buffer claiming 10,000 steps (LEB128 `[0x90, 0x4E]`).
    let mut oom = Vec::new();
    oom.extend_from_slice(&CERT_MAGIC);
    oom.extend_from_slice(&CERT_FORMAT_VERSION.to_le_bytes());
    oom.push(KIND_REC_FUSE_CERT);
    oom.extend_from_slice(d0.as_bytes());
    oom.extend_from_slice(d3.as_bytes());
    oom.extend_from_slice(&[0x90, 0x4E]);
    assert!(decode_rec_fuse_cert(&oom).is_err());

    // 6. Step count > MAX_REC_FUSE_STEPS (65537 -> LEB128 `[0x81, 0x80, 0x04]`) rejected cleanly.
    let mut over_max = Vec::from(&oom[..75]);
    over_max.extend_from_slice(&[0x81, 0x80, 0x04]);
    let _ = MAX_REC_FUSE_STEPS;
    assert!(decode_rec_fuse_cert(&over_max).is_err());

    // 7. Corrupt invalid enum tags inside step[0] (`kind` at 76, `witness` tag at 77).
    let mut bad_step_kind = bytes.clone();
    bad_step_kind[76] = 99;
    assert!(decode_rec_fuse_cert(&bad_step_kind).is_err());

    let mut bad_wtag = bytes.clone();
    bad_wtag[77] = 99;
    assert!(decode_rec_fuse_cert(&bad_wtag).is_err());

    // 8. Corrupt container sub_kind (78), opt_node tag (84), is_affine (87), uses_linear_stride (88).
    let c_cert = sign_cert(d2, d3, vec![cert.steps[2]]);
    let c_bytes = encode_rec_fuse_cert(&c_cert);
    for (off, val) in [(78usize, 99u8), (84, 2), (87, 2), (88, 2)] {
        let mut mutated = c_bytes.clone();
        mutated[off] = val;
        assert!(
            decode_rec_fuse_cert(&mutated).is_err(),
            "corrupted container byte at offset {off} must fail"
        );
    }
    Ok(())
}
