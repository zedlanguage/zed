//! Round-2 `#1077` regressions for `R4-R2-T3a` in `zed-verify`:
//! - Fix 1: `verify_reuse_opt_cert` passes on OOM-guarded TRMC modules and rejects
//!   forged unguarded TRMC `Theta` loops missing `IsAnyAtom`.
//! - Fix 2: Forged `RecFuseCert` attempting to hoist untrusted `Unknown` /
//!   out-of-bounds `TupleGet(99)` / `AtomPayload` / untyped container ops across
//!   a `MayFailPure` producer is rejected fail-closed with `FailureOrderViolation`.
//! - Fix 3: Adversarial tamper rejections on batched same-caller `RecFuseCert`s
//!   (overlapping sites, mismatched handle, tampered final digest, cross-caller
//!   forged `before == after`, step kind mismatch, impure/may-fail intervening node).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_num::{CanonF32, CanonF64, Int};
use zed_span::Span;
use zed_verify::{
    ContainerFuseSubKind, RecFuseCert, RecFuseCheckError, RecFuseKind, RecFuseStep, RecFuseWitness,
    ReuseCheckError, ReuseOptCert, compute_rec_fuse_cert_digest, compute_reuse_opt_cert_digest,
    verify_rec_fuse_cert, verify_reuse_opt_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, EmptyLevelPolicy, FuncId, LineageTransform, ModuleBuilder,
    NodeId, ParamSpec, PrimOp, RegionId, RegionKind, ReindexEmitSpec, RemapMoveKind,
    ReuseLoopError, ValueId, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirType, ZirWitnessDetail,
    alpha_hash_cert, alpha_hash_module, compute_reuse_loop_digest, lower_trmc_module,
    plan_reuse_loop, plan_reuse_loop_with_trmc,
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
fn f_unit() -> EdgeFact {
    EdgeFact::typed(ZirType::Unit)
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

fn signed_cert_for(
    before: &ZirModule,
    after: &ZirModule,
    steps: Vec<RecFuseStep>,
    interner: &Interner,
) -> Result<RecFuseCert, Box<dyn Error>> {
    let mut cert = RecFuseCert {
        before_digest: alpha_hash_module(before, interner)?,
        after_digest: alpha_hash_module(after, interner)?,
        steps,
        cert_digest: Digest::ZERO,
    };
    cert.cert_digest = compute_rec_fuse_cert_digest(&cert);
    Ok(cert)
}

#[test]
fn reuse_check_accepts_oom_guarded_trmc_and_rejects_forged_unguarded_trmc() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) = b.begin_function(
        interner.intern("trmc_list"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (_, c0) = b.emit_const(body, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, le0) = b.emit_prim(body, PrimOp::Le, &[ps[0], c0], f_bool(), sp())?;
    let (base_r, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, u) = b.emit_const(base_r, ConstVal::Unit, f_unit(), sp())?;
    b.set_region_results(base_r, &[u])?;
    let (step_r, sps) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_int())])?;
    let (_, one) = b.emit_const(step_r, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, dec) = b.emit_prim(step_r, PrimOp::Sub, &[sps[0], one], f_int(), sp())?;
    let (_, rec) = b.emit_apply(step_r, ApplyTarget::Direct(fid), &[dec], &[f_unk()], sp())?;
    let (_, cell) = b.emit_prim(
        step_r,
        PrimOp::TupleMake,
        &[sps[0], rec[0]],
        EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Unknown])),
        sp(),
    )?;
    b.set_region_results(step_r, &[cell])?;
    let (_, g) = b.emit_gamma(body, le0, &[ps[0]], &[step_r, base_r], &[f_unk()], sp())?;
    b.set_region_results(body, &[g[0]])?;
    b.set_entry(fid);
    let before = b.finish();

    let (after, trmcs) = lower_trmc_module(&before)?;
    let (plan, rc) = plan_reuse_loop_with_trmc(&after, trmcs, &interner)?;
    let bd = alpha_hash_module(&before, &interner)?;
    let ad = alpha_hash_module(&after, &interner)?;
    let mut cert = ReuseOptCert {
        before_digest: bd,
        after_digest: ad,
        plan_digest: plan.digest,
        plan_bytes: None,
        cert_digest: Digest::ZERO,
    };
    cert.cert_digest = compute_reuse_opt_cert_digest(bd, ad, plan.digest);
    let rep = verify_reuse_opt_cert(&before, &after, &rc, &plan, &cert, &interner)?;
    assert_eq!(rep.trmc_funcs_verified, 1);

    // Forge an unguarded TRMC module (BoxAllocZeroed + WriteHoleSlot, NO IsAnyAtom) and check rejection.
    let mut fb = ModuleBuilder::new();
    let (ffid, fbody, fps) = fb.begin_function(
        interner.intern("forged"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    let (_, init_u) = fb.emit_const(fbody, ConstVal::Unit, f_unk(), sp())?;
    let (tb, tp) = fb.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_unk())],
    )?;
    let (_, z) = fb.emit_const(tb, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, t2) = fb.emit_const(tb, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, t1) = fb.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, cell) = fb.emit_prim(
        tb,
        PrimOp::BoxAllocZeroed,
        &[z, t2, t1, tp[0]],
        f_unk(),
        sp(),
    )?;
    let (_, _w) = fb.emit_prim(tb, PrimOp::WriteHoleSlot, &[cell, t1, tp[1]], f_unk(), sp())?;
    let (_, cf) = fb.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    fb.set_region_results(tb, &[cf, tp[0], cell])?;
    let (ftn, ftout) = fb.emit_theta(fbody, tb, &[fps[0], init_u], &[f_int(), f_unk()], sp())?;
    fb.set_region_results(fbody, &[ftout[1]])?;
    fb.set_entry(ffid);
    let forged_mod = fb.finish();
    let mut forged_trmc = plan.trmc_funcs[0];
    forged_trmc.func = ffid;
    forged_trmc.theta_node = ftn;
    let (mut forged_plan, forged_rc) = plan_reuse_loop(&forged_mod, &interner)?;
    forged_plan.trmc_funcs = vec![forged_trmc];
    forged_plan.stats.trmc_lowered_funcs = 1;
    forged_plan.digest = compute_reuse_loop_digest(&forged_plan, &forged_mod, &interner)?;
    let fad = alpha_hash_module(&forged_mod, &interner)?;
    let mut fcert = ReuseOptCert {
        before_digest: bd,
        after_digest: fad,
        plan_digest: forged_plan.digest,
        plan_bytes: None,
        cert_digest: Digest::ZERO,
    };
    fcert.cert_digest = compute_reuse_opt_cert_digest(bd, fad, forged_plan.digest);
    let err = verify_reuse_opt_cert(
        &before,
        &forged_mod,
        &forged_rc,
        &forged_plan,
        &fcert,
        &interner,
    );
    assert!(
        matches!(
            err,
            Err(ReuseCheckError::ReuseLoop(
                ReuseLoopError::InvalidTrmcPlan { .. }
            ))
        ),
        "forged unguarded TRMC must fail InvalidTrmcPlan; got {err:?}"
    );
    Ok(())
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

#[test]
fn batched_same_caller_cert_adversarial_tamper_rejections() -> TestRes {
    let mut interner = Interner::new();
    let mut icert = ZirInjectivityCert {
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
    icert.digest = alpha_hash_cert(&icert, &interner);
    let spec = ReindexEmitSpec {
        move_kind: RemapMoveKind::Repack,
        cert: icert,
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
        keypath: None,
    };

    type PairOut = (NodeId, NodeId, ValueId, NodeId, ValueId);
    let build_pair =
        |b: &mut ModuleBuilder, rid: RegionId, mval: ValueId| -> Result<PairOut, Box<dyn Error>> {
            let (kfr, kfp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
            let (_, c4) = b.emit_const(kfr, ConstVal::Int(Int::from(4)), f_int(), sp())?;
            let (_, b2) = b.emit_prim(kfr, PrimOp::BitAnd, &[kfp[0], c4], f_int(), sp())?;
            let (_, c2) = b.emit_const(kfr, ConstVal::Int(Int::from(2)), f_int(), sp())?;
            let (_, sh) = b.emit_prim(kfr, PrimOp::Shr, &[b2, c2], f_int(), sp())?;
            let (_, nk) = b.emit_prim(kfr, PrimOp::BitXor, &[kfp[0], sh], f_int(), sp())?;
            b.set_region_results(kfr, &[nk])?;
            let (_, kf) = b.emit_lambda(rid, kfr, 1, 1, &[], f_fn_int(), sp())?;
            let (rn, mid) = b.emit_reindex(rid, mval, kf, None, spec.clone(), f_map_int(), sp())?;
            let (mvn, vals) = b.emit_prim(rid, PrimOp::MapValues, &[mid], f_arr_int(), sp())?;
            let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (fn0, ans) = emit_guarded_fold(b, rid, vals, z)?;
            Ok((rn, mvn, mid, fn0, ans))
        };

    let sym0 = interner.intern("batch_f0");
    let sym1 = interner.intern("batch_f1");
    let mut b = ModuleBuilder::new();
    let (f0, r0, p0) = b.begin_function(sym0, &[ParamSpec::new(f_map_int())], true, sp())?;
    b.set_entry(f0);
    let s0 = build_pair(&mut b, r0, p0[0])?;
    let s1 = build_pair(&mut b, r0, p0[0])?;
    let (_, sum0) = b.emit_prim(r0, PrimOp::Add, &[s0.4, s1.4], f_int(), sp())?;
    b.set_region_results(r0, &[sum0])?;
    let (f1, r1, p1) = b.begin_function(sym1, &[ParamSpec::new(f_map_int())], false, sp())?;
    let s2 = build_pair(&mut b, r1, p1[0])?;
    b.set_region_results(r1, &[s2.4])?;
    let before = b.finish();

    let mut a = ModuleBuilder::new();
    let (af0, ar0, ap0) = a.begin_function(sym0, &[ParamSpec::new(f_map_int())], true, sp())?;
    a.set_entry(af0);
    let (am0, av0) = a.emit_prim(ar0, PrimOp::MapValues, &[ap0[0]], f_arr_int(), sp())?;
    let (_, az0) = a.emit_const(ar0, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, aa0) = emit_guarded_fold(&mut a, ar0, av0, az0)?;
    let (am1, av1) = a.emit_prim(ar0, PrimOp::MapValues, &[ap0[0]], f_arr_int(), sp())?;
    let (_, az1) = a.emit_const(ar0, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, aa1) = emit_guarded_fold(&mut a, ar0, av1, az1)?;
    let (_, asum) = a.emit_prim(ar0, PrimOp::Add, &[aa0, aa1], f_int(), sp())?;
    a.set_region_results(ar0, &[asum])?;
    let (_af1, ar1, ap1) = a.begin_function(sym1, &[ParamSpec::new(f_map_int())], false, sp())?;
    let s2_copy = build_pair(&mut a, ar1, ap1[0])?;
    a.set_region_results(ar1, &[s2_copy.4])?;
    let after = a.finish();

    let bd = alpha_hash_module(&before, &interner)?;
    let ad = alpha_hash_module(&after, &interner)?;
    let mk_w = |fid, rid, s: (NodeId, NodeId, ValueId, NodeId, ValueId), fused| {
        RecFuseWitness::RecContainerFuse {
            sub_kind: ContainerFuseSubKind::ReindexMapFold,
            caller_func: fid,
            caller_region: rid,
            producer_node: s.0,
            consumer_node: s.1,
            intermediate_value: s.2,
            aux_node: Some(s.3),
            fused_node: fused,
            is_affine_layout: false,
            uses_linear_stride: false,
            deforested_allocs: 1,
        }
    };

    // Valid 2-step same-caller batch passes!
    let valid_steps = vec![
        RecFuseStep {
            kind: RecFuseKind::RecContainerFuse,
            witness: mk_w(f0, r0, s0, am0),
            before_step_digest: bd,
            after_step_digest: bd,
        },
        RecFuseStep {
            kind: RecFuseKind::RecContainerFuse,
            witness: mk_w(f0, r0, s1, am1),
            before_step_digest: bd,
            after_step_digest: ad,
        },
    ];
    let valid_cert = signed_cert_for(&before, &after, valid_steps.clone(), &interner)?;
    assert_eq!(
        verify_rec_fuse_cert(&before, &after, &valid_cert, &interner)?.steps_verified,
        2
    );

    // 1. Overlapping/duplicate site in same-caller batch -> InvalidStepWitness
    let mut dup_steps = valid_steps.clone();
    dup_steps[1].witness = dup_steps[0].witness;
    let dup_cert = signed_cert_for(&before, &after, dup_steps, &interner)?;
    assert!(matches!(
        verify_rec_fuse_cert(&before, &after, &dup_cert, &interner),
        Err(RecFuseCheckError::InvalidStepWitness { step_index: 1, .. })
    ));

    // 2. Wrong fused_node handle on step 0 -> InvalidStepWitness
    let mut bad_h = valid_steps.clone();
    bad_h[0].witness = mk_w(f0, r0, s0, NodeId(999));
    let bad_h_cert = signed_cert_for(&before, &after, bad_h, &interner)?;
    assert!(matches!(
        verify_rec_fuse_cert(&before, &after, &bad_h_cert, &interner),
        Err(RecFuseCheckError::InvalidStepWitness { step_index: 0, .. })
    ));

    // 3. Step kind mismatch on step 1 -> InvalidStepWitness
    let mut bad_k = valid_steps.clone();
    bad_k[1].kind = RecFuseKind::RecDeforest;
    let bad_k_cert = signed_cert_for(&before, &after, bad_k, &interner)?;
    assert!(matches!(
        verify_rec_fuse_cert(&before, &after, &bad_k_cert, &interner),
        Err(RecFuseCheckError::InvalidStepWitness { step_index: 1, .. })
    ));

    // 4. Forged `before == after` across TWO DIFFERENT callers -> ReplayDigestMismatch at step 0!
    let cross_steps = vec![
        RecFuseStep {
            kind: RecFuseKind::RecContainerFuse,
            witness: mk_w(f0, r0, s0, am0),
            before_step_digest: bd,
            after_step_digest: bd,
        },
        RecFuseStep {
            kind: RecFuseKind::RecContainerFuse,
            witness: mk_w(f1, r1, s2, am1),
            before_step_digest: bd,
            after_step_digest: ad,
        },
    ];
    let cross_cert = signed_cert_for(&before, &after, cross_steps, &interner)?;
    assert!(matches!(
        verify_rec_fuse_cert(&before, &after, &cross_cert, &interner),
        Err(RecFuseCheckError::ReplayDigestMismatch { step_index: 0 })
    ));

    // 5. Tampered final batch digest -> ReplayDigestMismatch
    let mut bad_fin = valid_steps;
    bad_fin[1].after_step_digest = bd;
    let bad_fin_cert = signed_cert_for(&before, &after, bad_fin, &interner)?;
    assert!(matches!(
        verify_rec_fuse_cert(&before, &after, &bad_fin_cert, &interner),
        Err(RecFuseCheckError::ReplayDigestMismatch { step_index: 1 })
    ));
    Ok(())
}

fn add_map_and_sum(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    nil: SymId,
) -> Result<(FuncId, FuncId), Box<dyn Error>> {
    let (mfid, mrid, mps) = b.begin_function(
        interner.intern("map1"),
        &[ParamSpec::new(f_unk())],
        false,
        sp(),
    )?;
    let (_, mis) = b.emit_prim(mrid, PrimOp::AtomIs(nil), &[mps[0]], f_bool(), sp())?;
    let (mr, mrp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, mhd) = b.emit_prim(mr, PrimOp::TupleGet(0), &[mrp[0]], f_int(), sp())?;
    let (_, mtl) = b.emit_prim(mr, PrimOp::TupleGet(1), &[mrp[0]], f_unk(), sp())?;
    let (_, mrec) = b.emit_apply(mr, ApplyTarget::Direct(mfid), &[mtl], &[f_unk()], sp())?;
    let (_, mcons) = b.emit_prim(mr, PrimOp::TupleMake, &[mhd, mrec[0]], f_unk(), sp())?;
    b.set_region_results(mr, &[mcons])?;
    let (mb, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, mn) = b.emit_const(mb, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(mb, &[mn])?;
    let (_, mg) = b.emit_gamma(mrid, mis, &[mps[0]], &[mr, mb], &[f_unk()], sp())?;
    b.set_region_results(mrid, &[mg[0]])?;

    let specs = [ParamSpec::new(f_unk()), ParamSpec::new(f_int())];
    let (sfid, srid, sps) = b.begin_function(interner.intern("sum_list"), &specs, false, sp())?;
    let (_, sis) = b.emit_prim(srid, PrimOp::AtomIs(nil), &[sps[0]], f_bool(), sp())?;
    let (sr, srp) = b.create_region(RegionKind::GammaBranch, &specs)?;
    let (_, shd) = b.emit_prim(sr, PrimOp::TupleGet(0), &[srp[0]], f_int(), sp())?;
    let (_, stl) = b.emit_prim(sr, PrimOp::TupleGet(1), &[srp[0]], f_unk(), sp())?;
    let (_, nacc) = b.emit_prim(sr, PrimOp::Add, &[srp[1], shd], f_int(), sp())?;
    let (_, tail) = b.emit_apply(
        sr,
        ApplyTarget::Direct(sfid),
        &[stl, nacc],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(sr, &[tail[0]])?;
    let (sb, sbp) = b.create_region(RegionKind::GammaBranch, &specs)?;
    b.set_region_results(sb, &[sbp[1]])?;
    let (_, sg) = b.emit_gamma(srid, sis, &sps, &[sr, sb], &[f_int()], sp())?;
    b.set_region_results(srid, &[sg[0]])?;
    Ok((mfid, sfid))
}

#[test]
fn forged_rec_fuse_cert_hoisting_untrusted_unknown_or_typed_prims() -> TestRes {
    let mut interner = Interner::new();
    let nil = interner.intern("nil");
    for (extra_fact, op_tag) in [
        (f_unk(), 0u8),
        (f_unk(), 1),
        (f_unk(), 2),
        (f_unk(), 3),
        (f_unk(), 4),
        (EdgeFact::typed(ZirType::F64), 5),
        (EdgeFact::typed(ZirType::F32), 6),
        (EdgeFact::typed(ZirType::Str), 7),
        (EdgeFact::typed(ZirType::Atom(Some(nil))), 8),
        (EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int))), 9),
    ] {
        let mut b = ModuleBuilder::new();
        let (map1, sum_f) = add_map_and_sum(&mut b, &mut interner, nil)?;
        let specs = [ParamSpec::new(f_unk()), ParamSpec::new(extra_fact)];
        let (fid, rid, ps) = b.begin_function(interner.intern("c"), &specs, true, sp())?;
        b.set_entry(fid);
        let (pn, m1) = b.emit_apply(rid, ApplyTarget::Direct(map1), &[ps[0]], &[f_unk()], sp())?;
        let mid = match op_tag {
            0 => {
                b.emit_prim(rid, PrimOp::Add, &[ps[1], ps[1]], f_unk(), sp())?
                    .1
            }
            1 => {
                b.emit_prim(rid, PrimOp::TupleGet(99), &[ps[1]], f_unk(), sp())?
                    .1
            }
            2 => {
                b.emit_prim(rid, PrimOp::AtomPayload, &[ps[1]], f_unk(), sp())?
                    .1
            }
            3 => {
                b.emit_prim(rid, PrimOp::MapValues, &[ps[1]], f_unk(), sp())?
                    .1
            }
            4 => {
                b.emit_prim(rid, PrimOp::ArrayPush, &[ps[1], ps[1]], f_unk(), sp())?
                    .1
            }
            5 => {
                let (_, c) = b.emit_const(
                    rid,
                    ConstVal::F64(CanonF64::new(1.0)),
                    EdgeFact::typed(ZirType::F64),
                    sp(),
                )?;
                b.emit_prim(
                    rid,
                    PrimOp::Add,
                    &[ps[1], c],
                    EdgeFact::typed(ZirType::F64),
                    sp(),
                )?
                .1
            }
            6 => {
                let (_, c) = b.emit_const(
                    rid,
                    ConstVal::F32(CanonF32::new(1.0)),
                    EdgeFact::typed(ZirType::F32),
                    sp(),
                )?;
                b.emit_prim(
                    rid,
                    PrimOp::Sub,
                    &[ps[1], c],
                    EdgeFact::typed(ZirType::F32),
                    sp(),
                )?
                .1
            }
            7 => {
                b.emit_prim(rid, PrimOp::Lt, &[ps[1], ps[1]], f_bool(), sp())?
                    .1
            }
            8 => {
                b.emit_prim(rid, PrimOp::AtomTag, &[ps[1]], f_int(), sp())?
                    .1
            }
            _ => b.emit_prim(rid, PrimOp::SetLen, &[ps[1]], f_int(), sp())?.1,
        };
        let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (cn, s) = b.emit_apply(
            rid,
            ApplyTarget::Direct(sum_f),
            &[m1[0], z0],
            &[f_int()],
            sp(),
        )?;
        let (_, out) = b.emit_prim(rid, PrimOp::TupleMake, &[s[0], mid], f_unk(), sp())?;
        b.set_region_results(rid, &[out])?;
        let m = b.finish();
        let bd = alpha_hash_module(&m, &interner)?;
        let step = RecFuseStep {
            kind: RecFuseKind::RecDeforest,
            witness: RecFuseWitness::RecDeforest {
                caller_func: fid,
                caller_region: rid,
                producer_func: map1,
                consumer_func: sum_f,
                producer_call: pn,
                consumer_call: cn,
                intermediate_value: m1[0],
                consumer_list_slot: 0,
                fused_theta: NodeId(999),
                deforested_allocs: 1,
            },
            before_step_digest: bd,
            after_step_digest: bd,
        };
        let cert = signed_cert_for(&m, &m, vec![step], &interner)?;
        let res = verify_rec_fuse_cert(&m, &m, &cert, &interner);
        if op_tag <= 4 {
            assert!(
                matches!(res, Err(RecFuseCheckError::FailureOrderViolation { .. })),
                "untrusted op_tag={op_tag} must fail with FailureOrderViolation (got {res:?})"
            );
        } else {
            // Typed total-pure ops pass ordering and only fail on our dummy fused_theta handle!
            assert!(
                matches!(res, Err(RecFuseCheckError::InvalidStepWitness { .. })),
                "typed op_tag={op_tag} must pass FailureOrderViolation and hit dummy handle (got {res:?})"
            );
        }
    }

    // `#1511` Defect 3: untrusted `RecordMake`, `MapMake`, `SetMake`, and `MapContains`
    // MUST fail with `FailureOrderViolation`, while valid typed scalar-keyed forms pass ordering.
    let f_fn = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let f_atom_tag = EdgeFact::typed(ZirType::Atom(Some(nil)));
    let f_map_int = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));
    let f_map_unk = EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Unknown),
        Box::new(ZirType::Int),
    ));
    let f_map_atom = EdgeFact::typed(ZirType::Map(
        Box::new(ZirType::Atom(Some(nil))),
        Box::new(ZirType::Int),
    ));
    let extra_cases: [(EdgeFact, u8, bool); 15] = [
        (f_int(), 0, false),                       // RecordMake odd arity
        (f_int(), 1, false),                       // RecordMake non-atom key
        (f_atom_tag.clone(), 1, false), // RecordMake non-const Atom param (may be AtomPayload)
        (f_unk(), 2, false),            // MapMake Unknown key
        (f_fn.clone(), 2, false),       // MapMake Function key
        (f_atom_tag.clone(), 2, false), // MapMake Atom param key (may wrap Closure)
        (EdgeFact::typed(ZirType::Str), 3, false), // MapMake mixed Int/Str keys
        (f_unk(), 4, false),            // SetMake Unknown elem
        (f_fn, 4, false),               // SetMake Function elem
        (f_atom_tag, 4, false),         // SetMake Atom param elem (may wrap Closure)
        (f_bool(), 5, false),           // SetMake mixed Int/Bool elems
        (f_map_int.clone(), 6, false),  // MapContains mismatched Str key
        (f_map_unk, 7, false),          // MapContains Unknown map key type
        (f_map_atom, 7, false),         // MapContains Atom map key type
        (f_int(), 8, true),             // Valid RecordMake(ConstAtom)+MapMake+SetMake+MapContains
    ];
    for (p1_fact, kind, expect_ok_order) in extra_cases {
        let mut b = ModuleBuilder::new();
        let (map1, sum_f) = add_map_and_sum(&mut b, &mut interner, nil)?;
        let fld_sym = interner.intern("fld");
        let (fid, rid, ps) = b.begin_function(
            interner.intern("caller_r3"),
            &[ParamSpec::new(f_unk()), ParamSpec::new(p1_fact)],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, k_atom) = b.emit_const(
            rid,
            ConstVal::Atom(fld_sym),
            EdgeFact::typed(ZirType::Atom(Some(fld_sym))),
            sp(),
        )?;
        let (pn, m1) = b.emit_apply(rid, ApplyTarget::Direct(map1), &[ps[0]], &[f_unk()], sp())?;
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let mid = match kind {
            0 => {
                b.emit_prim(rid, PrimOp::RecordMake, &[ps[1]], f_unk(), sp())?
                    .1
            }
            1 => {
                b.emit_prim(rid, PrimOp::RecordMake, &[ps[1], c1], f_unk(), sp())?
                    .1
            }
            2 => {
                b.emit_prim(rid, PrimOp::MapMake, &[ps[1], c1], f_unk(), sp())?
                    .1
            }
            3 => {
                b.emit_prim(rid, PrimOp::MapMake, &[c1, c1, ps[1], c1], f_unk(), sp())?
                    .1
            }
            4 => {
                b.emit_prim(rid, PrimOp::SetMake, &[ps[1]], f_unk(), sp())?
                    .1
            }
            5 => {
                b.emit_prim(rid, PrimOp::SetMake, &[c1, ps[1]], f_unk(), sp())?
                    .1
            }
            6 => {
                let (_, sv) = b.emit_const(
                    rid,
                    ConstVal::Str("k".to_owned()),
                    EdgeFact::typed(ZirType::Str),
                    sp(),
                )?;
                b.emit_prim(rid, PrimOp::MapContains, &[ps[1], sv], f_bool(), sp())?
                    .1
            }
            7 => {
                b.emit_prim(rid, PrimOp::MapContains, &[ps[1], c1], f_bool(), sp())?
                    .1
            }
            _ => {
                let (_, rec0) = b.emit_prim(rid, PrimOp::RecordMake, &[], f_unk(), sp())?;
                let (_, rec) =
                    b.emit_prim(rid, PrimOp::RecordMake, &[k_atom, c1], f_unk(), sp())?;
                let (_, mm0) = b.emit_prim(rid, PrimOp::MapMake, &[], f_unk(), sp())?;
                let (_, mm1) =
                    b.emit_prim(rid, PrimOp::MapMake, &[c1, c1, ps[1], c1], f_unk(), sp())?;
                let (_, mm_int) =
                    b.emit_prim(rid, PrimOp::MapMake, &[c1, c1], f_map_int.clone(), sp())?;
                let (_, mc) =
                    b.emit_prim(rid, PrimOp::MapContains, &[mm_int, c1], f_bool(), sp())?;
                let (_, bt) = b.emit_const(rid, ConstVal::Bool(true), f_bool(), sp())?;
                let (_, sv) = b.emit_const(
                    rid,
                    ConstVal::Str("s".to_owned()),
                    EdgeFact::typed(ZirType::Str),
                    sp(),
                )?;
                let (_, sm0) = b.emit_prim(rid, PrimOp::SetMake, &[], f_unk(), sp())?;
                let (_, sm1) = b.emit_prim(rid, PrimOp::SetMake, &[bt, bt], f_unk(), sp())?;
                let (_, sm2) = b.emit_prim(rid, PrimOp::SetMake, &[sv, sv], f_unk(), sp())?;
                b.emit_prim(
                    rid,
                    PrimOp::TupleMake,
                    &[rec0, rec, mm0, mm1, mc, sm0, sm1, sm2],
                    f_unk(),
                    sp(),
                )?
                .1
            }
        };
        let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (cn, s) = b.emit_apply(
            rid,
            ApplyTarget::Direct(sum_f),
            &[m1[0], z0],
            &[f_int()],
            sp(),
        )?;
        let (_, out) = b.emit_prim(rid, PrimOp::TupleMake, &[s[0], mid], f_unk(), sp())?;
        b.set_region_results(rid, &[out])?;
        let m = b.finish();
        let bd = alpha_hash_module(&m, &interner)?;
        let step = RecFuseStep {
            kind: RecFuseKind::RecDeforest,
            witness: RecFuseWitness::RecDeforest {
                caller_func: fid,
                caller_region: rid,
                producer_func: map1,
                consumer_func: sum_f,
                producer_call: pn,
                consumer_call: cn,
                intermediate_value: m1[0],
                consumer_list_slot: 0,
                fused_theta: NodeId(999),
                deforested_allocs: 1,
            },
            before_step_digest: bd,
            after_step_digest: bd,
        };
        let cert = signed_cert_for(&m, &m, vec![step], &interner)?;
        let res = verify_rec_fuse_cert(&m, &m, &cert, &interner);
        if expect_ok_order {
            assert!(
                matches!(res, Err(RecFuseCheckError::InvalidStepWitness { .. })),
                "valid case kind={kind} must pass FailureOrderViolation (got {res:?})"
            );
        } else if kind == 0 {
            assert!(
                matches!(
                    res,
                    Err(RecFuseCheckError::FailureOrderViolation { .. }
                        | RecFuseCheckError::InvalidZir(zed_zir::ZirError::ArityMismatch { .. }))
                ),
                "untrusted case kind=0 must fail FailureOrderViolation or ArityMismatch (got {res:?})"
            );
        } else {
            assert!(
                matches!(res, Err(RecFuseCheckError::FailureOrderViolation { .. })),
                "untrusted case kind={kind} must fail FailureOrderViolation (got {res:?})"
            );
        }
    }
    Ok(())
}
