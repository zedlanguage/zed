//! Independent tiny-TCB verification tests for `zed-verify::reuse_check`
//! (`R4-02b/reuse-opt`, `design/05-01 §2.4, §2.4.1–§2.4.3`).
//!
//! Strictly TCB-isolated: depends ONLY on `zed-verify` and Layer-0/1 crates
//! (zero `zed-opt` dependency). Exercises valid TRMC, alias-writeback, and
//! no-op `--debug` transitions alongside fail-closed rejections for semantically
//! mutated `after` modules with re-signed valid plans/certs, forged `AliasClass`
//! upgrades, forged TRMC `BoxAllocZeroed`/`WriteHoleSlot` ops, and cert tampers.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    Grade, REUSE_OPT_CERT_HASH_TAG, ReuseCheckError, ReuseOptCert, compute_reuse_opt_cert_digest,
    verify_reuse_opt_cert,
};
use zed_zir::{
    AliasClass, ApplyTarget, ClosureAllocMode, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeKind,
    ParamSpec, PrimOp, REFCOUNT_FRAME, RegionKind, ReuseLoopPlan, TrmcHoleOp, ZirModule, ZirType,
    alpha_hash_module, apply_alias_facts, compute_reuse_loop_digest, encode_reuse_loop_plan,
    lower_trmc_module, plan_reuse_loop_with_trmc,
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
fn f_tup2() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]))
}
fn f_fn_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    })
}

fn sign_cert(
    before: &ZirModule,
    after: &ZirModule,
    plan: &ReuseLoopPlan,
    interner: &Interner,
    embed_bytes: bool,
) -> Result<ReuseOptCert, Box<dyn Error>> {
    let before_digest = alpha_hash_module(before, interner)?;
    let after_digest = alpha_hash_module(after, interner)?;
    let plan_digest = plan.digest;
    let cert_digest = compute_reuse_opt_cert_digest(before_digest, after_digest, plan_digest);
    Ok(ReuseOptCert {
        before_digest,
        after_digest,
        plan_digest,
        plan_bytes: embed_bytes.then(|| encode_reuse_loop_plan(plan)),
        cert_digest,
    })
}

fn build_const_module(interner: &mut Interner, val: i64) -> Result<ZirModule, Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let f = interner.intern("const_entry");
    let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
    b.set_entry(fid);
    let (_, c) = b.emit_const(rid, ConstVal::Int(Int::from(val)), f_int(), sp())?;
    b.set_region_results(rid, &[c])?;
    Ok(b.finish())
}

fn build_trmc_map_module(interner: &mut Interner, bias: i64) -> Result<ZirModule, Box<dyn Error>> {
    let nil = interner.intern("nil");
    let f_map = interner.intern("map_list");
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(f_map, &[ParamSpec::new(f_unk())], true, sp())?;
    b.set_entry(fid);
    let (_, is_nil) = b.emit_prim(rid, PrimOp::AtomIs(nil), &[ps[0]], f_bool(), sp())?;
    let (br_rec, rp) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, hd) = b.emit_prim(br_rec, PrimOp::TupleGet(0), &[rp[0]], f_int(), sp())?;
    let (_, tl) = b.emit_prim(br_rec, PrimOp::TupleGet(1), &[rp[0]], f_unk(), sp())?;
    let (_, cb) = b.emit_const(br_rec, ConstVal::Int(Int::from(bias)), f_int(), sp())?;
    let (_, mapped) = b.emit_prim(br_rec, PrimOp::Add, &[hd, cb], f_int(), sp())?;
    let (_, rec) = b.emit_apply(br_rec, ApplyTarget::Direct(fid), &[tl], &[f_unk()], sp())?;
    let (_, cons) = b.emit_prim(br_rec, PrimOp::TupleMake, &[mapped, rec[0]], f_unk(), sp())?;
    b.set_region_results(br_rec, &[cons])?;
    let (br_base, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_unk())])?;
    let (_, nv) = b.emit_const(br_base, ConstVal::Atom(nil), f_unk(), sp())?;
    b.set_region_results(br_base, &[nv])?;
    let (_, g) = b.emit_gamma(rid, is_nil, &[ps[0]], &[br_rec, br_base], &[f_unk()], sp())?;
    b.set_region_results(rid, &[g[0]])?;
    Ok(b.finish())
}

fn build_theta_reuse_and_frame_module(
    interner: &mut Interner,
) -> Result<ZirModule, Box<dyn Error>> {
    let f_entry = interner.intern("theta_reuse");
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(f_entry, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(fid);
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, one_l) = b.emit_const(lr, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, inc) = b.emit_prim(lr, PrimOp::Add, &[lp[0], one_l], f_int(), sp())?;
    b.set_region_results(lr, &[inc])?;
    let (_, cb) = b.emit_lambda(rid, lr, 1, 1, &[], f_fn_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, init_t) = b.emit_prim(rid, PrimOp::TupleMake, &[z, ps[0]], f_tup2(), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_tup2())],
    )?;
    let (_, a) = b.emit_prim(tb, PrimOp::TupleGet(0), &[tp[1]], f_int(), sp())?;
    let (_, na) = b.emit_apply(tb, ApplyTarget::Indirect, &[cb, a], &[f_int()], sp())?;
    let (_, bv) = b.emit_prim(tb, PrimOp::TupleGet(1), &[tp[1]], f_int(), sp())?;
    let (_, nt) = b.emit_prim(tb, PrimOp::TupleMake, &[na[0], bv], f_tup2(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, ps[0]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, nt])?;
    let (_, to) = b.emit_theta(rid, tb, &[z, init_t], &[f_int(), f_tup2()], sp())?;
    b.set_region_results(rid, &[to[1]])?;
    Ok(b.finish())
}

#[test]
fn reuse_check_accepts_noop_alias_writeback_and_trmc_transitions() -> TestRes {
    assert_eq!(REFCOUNT_FRAME, -1);
    assert!(REUSE_OPT_CERT_HASH_TAG.contains("reuse_cert"));

    let mut interner = Interner::new();
    let theta_before = build_theta_reuse_and_frame_module(&mut interner)?;

    // 1. No-op (`--debug` mode): before == after, empty TRMC, no alias writeback.
    let (plan_noop, rc_noop) = plan_reuse_loop_with_trmc(&theta_before, Vec::new(), &interner)?;
    let cert_noop = sign_cert(&theta_before, &theta_before, &plan_noop, &interner, false)?;
    let rep_noop = verify_reuse_opt_cert(
        &theta_before,
        &theta_before,
        &rc_noop,
        &plan_noop,
        &cert_noop,
        &interner,
    )?;
    assert_eq!(rep_noop.grade, Grade::Proved);
    assert_eq!(rep_noop.trmc_funcs_verified, 0);
    assert!(rep_noop.reuse_sites_verified >= 1);
    assert_eq!(rep_noop.frame_callables_verified, 1);
    assert!(plan_noop.closure_sites.iter().any(|cs| {
        cs.alloc_mode == ClosureAllocMode::FrameCallable
            && cs.refcount_sentinel == Some(REFCOUNT_FRAME)
    }));

    // 2. Non-TRMC alias-writeback transition.
    let mut theta_wb = theta_before.clone();
    apply_alias_facts(&mut theta_wb, &rc_noop);
    let mut plan_wb = plan_noop.clone();
    plan_wb.digest = compute_reuse_loop_digest(&plan_wb, &theta_wb, &interner)?;
    let cert_wb = sign_cert(&theta_before, &theta_wb, &plan_wb, &interner, true)?;
    let rep_wb = verify_reuse_opt_cert(
        &theta_before,
        &theta_wb,
        &rc_noop,
        &plan_wb,
        &cert_wb,
        &interner,
    )?;
    assert_eq!(rep_wb.grade, Grade::Proved);
    assert_eq!(rep_wb.trmc_funcs_verified, 0);

    // 3. TRMC lowering without alias writeback.
    let trmc_before = build_trmc_map_module(&mut interner, 7)?;
    let (trmc_after, trmc_funcs) = lower_trmc_module(&trmc_before)?;
    assert_eq!(trmc_funcs.len(), 1);
    assert_eq!(trmc_funcs[0].zero_init_op, TrmcHoleOp::BoxAllocZeroed);
    assert_eq!(trmc_funcs[0].write_hole_op, TrmcHoleOp::WriteHoleSlot);
    let (plan_t, rc_t) = plan_reuse_loop_with_trmc(&trmc_after, trmc_funcs, &interner)?;
    let cert_t = sign_cert(&trmc_before, &trmc_after, &plan_t, &interner, false)?;
    let rep_t = verify_reuse_opt_cert(
        &trmc_before,
        &trmc_after,
        &rc_t,
        &plan_t,
        &cert_t,
        &interner,
    )?;
    assert_eq!(rep_t.grade, Grade::Proved);
    assert_eq!(rep_t.trmc_funcs_verified, 1);

    // 4. TRMC lowering + alias writeback + embedded binary plan_bytes.
    let mut trmc_wb = trmc_after.clone();
    apply_alias_facts(&mut trmc_wb, &rc_t);
    let mut plan_twb = plan_t.clone();
    plan_twb.digest = compute_reuse_loop_digest(&plan_twb, &trmc_wb, &interner)?;
    let cert_twb = sign_cert(&trmc_before, &trmc_wb, &plan_twb, &interner, true)?;
    let rep_twb = verify_reuse_opt_cert(
        &trmc_before,
        &trmc_wb,
        &rc_t,
        &plan_twb,
        &cert_twb,
        &interner,
    )?;
    assert_eq!(rep_twb.grade, Grade::Proved);
    assert_eq!(rep_twb.trmc_funcs_verified, 1);
    Ok(())
}

#[test]
fn reuse_check_rejects_semantically_mutated_after_with_valid_resigned_cert() -> TestRes {
    let mut interner = Interner::new();

    // Case 1: Non-TRMC semantic replacement (`1` -> `999`) with valid re-signed plan & cert.
    let before = build_const_module(&mut interner, 1)?;
    let forged_after = build_const_module(&mut interner, 999)?;
    let (plan_a, rc_a) = plan_reuse_loop_with_trmc(&forged_after, Vec::new(), &interner)?;
    let cert_a = sign_cert(&before, &forged_after, &plan_a, &interner, true)?;
    let err1 = verify_reuse_opt_cert(&before, &forged_after, &rc_a, &plan_a, &cert_a, &interner)
        .err()
        .ok_or("expected TransitionMismatch for 1 -> 999 non-TRMC forgery")?;
    assert!(matches!(err1, ReuseCheckError::TransitionMismatch { .. }));
    assert!(err1.to_string().contains("transition mismatch"));

    // Case 2: TRMC-lowered `after` semantically mutated (`bias = 7` -> `bias = 999`)
    // with completely valid re-signed `plan`, `rc_plan`, and `cert`.
    let trmc_before = build_trmc_map_module(&mut interner, 7)?;
    let trmc_mut_src = build_trmc_map_module(&mut interner, 999)?;
    let (mut_after, mut_tfs) = lower_trmc_module(&trmc_mut_src)?;
    let (plan_m, rc_m) = plan_reuse_loop_with_trmc(&mut_after, mut_tfs, &interner)?;
    let cert_m = sign_cert(&trmc_before, &mut_after, &plan_m, &interner, true)?;
    let err2 = verify_reuse_opt_cert(&trmc_before, &mut_after, &rc_m, &plan_m, &cert_m, &interner)
        .err()
        .ok_or("expected TransitionMismatch for mutated TRMC after module")?;
    assert!(matches!(err2, ReuseCheckError::TransitionMismatch { .. }));

    // Case 3: Forged `plan.trmc_funcs` when `before` is non-TRMC (`before` != TRMC source).
    let (trmc_ok, ok_tfs) = lower_trmc_module(&trmc_before)?;
    let (plan_ok, rc_ok) = plan_reuse_loop_with_trmc(&trmc_ok, ok_tfs, &interner)?;
    let cert_wrong_before = sign_cert(&before, &trmc_ok, &plan_ok, &interner, false)?;
    let err3 = verify_reuse_opt_cert(
        &before,
        &trmc_ok,
        &rc_ok,
        &plan_ok,
        &cert_wrong_before,
        &interner,
    )
    .err()
    .ok_or("expected TransitionMismatch for non-TRMC before paired with TRMC after")?;
    assert!(matches!(err3, ReuseCheckError::TransitionMismatch { .. }));

    // Case 4: Forged `AliasClass::Unique` upgrade on a shared tuple param in `after`.
    let mut bs = ModuleBuilder::new();
    let f_shr = interner.intern("shared_dup");
    let (sfid, srid, sps) = bs.begin_function(f_shr, &[ParamSpec::new(f_tup2())], true, sp())?;
    bs.set_entry(sfid);
    bs.set_region_results(srid, &[sps[0], sps[0]])?;
    let shared_before = bs.finish();
    let mut forged_alias_after = shared_before.clone();
    if let Some(ef) = forged_alias_after.edge_facts.get_mut(sps[0].0 as usize) {
        ef.alias = AliasClass::Unique;
    }
    let (plan_fa, rc_fa) = plan_reuse_loop_with_trmc(&forged_alias_after, Vec::new(), &interner)?;
    let cert_fa = sign_cert(
        &shared_before,
        &forged_alias_after,
        &plan_fa,
        &interner,
        false,
    )?;
    let err4 = verify_reuse_opt_cert(
        &shared_before,
        &forged_alias_after,
        &rc_fa,
        &plan_fa,
        &cert_fa,
        &interner,
    )
    .err()
    .ok_or("expected TransitionMismatch for forged AliasClass::Unique upgrade")?;
    assert!(matches!(err4, ReuseCheckError::TransitionMismatch { .. }));

    Ok(())
}

#[test]
fn reuse_check_rejects_forged_hole_ops_cert_tampers_and_invalid_zir() -> TestRes {
    let mut interner = Interner::new();
    let trmc_before = build_trmc_map_module(&mut interner, 3)?;
    let (trmc_after, mut trmc_funcs) = lower_trmc_module(&trmc_before)?;
    let (plan, rc) = plan_reuse_loop_with_trmc(&trmc_after, trmc_funcs.clone(), &interner)?;
    let cert = sign_cert(&trmc_before, &trmc_after, &plan, &interner, true)?;

    // 1. Forged `FrameStackCapture` / `ReverseReconstruct` on single-pass Value-Hole TRMC loop -> ReuseLoop error.
    trmc_funcs[0].zero_init_op = TrmcHoleOp::FrameStackCapture;
    trmc_funcs[0].write_hole_op = TrmcHoleOp::ReverseReconstruct;
    let mut forged_hole_plan = plan.clone();
    forged_hole_plan.trmc_funcs = trmc_funcs;
    forged_hole_plan.digest = compute_reuse_loop_digest(&forged_hole_plan, &trmc_after, &interner)?;
    let forged_hole_cert = sign_cert(
        &trmc_before,
        &trmc_after,
        &forged_hole_plan,
        &interner,
        false,
    )?;
    let err_hole = verify_reuse_opt_cert(
        &trmc_before,
        &trmc_after,
        &rc,
        &forged_hole_plan,
        &forged_hole_cert,
        &interner,
    )
    .err()
    .ok_or("expected ReuseLoop error for forged BoxAllocZeroed/WriteHoleSlot")?;
    assert!(matches!(err_hole, ReuseCheckError::ReuseLoop(_)));

    // 2. Digest & embedded plan_bytes tampers -> CertMismatch / ReuseLoop.
    let mut c_before = cert.clone();
    c_before.before_digest = Digest::ZERO;
    assert!(matches!(
        verify_reuse_opt_cert(&trmc_before, &trmc_after, &rc, &plan, &c_before, &interner),
        Err(ReuseCheckError::CertMismatch { .. })
    ));

    let mut c_after = cert.clone();
    c_after.after_digest = Digest::ZERO;
    assert!(matches!(
        verify_reuse_opt_cert(&trmc_before, &trmc_after, &rc, &plan, &c_after, &interner),
        Err(ReuseCheckError::CertMismatch { .. })
    ));

    let mut c_plan = cert.clone();
    c_plan.plan_digest = Digest::ZERO;
    assert!(matches!(
        verify_reuse_opt_cert(&trmc_before, &trmc_after, &rc, &plan, &c_plan, &interner),
        Err(ReuseCheckError::CertMismatch { .. })
    ));

    let mut c_digest = cert.clone();
    c_digest.cert_digest = Digest::ZERO;
    assert!(matches!(
        verify_reuse_opt_cert(&trmc_before, &trmc_after, &rc, &plan, &c_digest, &interner),
        Err(ReuseCheckError::CertMismatch { .. })
    ));

    let mut c_corrupt_bytes = cert.clone();
    if let Some(bytes) = c_corrupt_bytes.plan_bytes.as_mut() {
        bytes[0] ^= 0xFF;
    }
    assert!(matches!(
        verify_reuse_opt_cert(
            &trmc_before,
            &trmc_after,
            &rc,
            &plan,
            &c_corrupt_bytes,
            &interner,
        ),
        Err(ReuseCheckError::ReuseLoop(_))
    ));

    let const_mod = build_const_module(&mut interner, 1)?;
    let (other_plan, _) = plan_reuse_loop_with_trmc(&const_mod, Vec::new(), &interner)?;
    let mut c_wrong_bytes = cert.clone();
    c_wrong_bytes.plan_bytes = Some(encode_reuse_loop_plan(&other_plan));
    assert!(matches!(
        verify_reuse_opt_cert(
            &trmc_before,
            &trmc_after,
            &rc,
            &plan,
            &c_wrong_bytes,
            &interner,
        ),
        Err(ReuseCheckError::CertMismatch { .. })
    ));

    // Corrupt embedded `plan_bytes` -> ReuseLoop codec error.
    let mut c_corrupt_bytes = cert.clone();
    c_corrupt_bytes.plan_bytes = Some(vec![0xff, 0x00]);
    assert!(matches!(
        verify_reuse_opt_cert(
            &trmc_before,
            &trmc_after,
            &rc,
            &plan,
            &c_corrupt_bytes,
            &interner,
        ),
        Err(ReuseCheckError::ReuseLoop(_))
    ));

    // Re-signed cert binding mismatched `other_plan` -> verify_reuse_loop_plan ReuseLoop error.
    let mut c_bad_plan = cert;
    c_bad_plan.plan_digest = other_plan.digest;
    c_bad_plan.cert_digest = compute_reuse_opt_cert_digest(
        c_bad_plan.before_digest,
        c_bad_plan.after_digest,
        c_bad_plan.plan_digest,
    );
    assert!(matches!(
        verify_reuse_opt_cert(
            &trmc_before,
            &trmc_after,
            &rc,
            &other_plan,
            &c_bad_plan,
            &interner,
        ),
        Err(ReuseCheckError::ReuseLoop(_))
    ));

    // 3. Invalid ZIR in before/after -> InvalidZir.
    let invalid = ZirModule {
        entry: Some(FuncId(99)),
        ..ZirModule::default()
    };
    let err_inv_b = verify_reuse_opt_cert(&invalid, &trmc_after, &rc, &plan, &c_before, &interner)
        .err()
        .ok_or("expected InvalidZir for invalid before")?;
    assert!(matches!(err_inv_b, ReuseCheckError::InvalidZir(_)));
    assert!(!err_inv_b.to_string().is_empty());

    let err_inv_a = verify_reuse_opt_cert(&trmc_before, &invalid, &rc, &plan, &c_before, &interner)
        .err()
        .ok_or("expected InvalidZir for invalid after")?;
    assert!(matches!(err_inv_a, ReuseCheckError::InvalidZir(_)));

    // Sanity check: no NodeKind::Apply self-calls remain in `trmc_after`.
    assert!(!trmc_after.nodes.iter_enumerated().any(|(_, n)| matches!(
        n.kind,
        NodeKind::Apply {
            target: ApplyTarget::Direct(FuncId(0))
        }
    )));
    Ok(())
}
