//! Exhaustive certification and adversarial forgery rejection tests for UMP-1A
//! (`zed_verify::memory_plan_check`: `build_memory_plan_cert` + `verify_memory_plan_cert`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    Grade, MemoryPlanCertError, build_memory_plan_cert, compute_memory_plan_cert_digest,
    verify_memory_plan_cert,
};
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder,
    ParamSpec, PrimOp, StaticCard, StaticMemoryPlan, StaticPlacement, ValueId, ZirModule, ZirType,
    plan_module_rc, plan_static_memory,
};

type TestRes = Result<(), Box<dyn Error>>;

fn i64_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(1000),
    )))
}

fn arr_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

type CertifiedSample = (
    ZirModule,
    Interner,
    zed_zir::ModuleRcPlan,
    StaticMemoryPlan,
    zed_zir::FuncId,
    zed_zir::FuncId,
    zed_zir::NodeId,
    ValueId,
    zed_zir::RegionId,
);

fn build_certified_sample() -> Result<CertifiedSample, Box<dyn Error>> {
    let mut it = Interner::new();
    let f_helper = it.intern("helper");
    let f_main = it.intern("main");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (h_fid, r_h, hps) = mb.begin_function(
        f_helper,
        &[ParamSpec::new(arr_fact()), ParamSpec::new(i64_fact())],
        false,
        sp,
    )?;
    let (n_h_push, h_out) =
        mb.emit_prim(r_h, PrimOp::ArrayPush, &[hps[0], hps[1]], arr_fact(), sp)?;
    mb.set_region_results(r_h, &[h_out])?;

    let (m_fid, r_m, mps) = mb.begin_function(f_main, &[ParamSpec::new(arr_fact())], true, sp)?;
    mb.set_entry(m_fid);
    let (_, c1) = mb.emit_const(r_m, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (_, fresh) = mb.emit_prim(r_m, PrimOp::ArrayMake, &[c1], arr_fact(), sp)?;
    let (_, h_res) = mb.emit_apply(
        r_m,
        ApplyTarget::Direct(h_fid),
        &[fresh, c1],
        &[arr_fact()],
        sp,
    )?;
    let (_, len_v) = mb.emit_prim(r_m, PrimOp::ArrayLen, &[h_res[0]], i64_fact(), sp)?;
    let _ = mps;
    mb.set_region_results(r_m, &[len_v])?;
    let m = mb.finish();
    let rc = plan_module_rc(&m)?;
    let plan = plan_static_memory(&m, &rc)?;
    Ok((m, it, rc, plan, m_fid, h_fid, n_h_push, mps[0], r_m))
}

#[test]
fn valid_plan_certifies_and_sound_demotions_accepted() -> TestRes {
    let (m, it, rc, plan, _, _, n_h_push, _, _) = build_certified_sample()?;
    let cert = build_memory_plan_cert(&m, &it, &plan)?;
    assert_eq!(
        cert.cert_digest,
        compute_memory_plan_cert_digest(cert.module_digest, cert.plan_digest)
    );
    let rep = verify_memory_plan_cert(&m, &it, &rc, &plan, &cert)?;
    assert_eq!(rep.grade, Grade::Proved);
    assert!(rep.unique_values_verified >= 2);
    assert!(rep.elided_cow_checks_verified >= 1);

    // Sound conservative demotions (Unique -> Dynamic, StackLocal -> Heap, clearing flags) MUST pass!
    let mut demoted = plan.clone();
    for (_, card) in demoted.value_card.iter_mut() {
        if *card == StaticCard::Unique {
            *card = StaticCard::Dynamic;
        }
    }
    for (_, pl) in demoted.value_placement.iter_mut() {
        if matches!(*pl, StaticPlacement::StackLocal { .. }) {
            *pl = StaticPlacement::Heap;
        }
    }
    if let Some(el) = demoted.node_elisions.get_mut(n_h_push) {
        el.elide_cow_check = false;
    }
    let cert_d = build_memory_plan_cert(&m, &it, &demoted)?;
    let rep_d = verify_memory_plan_cert(&m, &it, &rc, &demoted, &cert_d)?;
    assert_eq!(rep_d.grade, Grade::Proved);
    assert_eq!(rep_d.unique_values_verified, 0);
    assert_eq!(rep_d.elided_cow_checks_verified, 0);
    Ok(())
}

#[test]
fn rejects_tampered_cert_digests_and_table_lengths() -> TestRes {
    let (m, it, rc, plan, _, _, _, _, _) = build_certified_sample()?;
    let cert = build_memory_plan_cert(&m, &it, &plan)?;
    let bad_d = Digest::from_bytes([0xAB; Digest::LEN]);

    let mut c1 = cert.clone();
    c1.module_digest = bad_d;
    assert!(matches!(
        verify_memory_plan_cert(&m, &it, &rc, &plan, &c1),
        Err(MemoryPlanCertError::CertMismatch { .. })
    ));

    let mut c2 = cert.clone();
    c2.plan_digest = bad_d;
    assert!(matches!(
        verify_memory_plan_cert(&m, &it, &rc, &plan, &c2),
        Err(MemoryPlanCertError::CertMismatch { .. })
    ));

    let mut c3 = cert.clone();
    c3.cert_digest = bad_d;
    assert!(matches!(
        verify_memory_plan_cert(&m, &it, &rc, &plan, &c3),
        Err(MemoryPlanCertError::CertMismatch { .. })
    ));

    let mut short_plan = plan.clone();
    short_plan.value_card = zed_ds::DenseMap::default();
    let short_cert = build_memory_plan_cert(&m, &it, &short_plan)?;
    assert!(matches!(
        verify_memory_plan_cert(&m, &it, &rc, &short_plan, &short_cert),
        Err(MemoryPlanCertError::CertMismatch { .. })
    ));
    Ok(())
}

#[test]
fn rejects_forged_card_placement_elision_and_region_masks() -> TestRes {
    let (m, it, rc, plan, _, _, n_h_push, param_v, r_m) = build_certified_sample()?;

    // 1. Forged Unique cardinality on Dynamic entry parameter.
    let mut forged_c = plan.clone();
    forged_c.value_card.insert(param_v, StaticCard::Unique);
    let cert_c = build_memory_plan_cert(&m, &it, &forged_c)?;
    assert!(matches!(
        verify_memory_plan_cert(&m, &it, &rc, &forged_c, &cert_c),
        Err(MemoryPlanCertError::UnsoundCardClaim { value, .. }) if value == param_v
    ));

    // 2. Forged StackLocal placement on Heap parameter.
    let mut forged_p = plan.clone();
    forged_p.value_placement.insert(
        param_v,
        StaticPlacement::StackLocal {
            enclosing_region: r_m,
        },
    );
    let cert_p = build_memory_plan_cert(&m, &it, &forged_p)?;
    assert!(matches!(
        verify_memory_plan_cert(&m, &it, &rc, &forged_p, &cert_p),
        Err(MemoryPlanCertError::UnsoundPlacementClaim { value, .. }) if value == param_v
    ));

    // 3. Forged unconditional_reuse, unconditional_dismantle, unique/shared drop masks on node.
    for mutator in [
        |el: &mut zed_zir::NodeElisionPlan| el.unconditional_reuse = true,
        |el: &mut zed_zir::NodeElisionPlan| el.unconditional_dismantle = true,
        |el: &mut zed_zir::NodeElisionPlan| el.unique_pre_drop_mask |= 1 << 60,
        |el: &mut zed_zir::NodeElisionPlan| el.shared_post_drop_mask |= 1 << 60,
    ] {
        let mut fp = plan.clone();
        if let Some(el) = fp.node_elisions.get_mut(n_h_push) {
            mutator(el);
        }
        let fc = build_memory_plan_cert(&m, &it, &fp)?;
        assert!(matches!(
            verify_memory_plan_cert(&m, &it, &rc, &fp, &fc),
            Err(MemoryPlanCertError::UnsoundNodeElision { node, .. }) if node == n_h_push
        ));
    }

    // 4. Forged region unique/shared entry/exit drop masks.
    for mutator in [
        |re: &mut zed_zir::RegionElisionPlan| re.unique_entry_drop_mask |= 1 << 61,
        |re: &mut zed_zir::RegionElisionPlan| re.shared_exit_drop_mask |= 1 << 61,
    ] {
        let mut fp = plan.clone();
        if let Some(re) = fp.region_elisions.get_mut(r_m) {
            mutator(re);
        }
        let fc = build_memory_plan_cert(&m, &it, &fp)?;
        assert!(matches!(
            verify_memory_plan_cert(&m, &it, &rc, &fp, &fc),
            Err(MemoryPlanCertError::UnsoundRegionElision { region, .. }) if region == r_m
        ));
    }
    Ok(())
}

#[test]
fn rejects_forged_param_seeds_return_cards_and_multi_use_unique() -> TestRes {
    let (m, it, rc, plan, m_fid, h_fid, _, _, _) = build_certified_sample()?;

    // 1. Forged Unique param seed on exported entry function `main` -> UnsoundParamSeed!
    let mut fp_seed = plan.clone();
    fp_seed
        .func_param_seeds
        .insert(m_fid, vec![StaticCard::Unique]);
    let fc_seed = build_memory_plan_cert(&m, &it, &fp_seed)?;
    assert!(matches!(
        verify_memory_plan_cert(&m, &it, &rc, &fp_seed, &fc_seed),
        Err(MemoryPlanCertError::UnsoundParamSeed { func, .. }) if func == m_fid
    ));

    // 2. Forged Unique return card on scalar function `main` -> UnsoundReturnCard!
    let mut fp_ret = plan.clone();
    fp_ret
        .func_return_cards
        .insert(m_fid, vec![StaticCard::Unique]);
    let fc_ret = build_memory_plan_cert(&m, &it, &fp_ret)?;
    assert!(matches!(
        verify_memory_plan_cert(&m, &it, &rc, &fp_ret, &fc_ret),
        Err(MemoryPlanCertError::UnsoundReturnCard { func, .. }) if func == m_fid
    ));

    // 3. Forged multi-use AliasClass::Unique in ZIR edge_facts -> MultiUseUniqueConflict!
    let mut it2 = Interner::new();
    let f_bad = it2.intern("bad_alias");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (bfid, r0, _) = mb.begin_function(f_bad, &[], true, sp)?;
    mb.set_entry(bfid);
    let (_, c1) = mb.emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (_, a) = mb.emit_prim(
        r0,
        PrimOp::ArrayMake,
        &[c1],
        arr_fact().with_alias(AliasClass::Unique),
        sp,
    )?;
    let (_, p1) = mb.emit_prim(r0, PrimOp::ArrayPush, &[a, c1], arr_fact(), sp)?;
    let (_, p2) = mb.emit_prim(r0, PrimOp::ArrayPush, &[a, c1], arr_fact(), sp)?;
    let (_, l1) = mb.emit_prim(r0, PrimOp::ArrayLen, &[p1], i64_fact(), sp)?;
    let (_, l2) = mb.emit_prim(r0, PrimOp::ArrayLen, &[p2], i64_fact(), sp)?;
    let (_, sum) = mb.emit_prim(r0, PrimOp::Add, &[l1, l2], i64_fact(), sp)?;
    mb.set_region_results(r0, &[sum])?;
    let bad_m = mb.finish();
    let bad_rc = plan_module_rc(&bad_m)?;
    let bad_plan = plan_static_memory(&bad_m, &bad_rc)?;
    let bad_cert = build_memory_plan_cert(&bad_m, &it2, &bad_plan)?;
    assert!(matches!(
        verify_memory_plan_cert(&bad_m, &it2, &bad_rc, &bad_plan, &bad_cert),
        Err(MemoryPlanCertError::MultiUseUniqueConflict { value }) if value == a
    ));
    let _ = h_fid;
    Ok(())
}

#[test]
fn rejects_forged_cow_and_all_mismatched_table_lengths_and_counts_stack_local() -> TestRes {
    let mut it = Interner::new();
    let f_main = it.intern("stack_and_lengths");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (fid, r0, mps) = mb.begin_function(f_main, &[ParamSpec::new(arr_fact())], true, sp)?;
    mb.set_entry(fid);
    let (_, c1) = mb.emit_const(r0, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (_, tmp) = mb.emit_prim(r0, PrimOp::ArrayMake, &[c1], arr_fact(), sp)?;
    let (_, tlen) = mb.emit_prim(r0, PrimOp::ArrayLen, &[tmp], i64_fact(), sp)?;
    let (n_dyn_push, pushed) =
        mb.emit_prim(r0, PrimOp::ArrayPush, &[mps[0], tlen], arr_fact(), sp)?;
    mb.set_region_results(r0, &[pushed])?;
    let m = mb.finish();
    let rc = plan_module_rc(&m)?;
    let plan = plan_static_memory(&m, &rc)?;
    let cert = build_memory_plan_cert(&m, &it, &plan)?;
    let rep = verify_memory_plan_cert(&m, &it, &rc, &plan, &cert)?;
    assert!(rep.stack_local_verified >= 1);

    // 1. Forged elide_cow_check on Dynamic ArrayPush -> UnsoundNodeElision!
    let mut fp_cow = plan.clone();
    if let Some(el) = fp_cow.node_elisions.get_mut(n_dyn_push) {
        el.elide_cow_check = true;
    }
    let fc_cow = build_memory_plan_cert(&m, &it, &fp_cow)?;
    assert!(matches!(
        verify_memory_plan_cert(&m, &it, &rc, &fp_cow, &fc_cow),
        Err(MemoryPlanCertError::UnsoundNodeElision { node, .. }) if node == n_dyn_push
    ));

    // 2. Wrong node_elisions length -> CertMismatch!
    let mut fp_nlen = plan.clone();
    fp_nlen.node_elisions = zed_ds::DenseMap::default();
    let fc_nlen = build_memory_plan_cert(&m, &it, &fp_nlen)?;
    assert!(matches!(
        verify_memory_plan_cert(&m, &it, &rc, &fp_nlen, &fc_nlen),
        Err(MemoryPlanCertError::CertMismatch { .. })
    ));

    // 3. Wrong region_elisions length -> CertMismatch!
    let mut fp_rlen = plan.clone();
    fp_rlen.region_elisions = zed_ds::DenseMap::default();
    let fc_rlen = build_memory_plan_cert(&m, &it, &fp_rlen)?;
    assert!(matches!(
        verify_memory_plan_cert(&m, &it, &rc, &fp_rlen, &fc_rlen),
        Err(MemoryPlanCertError::CertMismatch { .. })
    ));

    // 4. Wrong func_return_cards table length -> CertMismatch!
    let mut fp_flen = plan.clone();
    fp_flen.func_return_cards = zed_ds::DenseMap::default();
    let fc_flen = build_memory_plan_cert(&m, &it, &fp_flen)?;
    assert!(matches!(
        verify_memory_plan_cert(&m, &it, &rc, &fp_flen, &fc_flen),
        Err(MemoryPlanCertError::CertMismatch { .. })
    ));

    // 5. Wrong func_return_cards arity for fid -> CertMismatch!
    let mut fp_arity = plan.clone();
    fp_arity.func_return_cards.insert(fid, vec![]);
    let fc_arity = build_memory_plan_cert(&m, &it, &fp_arity)?;
    assert!(matches!(
        verify_memory_plan_cert(&m, &it, &rc, &fp_arity, &fc_arity),
        Err(MemoryPlanCertError::CertMismatch { .. })
    ));
    Ok(())
}

#[test]
fn borrowed_direct_calls_accept_unique_while_owned_multi_call_rejects() -> TestRes {
    let sp = Span::synthetic();
    // 1. Two direct calls that BORROW a fresh Unique array -> apply_alias_facts stamps Unique,
    //    and verify_memory_plan_cert accepts because both direct-call slots are OwnershipMode::Borrowed.
    let mut it = Interner::new();
    let f_len = it.intern("borrow_len");
    let f_main = it.intern("main_borrow");
    let mut mb = ModuleBuilder::new();
    let (lfid, lr, lps) = mb.begin_function(f_len, &[ParamSpec::new(arr_fact())], false, sp)?;
    let (_, ln) = mb.emit_prim(lr, PrimOp::ArrayLen, &[lps[0]], i64_fact(), sp)?;
    mb.set_region_results(lr, &[ln])?;
    let (mfid, mr, _) = mb.begin_function(f_main, &[], true, sp)?;
    mb.set_entry(mfid);
    let (_, c1) = mb.emit_const(mr, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (_, a) = mb.emit_prim(mr, PrimOp::ArrayMake, &[c1], arr_fact(), sp)?;
    let (_, r1) = mb.emit_apply(mr, ApplyTarget::Direct(lfid), &[a], &[i64_fact()], sp)?;
    let (_, r2) = mb.emit_apply(mr, ApplyTarget::Direct(lfid), &[a], &[i64_fact()], sp)?;
    let (_, sum) = mb.emit_prim(mr, PrimOp::Add, &[r1[0], r2[0]], i64_fact(), sp)?;
    mb.set_region_results(mr, &[sum])?;
    let mut m_ok = mb.finish();
    let rc_ok = plan_module_rc(&m_ok)?;
    zed_zir::apply_alias_facts(&mut m_ok, &rc_ok);
    assert_eq!(m_ok.edge_fact(a).map(|f| f.alias), Some(AliasClass::Unique));
    let plan_ok = plan_static_memory(&m_ok, &rc_ok)?;
    let cert_ok = build_memory_plan_cert(&m_ok, &it, &plan_ok)?;
    verify_memory_plan_cert(&m_ok, &it, &rc_ok, &plan_ok, &cert_ok)?;

    // 2. Two direct calls that CONSUME (Owned) a forged AliasClass::Unique array -> MUST reject!
    let mut it2 = Interner::new();
    let f_push = it2.intern("own_push");
    let f_main2 = it2.intern("main_own");
    let mut mb2 = ModuleBuilder::new();
    let (pfid, pr, pps) = mb2.begin_function(
        f_push,
        &[ParamSpec::new(arr_fact()), ParamSpec::new(i64_fact())],
        false,
        sp,
    )?;
    let (_, pushed) = mb2.emit_prim(pr, PrimOp::ArrayPush, &[pps[0], pps[1]], arr_fact(), sp)?;
    mb2.set_region_results(pr, &[pushed])?;
    let (m2fid, m2r, _) = mb2.begin_function(f_main2, &[], true, sp)?;
    mb2.set_entry(m2fid);
    let (_, k1) = mb2.emit_const(m2r, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (_, a2) = mb2.emit_prim(
        m2r,
        PrimOp::ArrayMake,
        &[k1],
        arr_fact().with_alias(AliasClass::Unique),
        sp,
    )?;
    let (_, o1) = mb2.emit_apply(m2r, ApplyTarget::Direct(pfid), &[a2, k1], &[arr_fact()], sp)?;
    let (_, o2) = mb2.emit_apply(m2r, ApplyTarget::Direct(pfid), &[a2, k1], &[arr_fact()], sp)?;
    let (_, l1) = mb2.emit_prim(m2r, PrimOp::ArrayLen, &[o1[0]], i64_fact(), sp)?;
    let (_, l2) = mb2.emit_prim(m2r, PrimOp::ArrayLen, &[o2[0]], i64_fact(), sp)?;
    let (_, tot) = mb2.emit_prim(m2r, PrimOp::Add, &[l1, l2], i64_fact(), sp)?;
    mb2.set_region_results(m2r, &[tot])?;
    let m_bad = mb2.finish();
    let rc_bad = plan_module_rc(&m_bad)?;
    let plan_bad = plan_static_memory(&m_bad, &rc_bad)?;
    let cert_bad = build_memory_plan_cert(&m_bad, &it2, &plan_bad)?;
    assert!(matches!(
        verify_memory_plan_cert(&m_bad, &it2, &rc_bad, &plan_bad, &cert_bad),
        Err(MemoryPlanCertError::MultiUseUniqueConflict { value }) if value == a2
    ));
    Ok(())
}
