//! Deep Pre-`v0.0.1` tiny-TCB soundness, tamper-rejection, and `>= 95.00%` unrounded
//! coverage closure suite for `crates/zed-verify`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_ds::Id;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::bilinear::decode_bilinear_cert;
use zed_verify::contify_scc_check::{
    ContifySccCert, ContifySccCheckError, ContifySccGroupCert, ContifySccKind,
    compute_contify_scc_cert_digest, verify_contify_scc_cert,
};
use zed_verify::cost_cert::decode_cost_cert;
use zed_verify::decode_termination_cert;
use zed_verify::decode_trace_order_cert;
use zed_verify::discharge::{
    BinderDomain, BuildPolicy, BuildTier, DischargeConfig, DischargeRequest, ObligationBinder,
    ObligationCategory, TierAction, WaiverKind, WaiverRecord, discharge_obligation,
    evaluate_tier_policy, shrink_collection_halving, shrink_int_halving,
};
use zed_verify::egraph_verify::{CertTermId, decode_egraph_cert};
use zed_verify::fptaylor::decode_fptaylor_cert;
use zed_verify::proof_kernel::{ProofExpr, decode_proof_term};
use zed_verify::proof_replay::{decode_proof_artifact, decode_proof_artifact_text};
use zed_verify::rec_fuse_check::decode_rec_fuse_cert;
use zed_verify::stream_fuse_check::decode_stream_fuse_cert;
use zed_verify::{decode_linear_witness, decode_verify_cert};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, RegionKind, ZirModule,
    ZirType, alpha_hash_module,
};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

/// Exercises `shrink_int_halving` and `shrink_collection_halving` across all
/// halving, quarter-range, length-3 pair, empty, and irreducible branches.
#[test]
fn rung7_shrink_int_and_collection_halving_all_branches() {
    // Integer halving: zero, target-fails, positive threshold, negative threshold.
    let (v0, s0) = shrink_int_halving(&Int::zero(), |_| true);
    assert_eq!(v0, Int::zero());
    assert_eq!(s0, 0);

    let (vt, st) = shrink_int_halving(&Int::from(1024), |_| true);
    assert_eq!(vt, Int::zero());
    assert_eq!(st, 1);

    let big = Int::from(1_000_000_000i64);
    let (vp, sp_steps) = shrink_int_halving(&big, |x| *x >= Int::from(137));
    assert_eq!(vp, Int::from(137));
    assert!(sp_steps <= 64, "expected O(log |v|) steps, got {sp_steps}");

    let neg_big = Int::from(-1_000_000i64);
    let (vn, sn_steps) = shrink_int_halving(&neg_big, |x| *x <= Int::from(-42));
    assert_eq!(vn, Int::from(-42));
    assert!(sn_steps <= 48, "expected O(log |v|) steps, got {sn_steps}");

    // Collection halving: empty input.
    let (ce, se) = shrink_collection_halving::<i32>(&[], |_| true);
    assert!(ce.is_empty() && se == 0);

    // Collection halving: empty slice already fails.
    let (c0, s_c0) = shrink_collection_halving(&[1, 2, 3, 4], |_| true);
    assert!(c0.is_empty() && s_c0 == 1);

    // Collection halving: first-half fails then second-half fails.
    let (c_first, _) =
        shrink_collection_halving(&[10, 20, 30, 40, 50, 60, 70, 80], |xs| xs.contains(&20));
    assert_eq!(c_first, vec![20]);

    let (c_second, _) =
        shrink_collection_halving(&[10, 20, 30, 40, 50, 60, 70, 80], |xs| xs.contains(&70));
    assert_eq!(c_second, vec![70]);

    // Collection halving: length >= 4 where neither half fails -> quarter-range drop succeeds
    // (requires both 0 and 7, so dropping middle half [q..3q] succeeds!).
    let (c_q, _) = shrink_collection_halving(&[0, 1, 2, 3, 4, 5, 6, 7], |xs| {
        xs.contains(&0) && xs.contains(&7)
    });
    assert_eq!(c_q, vec![0, 7]);

    // Collection halving: length >= 4 irreducible (all 4 elements required).
    let (c_irred4, _) = shrink_collection_halving(&[1, 2, 3, 4], |xs| xs.len() == 4);
    assert_eq!(c_irred4, vec![1, 2, 3, 4]);

    // Collection halving: length == 3 where dropping one element succeeds (each pair position).
    let (c_3a, _) = shrink_collection_halving(&[1, 2, 3], |xs| xs.contains(&1) && xs.contains(&2));
    assert_eq!(c_3a, vec![1, 2]);
    let (c_3b, _) = shrink_collection_halving(&[1, 2, 3], |xs| xs.contains(&1) && xs.contains(&3));
    assert_eq!(c_3b, vec![1, 3]);
    let (c_3c, _) = shrink_collection_halving(&[1, 2, 3], |xs| xs.contains(&2) && xs.contains(&3));
    assert_eq!(c_3c, vec![2, 3]);

    // Collection halving: length == 3 irreducible.
    let (c_3i, _) = shrink_collection_halving(&[1, 2, 3], |xs| xs.len() == 3);
    assert_eq!(c_3i, vec![1, 2, 3]);
}

/// Exercises `DischargeRequest::soundness`, `WaiverRecord::new`, `TierAction::Silent`
/// on proof-grade non-trust categories, and `CertTermId` `zed_ds::Id` conversions.
#[test]
fn discharge_soundness_waiver_lattice_and_cert_term_id_coverage() {
    let mut interner = Interner::new();
    let x = interner.intern("x");

    // DischargeRequest::soundness constructor (proved trivial tautology x == x).
    let binders = vec![ObligationBinder::new(x, BinderDomain::Int)];
    let taut = ProofExpr::eq(ProofExpr::var(x), ProofExpr::var(x));
    let req_ok = DischargeRequest::soundness("soundness_taut", binders.clone(), taut);
    let out_ok = discharge_obligation(&req_ok, &DischargeConfig::default());
    assert!(out_ok.grade.is_proof_grade());

    // DischargeRequest::soundness constructor (refuted x != x).
    let contra = ProofExpr::bool_lit(false);
    let req_bad = DischargeRequest::soundness("soundness_contra", binders, contra);
    let out_bad = discharge_obligation(&req_bad, &DischargeConfig::default());
    assert!(!out_bad.grade.is_proof_grade());

    // WaiverRecord::new constructor.
    let waiver = WaiverRecord::new(sp(), WaiverKind::Assume, "audited invariant");
    assert_eq!(waiver.kind, WaiverKind::Assume);
    assert_eq!(waiver.reason, "audited invariant");

    // evaluate_tier_policy: proof-grade non-WrittenTrust categories return TierAction::Silent.
    for cat in [
        ObligationCategory::UnprovenBugSite,
        ObligationCategory::NonIsolatedForeign,
        ObligationCategory::UnprovedMemoryBound,
        ObligationCategory::EquivalentWithoutInputs,
    ] {
        for policy in [
            BuildPolicy::DEFAULT,
            BuildPolicy::STRICT,
            BuildPolicy::TOTAL,
        ] {
            assert_eq!(evaluate_tier_policy(policy, cat, true), TierAction::Silent);
            let expected = if policy.tier == BuildTier::Default {
                TierAction::Warn
            } else {
                TierAction::Reject
            };
            assert_eq!(evaluate_tier_policy(policy, cat, false), expected);
        }
    }
    // WrittenTrust is NEVER silent even when is_proof_grade == true.
    assert_eq!(
        evaluate_tier_policy(BuildPolicy::DEFAULT, ObligationCategory::WrittenTrust, true),
        TierAction::Warn
    );
    assert_eq!(
        evaluate_tier_policy(BuildPolicy::STRICT, ObligationCategory::WrittenTrust, true),
        TierAction::Reject
    );

    // CertTermId zed_ds::Id trait roundtrip and Display.
    for raw in [0u32, 1, 42, u32::MAX] {
        let tid = CertTermId::from_u32(raw);
        assert_eq!(tid.to_u32(), raw);
        assert_eq!(format!("{tid}"), format!("t{raw}"));
    }
}

type ContifyFixture = (ZirModule, ZirModule, FuncId, FuncId, Option<FuncId>);

fn build_contify_pair(
    interner: &mut Interner,
    with_extra_func: bool,
    leave_apply_in_fused: bool,
) -> Result<ContifyFixture, Box<dyn Error>> {
    let f0_s = interner.intern("even_fn");
    let f1_s = interner.intern("odd_fn");
    let extra_s = interner.intern("unrelated_fn");
    let x_s = interner.intern("x");
    let ps = [ParamSpec {
        name: Some(x_s),
        fact: f_int(),
    }];
    let p_anon = [ParamSpec {
        name: None,
        fact: f_int(),
    }];

    // Before: f0 -> f1 (tail inside Gamma) and f1 -> f0 (tail), plus optional unrelated f2.
    let mut b = ModuleBuilder::new();
    let (f0, r0, p0) = b.begin_function(f0_s, &ps, true, sp())?;
    let (f1, r1, p1) = b.begin_function(f1_s, &ps, true, sp())?;
    let extra_before = if with_extra_func {
        let (f2, r2, p2) = b.begin_function(extra_s, &ps, false, sp())?;
        b.set_region_results(r2, &[p2[0]])?;
        Some(f2)
    } else {
        None
    };
    b.set_entry(f0);
    let (_, cond) = b.emit_const(r0, ConstVal::Bool(true), f_bool(), sp())?;
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let (_, c0) = b.emit_const(br0, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    b.set_region_results(br0, &[c0])?;
    let (br1, br1_ps) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let (_, call1) = b.emit_apply(br1, ApplyTarget::Direct(f1), &[br1_ps[0]], &[f_int()], sp())?;
    b.set_region_results(br1, &call1)?;
    let (_, g_out) = b.emit_gamma(r0, cond, &[p0[0]], &[br0, br1], &[f_int()], sp())?;
    b.set_region_results(r0, &g_out)?;
    let (_, call0) = b.emit_apply(r1, ApplyTarget::Direct(f0), &[p1[0]], &[f_int()], sp())?;
    b.set_region_results(r1, &call0)?;
    let before = b.finish();

    // After: f0 has Theta (optionally still calling f1), f1 returns param, optional f2 has Theta.
    let mut a = ModuleBuilder::new();
    let (af0, ar0, ap0) = a.begin_function(f0_s, &ps, true, sp())?;
    let (af1, ar1, ap1) = a.begin_function(f1_s, &ps, true, sp())?;
    if with_extra_func {
        let (_af2, ar2, ap2) = a.begin_function(extra_s, &ps, false, sp())?;
        let (tb2, tb2_ps) = a.create_region(RegionKind::ThetaBody, &p_anon)?;
        let (_, stop2) = a.emit_const(tb2, ConstVal::Bool(false), f_bool(), sp())?;
        a.set_region_results(tb2, &[stop2, tb2_ps[0]])?;
        let (_, th2) = a.emit_theta(ar2, tb2, &[ap2[0]], &[f_int()], sp())?;
        a.set_region_results(ar2, &th2)?;
    }
    a.set_entry(af0);
    let (tb, tb_ps) = a.create_region(RegionKind::ThetaBody, &p_anon)?;
    let (_, stop) = a.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    let next_v = if leave_apply_in_fused {
        a.emit_apply(tb, ApplyTarget::Direct(af1), &[tb_ps[0]], &[f_int()], sp())?
            .1[0]
    } else {
        tb_ps[0]
    };
    a.set_region_results(tb, &[stop, next_v])?;
    let (_, th_out) = a.emit_theta(ar0, tb, &[ap0[0]], &[f_int()], sp())?;
    a.set_region_results(ar0, &th_out)?;
    a.set_region_results(ar1, &[ap1[0]])?;
    let after = a.finish();

    Ok((before, after, f0, f1, extra_before))
}

fn make_contify_cert(
    before: &ZirModule,
    after: &ZirModule,
    groups: Vec<ContifySccGroupCert>,
    interner: &Interner,
) -> Result<ContifySccCert, Box<dyn Error>> {
    let before_digest = alpha_hash_module(before, interner)?;
    let after_digest = alpha_hash_module(after, interner)?;
    let cert_digest = compute_contify_scc_cert_digest(before_digest, after_digest, &groups);
    Ok(ContifySccCert {
        before_digest,
        after_digest,
        groups,
        cert_digest,
    })
}

/// Closes remaining soundness tamper-rejection branches in `contify_scc_check.rs`:
/// duplicate `fused_func`, unrelated pre-existing `fused_func`, intra-SCC `Apply`
/// remaining inside `fused_func`, and outer-region result in `find_tail_producer`.
#[test]
fn contify_scc_check_soundness_rejections() -> Res {
    let mut interner = Interner::new();

    // 1. fused_func pointing to an unrelated pre-existing function in before -> rejected.
    let (before, after, f0, f1, extra) = build_contify_pair(&mut interner, true, false)?;
    let f2 = extra.ok_or("expected unrelated function")?;
    let g_unrel = ContifySccGroupCert {
        kind: ContifySccKind::StateMachine,
        members: vec![f0, f1],
        fused_func: f2,
        entry_func: f0,
        shared_slot_count: 1,
        result_count: 1,
    };
    let cert_unrel = make_contify_cert(&before, &after, vec![g_unrel], &interner)?;
    assert!(matches!(
        verify_contify_scc_cert(&before, &after, &cert_unrel, &interner),
        Err(ContifySccCheckError::TransitionMismatch { .. })
    ));

    // 2. Intra-SCC Apply remaining inside fused_func -> rejected.
    let (before2, after2, f0b, f1b, _) = build_contify_pair(&mut interner, false, true)?;
    let g_apply = ContifySccGroupCert {
        kind: ContifySccKind::StateMachine,
        members: vec![f0b, f1b],
        fused_func: f0b,
        entry_func: f0b,
        shared_slot_count: 1,
        result_count: 1,
    };
    let cert_apply = make_contify_cert(&before2, &after2, vec![g_apply], &interner)?;
    assert!(matches!(
        verify_contify_scc_cert(&before2, &after2, &cert_apply, &interner),
        Err(ContifySccCheckError::TransitionMismatch { .. })
    ));

    // 3. Duplicate fused_func across two disjoint SCC groups -> rejected.
    let mut b3 = ModuleBuilder::new();
    let x_s = interner.intern("x");
    let ps = [ParamSpec {
        name: Some(x_s),
        fact: f_int(),
    }];
    let names = ["ga0", "ga1", "gb0", "gb1"];
    let mut fs = Vec::new();
    let mut rs = Vec::new();
    let mut pvs = Vec::new();
    for nm in names {
        let s = interner.intern(nm);
        let (f, r, pv) = b3.begin_function(s, &ps, true, sp())?;
        fs.push(f);
        rs.push(r);
        pvs.push(pv[0]);
    }
    b3.set_entry(fs[0]);
    let (_, c01) = b3.emit_apply(
        rs[0],
        ApplyTarget::Direct(fs[1]),
        &[pvs[0]],
        &[f_int()],
        sp(),
    )?;
    b3.set_region_results(rs[0], &c01)?;
    let (_, c10) = b3.emit_apply(
        rs[1],
        ApplyTarget::Direct(fs[0]),
        &[pvs[1]],
        &[f_int()],
        sp(),
    )?;
    b3.set_region_results(rs[1], &c10)?;
    let (_, c23) = b3.emit_apply(
        rs[2],
        ApplyTarget::Direct(fs[3]),
        &[pvs[2]],
        &[f_int()],
        sp(),
    )?;
    b3.set_region_results(rs[2], &c23)?;
    let (_, c32) = b3.emit_apply(
        rs[3],
        ApplyTarget::Direct(fs[2]),
        &[pvs[3]],
        &[f_int()],
        sp(),
    )?;
    b3.set_region_results(rs[3], &c32)?;
    let before3 = b3.finish();

    let mut a3 = ModuleBuilder::new();
    let p_anon = [ParamSpec {
        name: None,
        fact: f_int(),
    }];
    for (idx, nm) in names.iter().enumerate() {
        let s = interner.intern(nm);
        let (af, ar, ap) = a3.begin_function(s, &ps, true, sp())?;
        if idx == 0 {
            a3.set_entry(af);
            let (tb, tb_ps) = a3.create_region(RegionKind::ThetaBody, &p_anon)?;
            let (_, stop) = a3.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
            a3.set_region_results(tb, &[stop, tb_ps[0]])?;
            let (_, th) = a3.emit_theta(ar, tb, &[ap[0]], &[f_int()], sp())?;
            a3.set_region_results(ar, &th)?;
        } else {
            a3.set_region_results(ar, &[ap[0]])?;
        }
    }
    let after3 = a3.finish();
    let g_a = ContifySccGroupCert {
        kind: ContifySccKind::StateMachine,
        members: vec![fs[0], fs[1]],
        fused_func: fs[0],
        entry_func: fs[0],
        shared_slot_count: 1,
        result_count: 1,
    };
    let g_b = ContifySccGroupCert {
        kind: ContifySccKind::StateMachine,
        members: vec![fs[2], fs[3]],
        fused_func: fs[0],
        entry_func: fs[2],
        shared_slot_count: 1,
        result_count: 1,
    };
    let cert_dup = make_contify_cert(&before3, &after3, vec![g_a, g_b], &interner)?;
    assert!(matches!(
        verify_contify_scc_cert(&before3, &after3, &cert_dup, &interner),
        Err(ContifySccCheckError::CertMismatch { .. })
    ));

    // 4. Outer-region value returned from Gamma branch -> find_tail_producer returns None.
    let mut b4 = ModuleBuilder::new();
    let (h0, hr0, hp0) = b4.begin_function(interner.intern("h0"), &ps, true, sp())?;
    let (h1, hr1, hp1) = b4.begin_function(interner.intern("h1"), &ps, true, sp())?;
    b4.set_entry(h0);
    let (_, outer_c) = b4.emit_const(hr0, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    let (_, cond4) = b4.emit_const(hr0, ConstVal::Bool(true), f_bool(), sp())?;
    let (br_out, _) = b4.create_region(RegionKind::GammaBranch, &p_anon)?;
    b4.set_region_results(br_out, &[outer_c])?;
    let (br_c, _) = b4.create_region(RegionKind::GammaBranch, &p_anon)?;
    let (_, cc) = b4.emit_const(br_c, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    b4.set_region_results(br_c, &[cc])?;
    let (_, go4) = b4.emit_gamma(hr0, cond4, &[hp0[0]], &[br_out, br_c], &[f_int()], sp())?;
    b4.set_region_results(hr0, &go4)?;
    let (_, call_h0) = b4.emit_apply(hr1, ApplyTarget::Direct(h0), &[hp1[0]], &[f_int()], sp())?;
    b4.set_region_results(hr1, &call_h0)?;
    let before4 = b4.finish();
    let cert4 = make_contify_cert(
        &before4,
        &before4,
        vec![ContifySccGroupCert {
            kind: ContifySccKind::StateMachine,
            members: vec![h0, h1],
            fused_func: h0,
            entry_func: h0,
            shared_slot_count: 1,
            result_count: 1,
        }],
        &interner,
    )?;
    assert!(matches!(
        verify_contify_scc_cert(&before4, &before4, &cert4, &interner),
        Err(ContifySccCheckError::TransitionMismatch { .. })
    ));
    Ok(())
}

/// Adversarial binary & text codec fuzz/corruption matrix across EVERY certificate decoder
/// in `crates/zed-verify`: empty, non-canonical varint, varint overflow, anti-OOM giant
/// length prefix, invalid magic/tag, and truncated headers must ALL fail closed with `Err`.
#[test]
fn all_certificate_decoders_fail_closed_on_adversarial_inputs() {
    let huge_len_payload: Vec<u8> = vec![
        b'Z', b'E', b'D', b'C', 1, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01,
    ];
    let non_canon_varint: Vec<u8> = vec![0x80, 0x00, 0x80, 0x00, 0x80, 0x00];
    let varint_overflow: Vec<u8> = vec![0xff; 16];
    let garbage_64: Vec<u8> = (0u8..64).collect();
    let zero_96: Vec<u8> = vec![0u8; 96];

    let payloads: [&[u8]; 7] = [
        &[],
        &[0],
        &[0xff],
        &non_canon_varint,
        &varint_overflow,
        &huge_len_payload,
        &garbage_64,
    ];

    for bytes in payloads.into_iter().chain(std::iter::once(&zero_96[..])) {
        assert!(decode_verify_cert(bytes).is_err());
        assert!(decode_linear_witness(bytes).is_err());
        assert!(decode_egraph_cert(bytes).is_err());
        assert!(decode_trace_order_cert(bytes).is_err());
        assert!(decode_termination_cert(bytes).is_err());
        assert!(decode_cost_cert(bytes).is_err());
        assert!(decode_bilinear_cert(bytes).is_err());
        assert!(decode_fptaylor_cert(bytes).is_err());
        assert!(decode_proof_term(bytes).is_err());
        assert!(decode_proof_artifact(bytes).is_err());
        assert!(decode_rec_fuse_cert(bytes).is_err());
        assert!(decode_stream_fuse_cert(bytes).is_err());
    }

    // Text codec adversarial inputs: empty, huge declared counts, bad hex, truncated.
    for bad_text in [
        "",
        "zed.proof.v1\n",
        "zed.proof.v1 witnesses=999999999 subjects=0\n",
        "zed.proof.v1 witnesses=0 subjects=999999999\n",
        "not-a-proof-artifact\n",
    ] {
        assert!(decode_proof_artifact_text(bad_text).is_err());
    }
}
