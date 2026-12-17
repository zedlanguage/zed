//! Exhaustive soundness, certification, isolation, and adversarial forgery tests
//! for UMP-2 (`zed_opt::rc_specialize` + `zed_verify::rc_spec_check`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::rc_specialize::{RcSpecConfig, specialize_rc_ownership};
use zed_span::Span;
use zed_verify::{
    Grade, RcSpecCertError, RcSpecCloneEntry, build_rc_spec_cert, compute_rc_spec_cert_digest,
    verify_rc_spec_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, CpuTierSpec, DomainSummary, EdgeFact, ElseArm, ForkMode, FuncId,
    IntInterval, JoinMode, ModuleBuilder, ParForkEmitSpec, ParamSpec, PrimOp, RegionKind,
    StaticCard, TargetArch, TierVariantEntry, WorkQuantum, ZirModule, ZirType, plan_module_rc,
    plan_static_memory,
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

fn build_mixed_caller_module() -> Result<(ZirModule, Interner, FuncId, FuncId), Box<dyn Error>> {
    let mut it = Interner::new();
    let f_push = it.intern("push_helper");
    let f_main = it.intern("main");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();

    let (h_fid, r_h, hps) = mb.begin_function(
        f_push,
        &[ParamSpec::new(arr_fact()), ParamSpec::new(i64_fact())],
        false,
        sp,
    )?;
    let (_, h_out) = mb.emit_prim(r_h, PrimOp::ArrayPush, &[hps[0], hps[1]], arr_fact(), sp)?;
    mb.set_region_results(r_h, &[h_out])?;

    let (m_fid, r_m, mps) = mb.begin_function(f_main, &[ParamSpec::new(arr_fact())], true, sp)?;
    mb.set_entry(m_fid);
    let (_, c1) = mb.emit_const(r_m, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (_, c2) = mb.emit_const(r_m, ConstVal::Int(Int::from(2)), i64_fact(), sp)?;
    let (_, fresh) = mb.emit_prim(r_m, PrimOp::ArrayMake, &[c1], arr_fact(), sp)?;
    // Call 1: Unique fresh array!
    let (_, r_u) = mb.emit_apply(
        r_m,
        ApplyTarget::Direct(h_fid),
        &[fresh, c1],
        &[arr_fact()],
        sp,
    )?;
    // Call 2: Dynamic entry parameter!
    let (_, r_d) = mb.emit_apply(
        r_m,
        ApplyTarget::Direct(h_fid),
        &[mps[0], c2],
        &[arr_fact()],
        sp,
    )?;
    let (_, l1) = mb.emit_prim(r_m, PrimOp::ArrayLen, &[r_u[0]], i64_fact(), sp)?;
    let (_, l2) = mb.emit_prim(r_m, PrimOp::ArrayLen, &[r_d[0]], i64_fact(), sp)?;
    let (_, sum) = mb.emit_prim(r_m, PrimOp::Add, &[l1, l2], i64_fact(), sp)?;
    mb.set_region_results(r_m, &[sum])?;
    Ok((mb.finish(), it, h_fid, m_fid))
}

#[test]
fn specializes_mixed_unique_and_dynamic_callers_and_certifies() -> TestRes {
    let (m, it, h_fid, _) = build_mixed_caller_module()?;
    let base_rc = plan_module_rc(&m)?;
    let base_plan = plan_static_memory(&m, &base_rc)?;
    // Baseline monomorphic plan cannot prove push_helper's param Unique.
    assert_eq!(base_plan.stats.elided_cow_checks, 0);

    // Disabled config leaves module untouched.
    let dis = specialize_rc_ownership(&m, &it, &RcSpecConfig::disabled())?;
    assert_eq!(dis.stats.functions_specialized, 0);
    assert_eq!(dis.cert.clones.len(), 0);
    assert_eq!(
        verify_rc_spec_cert(&m, &dis.module, &it, &dis.cert)?.grade,
        Grade::Proved
    );

    // Enabled Release config specializes push_helper for the Unique site and gains CoW elision!
    let res = specialize_rc_ownership(&m, &it, &RcSpecConfig::default())?;
    assert_eq!(res.stats.functions_specialized, 1);
    assert_eq!(res.stats.call_sites_rewritten, 1);
    assert!(res.stats.elisions_gained >= 1);
    assert!(res.memory_plan.stats.elided_cow_checks >= 1);
    assert_eq!(res.cert.clones.len(), 1);
    assert_eq!(res.cert.clones[0].base_func, h_fid);
    assert_eq!(
        res.cert.cert_digest,
        compute_rc_spec_cert_digest(
            res.cert.before_digest,
            res.cert.after_digest,
            &res.cert.clones
        )
    );
    let audit = verify_rc_spec_cert(&m, &res.module, &it, &res.cert)?;
    assert_eq!(audit.grade, Grade::Proved);
    assert_eq!(audit.clones_verified, 1);
    assert!(audit.memory_report.elided_cow_checks_verified >= 1);
    Ok(())
}

#[test]
fn specializes_self_recursive_unique_builder_with_inductive_cert() -> TestRes {
    let mut it = Interner::new();
    let f_rec = it.intern("rec_build");
    let f_main = it.intern("main");
    let sp = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut mb = ModuleBuilder::new();

    // rec_build(arr, n): if n == 0 { arr } else { rec_build(arr.push(n), n - 1) }
    let (rfid, rr, rps) = mb.begin_function(
        f_rec,
        &[ParamSpec::new(arr_fact()), ParamSpec::new(i64_fact())],
        false,
        sp,
    )?;
    let (_, z) = mb.emit_const(rr, ConstVal::Int(Int::from(0)), i64_fact(), sp)?;
    let (_, one) = mb.emit_const(rr, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (_, is_z) = mb.emit_prim(rr, PrimOp::Eq, &[rps[1], z], bool_f, sp)?;
    let (b0, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(b0, &[rps[0]])?;
    let (b1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, pushed) = mb.emit_prim(b1, PrimOp::ArrayPush, &[rps[0], rps[1]], arr_fact(), sp)?;
    let (_, dec) = mb.emit_prim(b1, PrimOp::Sub, &[rps[1], one], i64_fact(), sp)?;
    let (_, rec_call) = mb.emit_apply(
        b1,
        ApplyTarget::Direct(rfid),
        &[pushed, dec],
        &[arr_fact()],
        sp,
    )?;
    mb.set_region_results(b1, &[rec_call[0]])?;
    let (_, g_out) = mb.emit_gamma(rr, is_z, &[], &[b0, b1], &[arr_fact()], sp)?;
    mb.set_region_results(rr, &[g_out[0]])?;

    let (mfid, rm, mps) = mb.begin_function(f_main, &[ParamSpec::new(arr_fact())], true, sp)?;
    mb.set_entry(mfid);
    let (_, n5) = mb.emit_const(rm, ConstVal::Int(Int::from(5)), i64_fact(), sp)?;
    let (_, fresh) = mb.emit_prim(rm, PrimOp::ArrayMake, &[n5], arr_fact(), sp)?;
    let (_, ru) = mb.emit_apply(
        rm,
        ApplyTarget::Direct(rfid),
        &[fresh, n5],
        &[arr_fact()],
        sp,
    )?;
    let (_, rd) = mb.emit_apply(
        rm,
        ApplyTarget::Direct(rfid),
        &[mps[0], n5],
        &[arr_fact()],
        sp,
    )?;
    let (_, l1) = mb.emit_prim(rm, PrimOp::ArrayLen, &[ru[0]], i64_fact(), sp)?;
    let (_, l2) = mb.emit_prim(rm, PrimOp::ArrayLen, &[rd[0]], i64_fact(), sp)?;
    let (_, sum) = mb.emit_prim(rm, PrimOp::Add, &[l1, l2], i64_fact(), sp)?;
    mb.set_region_results(rm, &[sum])?;
    let m = mb.finish();

    let res = specialize_rc_ownership(&m, &it, &RcSpecConfig::release())?;
    assert_eq!(res.stats.functions_specialized, 1);
    assert_eq!(res.stats.self_recursive_rewritten, 1);
    assert!(res.cert.clones[0].self_recursive_remapped);
    assert!(res.memory_plan.stats.elided_cow_checks >= 1);
    let audit = verify_rc_spec_cert(&m, &res.module, &it, &res.cert)?;
    assert_eq!(audit.grade, Grade::Proved);
    Ok(())
}

#[test]
fn respects_isolation_budgets_control_flow_cloning_and_par_exclusion() -> TestRes {
    let (mut m, it, h_fid, m_fid) = build_mixed_caller_module()?;

    // 1. @cryptosafe blocks specialization!
    m.cryptosafe_funcs.push(h_fid);
    let r_ct = specialize_rc_ownership(&m, &it, &RcSpecConfig::release())?;
    assert_eq!(r_ct.stats.functions_specialized, 0);
    assert_eq!(r_ct.stats.skipped_cryptosafe, 1);
    m.cryptosafe_funcs.clear();

    // 2. @memoized & tier_variants block specialization!
    m.memoized_funcs.push(h_fid);
    let r_memo = specialize_rc_ownership(&m, &it, &RcSpecConfig::release())?;
    assert_eq!(r_memo.stats.functions_specialized, 0);
    assert_eq!(r_memo.stats.skipped_memoized, 1);
    m.memoized_funcs.clear();

    m.cpu_tiers.push(CpuTierSpec {
        name: "baseline".to_owned(),
        arch: TargetArch::X86_64,
        req_mask: 0,
        vector_width_bits: 128,
        ct_dit_active: false,
    });
    m.tier_variants.push(TierVariantEntry {
        base_func: m_fid,
        tier_idx: 0,
        variant_func: h_fid,
    });
    let r_tier = specialize_rc_ownership(&m, &it, &RcSpecConfig::release())?;
    assert_eq!(r_tier.stats.functions_specialized, 0);
    assert_eq!(r_tier.stats.skipped_memoized, 1);
    m.tier_variants.clear();
    m.cpu_tiers.clear();

    // 3. Budget caps enforced cleanly.
    let tiny_cfg = RcSpecConfig {
        max_callee_nodes: 1,
        max_module_growth: Some(0),
        ..RcSpecConfig::release()
    };
    let r_bud = specialize_rc_ownership(&m, &it, &tiny_cfg)?;
    assert_eq!(r_bud.stats.functions_specialized, 0);
    assert_eq!(r_bud.stats.skipped_budget, 1);

    // 4. Complex control flow inside specialized callee (Theta + ElseHandle + Lambda + LoadParam)
    //    AND caller inside ParFork (must NOT specialize ParFork site!).
    let mut it2 = Interner::new();
    let f_rich = it2.intern("rich_helper");
    let f_main = it2.intern("rich_main");
    let oob = it2.intern("outOfBounds");
    let sp = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut mb = ModuleBuilder::new();
    let (rf, rr, rps) = mb.begin_function(
        f_rich,
        &[ParamSpec::new(arr_fact()), ParamSpec::new(i64_fact())],
        false,
        sp,
    )?;
    let (_, lp) = mb.emit_load_param(rr, 0, arr_fact(), sp)?;
    let (tb, tps) = mb.create_region(RegionKind::ThetaBody, &[ParamSpec::new(arr_fact())])?;
    let (_, cf) = mb.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)?;
    let (_, tp) = mb.emit_prim(tb, PrimOp::ArrayPush, &[tps[0], rps[1]], arr_fact(), sp)?;
    mb.set_region_results(tb, &[cf, tp])?;
    let (_, th_o) = mb.emit_theta(rr, tb, &[lp], &[arr_fact()], sp)?;
    let (eb, _) = mb.create_region(RegionKind::ElseBody, &[])?;
    mb.set_region_results(eb, &[th_o[0]])?;
    let (eh, _) = mb.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    let (_, emk) = mb.emit_prim(eh, PrimOp::ArrayMake, &[rps[1]], arr_fact(), sp)?;
    mb.set_region_results(eh, &[emk])?;
    let (ed, _) = mb.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    let (_, emk2) = mb.emit_prim(ed, PrimOp::ArrayMake, &[rps[1]], arr_fact(), sp)?;
    mb.set_region_results(ed, &[emk2])?;
    let (_, eo) = mb.emit_else_handle(
        rr,
        eb,
        &[ElseArm {
            atom: oob,
            handler: eh,
        }],
        Some(ed),
        &[],
        &[arr_fact()],
        sp,
    )?;
    let (lr, lps) = mb.create_region(RegionKind::Lambda, &[ParamSpec::new(i64_fact())])?;
    mb.set_region_results(lr, &[lps[0]])?;
    let lam_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, _lam) = mb.emit_lambda(rr, lr, 1, 1, &[], lam_f, sp)?;
    mb.set_region_results(rr, &[eo[0]])?;

    let (mf, rm, mps) = mb.begin_function(f_main, &[ParamSpec::new(arr_fact())], true, sp)?;
    mb.set_entry(mf);
    let (_, k) = mb.emit_const(rm, ConstVal::Int(Int::from(3)), i64_fact(), sp)?;
    let (_, fr) = mb.emit_prim(rm, PrimOp::ArrayMake, &[k], arr_fact(), sp)?;
    let (_, ru) = mb.emit_apply(rm, ApplyTarget::Direct(rf), &[fr, k], &[arr_fact()], sp)?;
    let (_, rd) = mb.emit_apply(rm, ApplyTarget::Direct(rf), &[mps[0], k], &[arr_fact()], sp)?;
    // Also call inside ParFork (must stay bound to base `rf`, never specialized).
    let (p0, _) = mb.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, pfr) = mb.emit_prim(p0, PrimOp::ArrayMake, &[k], arr_fact(), sp)?;
    let (_, pr) = mb.emit_apply(p0, ApplyTarget::Direct(rf), &[pfr, k], &[arr_fact()], sp)?;
    mb.set_region_results(p0, &[pr[0]])?;
    let (p1, _) = mb.create_region(RegionKind::ParForkBranch, &[])?;
    mb.set_region_results(p1, &[k])?;
    let (_, _pf) = mb.emit_par_fork(
        rm,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &[p0, p1],
            branch_quanta: vec![
                WorkQuantum::constant(100, 100, 0),
                WorkQuantum::constant(100, 100, 0),
            ],
            out_facts: &[arr_fact(), i64_fact()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    let (_, l1) = mb.emit_prim(rm, PrimOp::ArrayLen, &[ru[0]], i64_fact(), sp)?;
    let (_, l2) = mb.emit_prim(rm, PrimOp::ArrayLen, &[rd[0]], i64_fact(), sp)?;
    let (_, sum) = mb.emit_prim(rm, PrimOp::Add, &[l1, l2], i64_fact(), sp)?;
    mb.set_region_results(rm, &[sum])?;
    let m2 = mb.finish();

    let res2 = specialize_rc_ownership(&m2, &it2, &RcSpecConfig::release())?;
    assert_eq!(res2.stats.functions_specialized, 1);
    assert_eq!(
        verify_rc_spec_cert(&m2, &res2.module, &it2, &res2.cert)?.grade,
        Grade::Proved
    );
    Ok(())
}

#[test]
fn verifier_rejects_every_forged_rc_spec_certificate_fail_closed() -> TestRes {
    let (m, it, h_fid, m_fid) = build_mixed_caller_module()?;
    let res = specialize_rc_ownership(&m, &it, &RcSpecConfig::release())?;
    let spec_fid = res.cert.clones[0].spec_func;
    let bad_d = Digest::from_bytes([0x5A; Digest::LEN]);

    // 1. Tampered before / after / cert digests.
    let mut c1 = res.cert.clone();
    c1.before_digest = bad_d;
    assert!(matches!(
        verify_rc_spec_cert(&m, &res.module, &it, &c1),
        Err(RcSpecCertError::CertMismatch { .. })
    ));
    let mut c2 = res.cert.clone();
    c2.after_digest = bad_d;
    assert!(matches!(
        verify_rc_spec_cert(&m, &res.module, &it, &c2),
        Err(RcSpecCertError::CertMismatch { .. })
    ));
    let mut c3 = res.cert.clone();
    c3.cert_digest = bad_d;
    assert!(matches!(
        verify_rc_spec_cert(&m, &res.module, &it, &c3),
        Err(RcSpecCertError::CertMismatch { .. })
    ));

    // 2. Duplicate spec_func and aliasing spec_func == base_func.
    let dup_cert = build_rc_spec_cert(
        &m,
        &res.module,
        &it,
        vec![res.cert.clones[0].clone(), res.cert.clones[0].clone()],
    )?;
    assert!(matches!(
        verify_rc_spec_cert(&m, &res.module, &it, &dup_cert),
        Err(RcSpecCertError::InvalidCloneMeta { .. })
    ));
    let alias_cert = build_rc_spec_cert(
        &m,
        &res.module,
        &it,
        vec![RcSpecCloneEntry {
            base_func: h_fid,
            spec_func: h_fid,
            param_sig: vec![StaticCard::Unique, StaticCard::Scalar],
            self_recursive_remapped: false,
        }],
    )?;
    assert!(matches!(
        verify_rc_spec_cert(&m, &res.module, &it, &alias_cert),
        Err(RcSpecCertError::InvalidCloneMeta { .. })
    ));

    // 3. Exported spec_func rejected fail-closed.
    let mut exp_after = res.module.clone();
    if let Some(f) = exp_after.funcs.get_mut(spec_fid) {
        f.exported = true;
    }
    let exp_cert = build_rc_spec_cert(&m, &exp_after, &it, res.cert.clones.clone())?;
    assert!(matches!(
        verify_rc_spec_cert(&m, &exp_after, &it, &exp_cert),
        Err(RcSpecCertError::InvalidCloneMeta { .. })
    ));

    // 4. Isolation violation (@cryptosafe on spec_func).
    let mut ct_after = res.module.clone();
    ct_after.cryptosafe_funcs.push(spec_fid);
    let ct_cert = build_rc_spec_cert(&m, &ct_after, &it, res.cert.clones.clone())?;
    assert!(matches!(
        verify_rc_spec_cert(&m, &ct_after, &it, &ct_cert),
        Err(RcSpecCertError::IsolationViolation { .. })
    ));

    // 5. Mutated clone body (swapping ArrayPush -> ArrayMake) rejected by isomorphism checker!
    let mut bad_body = res.module.clone();
    let spec_body = bad_body.funcs.get(spec_fid).map(|f| f.body);
    if let Some(rid) = spec_body
        && let Some(nid) = bad_body
            .regions
            .get(rid)
            .and_then(|r| r.nodes.first().copied())
        && let Some(node) = bad_body.nodes.get_mut(nid)
    {
        node.kind = zed_zir::NodeKind::Prim(PrimOp::ArrayMake);
    }
    let bad_body_cert = build_rc_spec_cert(&m, &bad_body, &it, res.cert.clones.clone())?;
    assert!(matches!(
        verify_rc_spec_cert(&m, &bad_body, &it, &bad_body_cert),
        Err(RcSpecCertError::CloneBodyMismatch { .. })
    ));

    // 6. Unproved Unique param (rewiring Dynamic caller onto spec_fid!) rejected fail-closed!
    let mut bad_caller = res.module.clone();
    let main_body = bad_caller.funcs.get(m_fid).map(|f| f.body);
    if let Some(rid) = main_body {
        let nodes = bad_caller
            .regions
            .get(rid)
            .map(|r| r.nodes.clone())
            .unwrap_or_default();
        for nid in nodes {
            if let Some(n) = bad_caller.nodes.get_mut(nid)
                && n.kind
                    == (zed_zir::NodeKind::Apply {
                        target: ApplyTarget::Direct(h_fid),
                    })
            {
                n.kind = zed_zir::NodeKind::Apply {
                    target: ApplyTarget::Direct(spec_fid),
                };
            }
        }
    }
    let bad_caller_cert = build_rc_spec_cert(&m, &bad_caller, &it, res.cert.clones.clone())?;
    assert!(matches!(
        verify_rc_spec_cert(&m, &bad_caller, &it, &bad_caller_cert),
        Err(RcSpecCertError::UnprovedUniqueParam { .. })
    ));

    // 7. Mutating an original non-cloned function (`main`) is rejected fail-closed!
    let mut bad_main = res.module.clone();
    if let Some(mdef) = bad_main.funcs.get_mut(m_fid) {
        mdef.exported = false;
    }
    let bad_main_cert = build_rc_spec_cert(&m, &bad_main, &it, res.cert.clones.clone())?;
    assert!(matches!(
        verify_rc_spec_cert(&m, &bad_main, &it, &bad_main_cert),
        Err(RcSpecCertError::CloneBodyMismatch { .. })
    ));
    Ok(())
}
