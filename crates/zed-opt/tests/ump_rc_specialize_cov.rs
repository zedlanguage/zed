//! Targeted edge-case, error-path, and coverage-closure tests for UMP-2
//! (`zed_opt::rc_specialize` + `zed_verify::rc_spec_check` + `rc_spec_iso`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::rc_specialize::{RcSpecConfig, specialize_rc_ownership};
use zed_span::Span;
use zed_verify::{
    Grade, RcSpecCertError, RcSpecCloneEntry, build_rc_spec_cert, verify_rc_spec_cert,
};
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, CpuTierSpec, DomainSummary, EdgeFact, ForkMode, FuncDef,
    FuncId, IntInterval, IntrinsicId, IntrinsicTag, JoinMode, ModuleBuilder, ParForkEmitSpec,
    ParamSpec, PrimOp, Region, RegionKind, StaticCard, TargetArch, TierVariantEntry, WorkQuantum,
    ZirModule, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

fn i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(1000),
    )))
}

fn arr_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn build_two_caller_push_mod() -> Result<(ZirModule, Interner, FuncId, FuncId), Box<dyn Error>> {
    let mut it = Interner::new();
    let f_h = it.intern("h");
    let f_m = it.intern("m");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (hf, hr, hps) = mb.begin_function(
        f_h,
        &[ParamSpec::new(arr_f()), ParamSpec::new(i64_f())],
        false,
        sp,
    )?;
    let mut uf = arr_f();
    uf.alias = AliasClass::Unique;
    let (_, p) = mb.emit_prim(hr, PrimOp::ArrayPush, &[hps[0], hps[1]], uf, sp)?;
    mb.set_region_results(hr, &[p])?;

    let (mf, rm, mps) = mb.begin_function(f_m, &[ParamSpec::new(arr_f())], true, sp)?;
    mb.set_entry(mf);
    let (_, k) = mb.emit_const(rm, ConstVal::Int(Int::from(5)), i64_f(), sp)?;
    let (_, fr) = mb.emit_prim(rm, PrimOp::ArrayMake, &[k], arr_f(), sp)?;
    let (_, r1) = mb.emit_apply(rm, ApplyTarget::Direct(hf), &[fr, k], &[arr_f()], sp)?;
    let (_, r2) = mb.emit_apply(rm, ApplyTarget::Direct(hf), &[mps[0], k], &[arr_f()], sp)?;
    let (_, l1) = mb.emit_prim(rm, PrimOp::ArrayLen, &[r1[0]], i64_f(), sp)?;
    let (_, l2) = mb.emit_prim(rm, PrimOp::ArrayLen, &[r2[0]], i64_f(), sp)?;
    let (_, sum) = mb.emit_prim(rm, PrimOp::Add, &[l1, l2], i64_f(), sp)?;
    mb.set_region_results(rm, &[sum])?;
    Ok((mb.finish(), it, hf, mf))
}

#[test]
fn self_recursive_non_unique_retry_and_par_callee_rollback_and_config_modes() -> TestRes {
    let sp = Span::synthetic();
    let (m0, it0, _, _) = build_two_caller_push_mod()?;
    assert_eq!(RcSpecConfig::default(), RcSpecConfig::release());
    let dis = specialize_rc_ownership(&m0, &it0, &RcSpecConfig::disabled())?;
    assert_eq!(dis.stats.functions_specialized, 0);
    assert_eq!(
        verify_rc_spec_cert(&m0, &dis.module, &it0, &dis.cert)?.grade,
        Grade::Proved
    );

    // 1. Self-recursive callee that aliases `arr` before recursing: self-remap fails inductive
    //    check, automatic non-recursive retry succeeds with `self_recursive_remapped == false`!
    let mut it = Interner::new();
    let f_rec = it.intern("rec_alias");
    let f_main = it.intern("main_rec");
    let mut mb = ModuleBuilder::new();
    let (rf, rr, rps) = mb.begin_function(
        f_rec,
        &[ParamSpec::new(arr_f()), ParamSpec::new(i64_f())],
        false,
        sp,
    )?;
    let (_, z) = mb.emit_const(rr, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    let (_, cond) = mb.emit_prim(rr, PrimOp::Le, &[rps[1], z], bool_f(), sp)?;
    let (b0, b0p) = mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_f())])?;
    let (_, pushed) = mb.emit_prim(b0, PrimOp::ArrayPush, &[b0p[0], rps[1]], arr_f(), sp)?;
    mb.set_region_results(b0, &[pushed])?;
    let (b1, b1p) = mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_f())])?;
    let (_, one) = mb.emit_const(b1, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, dec) = mb.emit_prim(b1, PrimOp::Sub, &[rps[1], one], i64_f(), sp)?;
    // Use `b1p[0]` twice (so it gets Dup'd -> KnownShared/Dynamic at recursive call!).
    let (_, rcall) = mb.emit_apply(b1, ApplyTarget::Direct(rf), &[b1p[0], dec], &[arr_f()], sp)?;
    let (_, cat) = mb.emit_prim(b1, PrimOp::ArrayConcat, &[b1p[0], rcall[0]], arr_f(), sp)?;
    mb.set_region_results(b1, &[cat])?;
    let (_, g) = mb.emit_gamma(rr, cond, &[rps[0]], &[b1, b0], &[arr_f()], sp)?;
    mb.set_region_results(rr, &[g[0]])?;

    let (mf, rm, mps) = mb.begin_function(f_main, &[ParamSpec::new(arr_f())], true, sp)?;
    mb.set_entry(mf);
    let (_, k) = mb.emit_const(rm, ConstVal::Int(Int::from(2)), i64_f(), sp)?;
    let (_, fr) = mb.emit_prim(rm, PrimOp::ArrayMake, &[k], arr_f(), sp)?;
    let (_, r1) = mb.emit_apply(rm, ApplyTarget::Direct(rf), &[fr, k], &[arr_f()], sp)?;
    let (_, r2) = mb.emit_apply(rm, ApplyTarget::Direct(rf), &[mps[0], k], &[arr_f()], sp)?;
    let (_, l1) = mb.emit_prim(rm, PrimOp::ArrayLen, &[r1[0]], i64_f(), sp)?;
    let (_, l2) = mb.emit_prim(rm, PrimOp::ArrayLen, &[r2[0]], i64_f(), sp)?;
    let (_, s) = mb.emit_prim(rm, PrimOp::Add, &[l1, l2], i64_f(), sp)?;
    mb.set_region_results(rm, &[s])?;
    let m_rec = mb.finish();

    let res_rec = specialize_rc_ownership(&m_rec, &it, &RcSpecConfig::release())?;
    assert_eq!(res_rec.stats.functions_specialized, 1);
    assert!(!res_rec.cert.clones[0].self_recursive_remapped);
    assert_eq!(
        verify_rc_spec_cert(&m_rec, &res_rec.module, &it, &res_rec.cert)?.grade,
        Grade::Proved
    );

    // 2. Callee containing ParFork -> clone_node_rec returns None -> clean rollback!
    let mut it2 = Interner::new();
    let f_pf = it2.intern("pf_callee");
    let f_pm = it2.intern("pf_main");
    let mut mb2 = ModuleBuilder::new();
    let (pf_fid, pr, pps) = mb2.begin_function(
        f_pf,
        &[ParamSpec::new(arr_f()), ParamSpec::new(i64_f())],
        false,
        sp,
    )?;
    let (pb0, _) = mb2.create_region(RegionKind::ParForkBranch, &[])?;
    mb2.set_region_results(pb0, &[pps[1]])?;
    let (pb1, _) = mb2.create_region(RegionKind::ParForkBranch, &[])?;
    mb2.set_region_results(pb1, &[pps[1]])?;
    let (_, _) = mb2.emit_par_fork(
        pr,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &[pb0, pb1],
            branch_quanta: vec![
                WorkQuantum::constant(10, 10, 0),
                WorkQuantum::constant(10, 10, 0),
            ],
            out_facts: &[i64_f(), i64_f()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    let (_, pushed2) = mb2.emit_prim(pr, PrimOp::ArrayPush, &[pps[0], pps[1]], arr_f(), sp)?;
    mb2.set_region_results(pr, &[pushed2])?;
    let (pmf, pmr, pmps) = mb2.begin_function(f_pm, &[ParamSpec::new(arr_f())], true, sp)?;
    mb2.set_entry(pmf);
    let (_, k2) = mb2.emit_const(pmr, ConstVal::Int(Int::from(3)), i64_f(), sp)?;
    let (_, fr2) = mb2.emit_prim(pmr, PrimOp::ArrayMake, &[k2], arr_f(), sp)?;
    let (_, uo) = mb2.emit_apply(pmr, ApplyTarget::Direct(pf_fid), &[fr2, k2], &[arr_f()], sp)?;
    let (_, dyo) = mb2.emit_apply(
        pmr,
        ApplyTarget::Direct(pf_fid),
        &[pmps[0], k2],
        &[arr_f()],
        sp,
    )?;
    let (_, a1) = mb2.emit_prim(pmr, PrimOp::ArrayLen, &[uo[0]], i64_f(), sp)?;
    let (_, a2) = mb2.emit_prim(pmr, PrimOp::ArrayLen, &[dyo[0]], i64_f(), sp)?;
    let (_, asu) = mb2.emit_prim(pmr, PrimOp::Add, &[a1, a2], i64_f(), sp)?;
    mb2.set_region_results(pmr, &[asu])?;
    let m_pf = mb2.finish();

    let res_pf = specialize_rc_ownership(&m_pf, &it2, &RcSpecConfig::release())?;
    assert_eq!(res_pf.stats.functions_specialized, 0);
    assert_eq!(res_pf.stats.rollbacks, 1);
    Ok(())
}

#[test]
fn analyzes_borrowed_theta_outer_unprofitable_transitive_and_partial_prune() -> TestRes {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let f_sink = it.intern("sink_dyn");
    let f_fwd = it.intern("fwd_helper");
    let f_unprof = it.intern("unprof_id");
    let f_good = it.intern("good_push");
    let f_intr = it.intern("intr_fn");
    let f_main = it.intern("main_cov");
    let mut mb = ModuleBuilder::new();

    // `sink_dyn`: exported identity returning its array param (`Owned`), so `fwd_helper`'s param is
    // `Owned`, passes `callee_benefits` via transitive direct call, then gets rolled back in Pass 3!
    let (sf, sr, sps) = mb.begin_function(f_sink, &[ParamSpec::new(arr_f())], true, sp)?;
    mb.set_region_results(sr, &[sps[0]])?;

    let (ff, fr, fps) = mb.begin_function(
        f_fwd,
        &[ParamSpec::new(arr_f()), ParamSpec::new(arr_f())],
        false,
        sp,
    )?;
    let (_, fo) = mb.emit_apply(fr, ApplyTarget::Direct(sf), &[fps[0]], &[arr_f()], sp)?;
    let (_, fl2) = mb.emit_prim(fr, PrimOp::ArrayLen, &[fps[1]], i64_f(), sp)?;
    let (_, _fadd) = mb.emit_prim(fr, PrimOp::Add, &[fl2, fl2], i64_f(), sp)?;
    mb.set_region_results(fr, &[fo[0]])?;

    // `unprof_id`: has 1 const node (`ncount == 1`) and returns its owned param untouched ->
    // `callee_benefits_from_unique_param == false` (`skipped_unprofitable`).
    let (uf, ur, ups) = mb.begin_function(f_unprof, &[ParamSpec::new(arr_f())], false, sp)?;
    let (_, _dummy) = mb.emit_const(ur, ConstVal::Int(Int::from(0)), i64_f(), sp)?;
    mb.set_region_results(ur, &[ups[0]])?;

    // `good_push`: uses param in `Gamma` -> exercises `propagate_tracked` for Gamma + `RcOp::Drop`!
    let (gf, gr, gps) = mb.begin_function(
        f_good,
        &[ParamSpec::new(arr_f()), ParamSpec::new(i64_f())],
        false,
        sp,
    )?;
    let (_, cond) = mb.emit_const(gr, ConstVal::Bool(true), bool_f(), sp)?;
    let (gb0, gb0p) = mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_f())])?;
    let (_, gp0) = mb.emit_prim(gb0, PrimOp::ArrayPush, &[gb0p[0], gps[1]], arr_f(), sp)?;
    mb.set_region_results(gb0, &[gp0])?;
    let (gb1, gb1p) = mb.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_f())])?;
    let (_, gp1) = mb.emit_prim(gb1, PrimOp::ArrayPush, &[gb1p[0], gps[1]], arr_f(), sp)?;
    mb.set_region_results(gb1, &[gp1])?;
    let (_, gres) = mb.emit_gamma(gr, cond, &[gps[0]], &[gb0, gb1], &[arr_f()], sp)?;
    mb.set_region_results(gr, &[gres[0]])?;

    // `intr_fn`: marked intrinsic to cover intrinsic isolation in `build_forbidden_mask`.
    let (inf, inr, inps) = mb.begin_function(f_intr, &[ParamSpec::new(arr_f())], false, sp)?;
    let (_, iv) = mb.emit_const(inr, ConstVal::Int(Int::from(1)), i64_f(), sp)?;
    let (_, inp) = mb.emit_prim(inr, PrimOp::ArrayPush, &[inps[0], iv], arr_f(), sp)?;
    mb.set_region_results(inr, &[inp])?;

    let (mf, rm, mps) = mb.begin_function(f_main, &[ParamSpec::new(arr_f())], true, sp)?;
    mb.set_entry(mf);
    let (_, k) = mb.emit_const(rm, ConstVal::Int(Int::from(4)), i64_f(), sp)?;
    let (_, a1) = mb.emit_prim(rm, PrimOp::ArrayMake, &[k], arr_f(), sp)?;
    let (_, a2) = mb.emit_prim(rm, PrimOp::ArrayMake, &[k], arr_f(), sp)?;
    let (_, a3) = mb.emit_prim(rm, PrimOp::ArrayMake, &[k], arr_f(), sp)?;
    let (_, a4) = mb.emit_prim(rm, PrimOp::ArrayMake, &[k], arr_f(), sp)?;
    let (_, a5) = mb.emit_prim(rm, PrimOp::ArrayMake, &[k], arr_f(), sp)?;
    // Mixed Unique + Dynamic calls for `fwd_helper`, `unprof_id`, `good_push`, `intr_fn`.
    let (_, f1) = mb.emit_apply(rm, ApplyTarget::Direct(ff), &[a1, mps[0]], &[arr_f()], sp)?;
    let (_, f2) = mb.emit_apply(
        rm,
        ApplyTarget::Direct(ff),
        &[mps[0], mps[0]],
        &[arr_f()],
        sp,
    )?;
    let (_, u1) = mb.emit_apply(rm, ApplyTarget::Direct(uf), &[a2], &[arr_f()], sp)?;
    let (_, u2) = mb.emit_apply(rm, ApplyTarget::Direct(uf), &[mps[0]], &[arr_f()], sp)?;
    let (_, g1) = mb.emit_apply(rm, ApplyTarget::Direct(gf), &[a3, k], &[arr_f()], sp)?;
    let (_, g2) = mb.emit_apply(rm, ApplyTarget::Direct(gf), &[mps[0], k], &[arr_f()], sp)?;
    let (_, _in1) = mb.emit_apply(rm, ApplyTarget::Direct(inf), &[a4], &[arr_f()], sp)?;
    let (_, _in2) = mb.emit_apply(rm, ApplyTarget::Direct(inf), &[mps[0]], &[arr_f()], sp)?;
    // Theta calling `good_push` with outer-region `a5` (exercises `outer_in_theta`!) + Dup inside Gamma!
    let (tb, tps) = mb.create_region(RegionKind::ThetaBody, &[ParamSpec::new(i64_f())])?;
    let (_, cf) = mb.emit_const(tb, ConstVal::Bool(false), bool_f(), sp)?;
    let (_, _tg) = mb.emit_apply(tb, ApplyTarget::Direct(gf), &[a5, tps[0]], &[arr_f()], sp)?;
    mb.set_region_results(tb, &[cf, tps[0]])?;
    let (_, _) = mb.emit_theta(rm, tb, &[k], &[i64_f()], sp)?;
    // Gamma with local Dup inside branch (exercises `rollback_taint`!).
    let (_, ctrue) = mb.emit_const(rm, ConstVal::Bool(true), bool_f(), sp)?;
    let (rb0, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ga) = mb.emit_prim(rb0, PrimOp::ArrayMake, &[k], arr_f(), sp)?;
    let (_, gcat) = mb.emit_prim(rb0, PrimOp::ArrayConcat, &[ga, ga], arr_f(), sp)?;
    let (_, glen0) = mb.emit_prim(rb0, PrimOp::ArrayLen, &[gcat], i64_f(), sp)?;
    mb.set_region_results(rb0, &[glen0])?;
    let (rb1, _) = mb.create_region(RegionKind::GammaBranch, &[])?;
    mb.set_region_results(rb1, &[k])?;
    let (_, _) = mb.emit_gamma(rm, ctrue, &[], &[rb0, rb1], &[i64_f()], sp)?;
    let (_, lu1) = mb.emit_prim(rm, PrimOp::ArrayLen, &[u1[0]], i64_f(), sp)?;
    let (_, lu2) = mb.emit_prim(rm, PrimOp::ArrayLen, &[u2[0]], i64_f(), sp)?;
    let (_, lg1) = mb.emit_prim(rm, PrimOp::ArrayLen, &[g1[0]], i64_f(), sp)?;
    let (_, lg2) = mb.emit_prim(rm, PrimOp::ArrayLen, &[g2[0]], i64_f(), sp)?;
    let (_, lf1) = mb.emit_prim(rm, PrimOp::ArrayLen, &[f1[0]], i64_f(), sp)?;
    let (_, lf2) = mb.emit_prim(rm, PrimOp::ArrayLen, &[f2[0]], i64_f(), sp)?;
    let (_, s0) = mb.emit_prim(rm, PrimOp::Add, &[lf1, lf2], i64_f(), sp)?;
    let (_, s1) = mb.emit_prim(rm, PrimOp::Add, &[lu1, lu2], i64_f(), sp)?;
    let (_, s2) = mb.emit_prim(rm, PrimOp::Add, &[lg1, lg2], i64_f(), sp)?;
    let (_, s3) = mb.emit_prim(rm, PrimOp::Add, &[s0, s1], i64_f(), sp)?;
    let (_, s4) = mb.emit_prim(rm, PrimOp::Add, &[s3, s2], i64_f(), sp)?;
    mb.set_region_results(rm, &[s4])?;
    let mut m = mb.finish();
    m.intrinsics.push(IntrinsicTag {
        func: inf,
        id: IntrinsicId::BitPopcount,
    });

    let res = specialize_rc_ownership(&m, &it, &RcSpecConfig::release())?;
    assert_eq!(res.stats.functions_specialized, 1);
    assert!(res.stats.skipped_unprofitable >= 1);
    assert!(res.stats.skipped_memoized >= 1);
    assert!(res.stats.rollbacks >= 1);
    assert_eq!(
        verify_rc_spec_cert(&m, &res.module, &it, &res.cert)?.grade,
        Grade::Proved
    );
    Ok(())
}

#[test]
fn verifier_and_iso_checker_cover_every_node_kind_and_mismatch_error() -> TestRes {
    let sp = Span::synthetic();
    let (m, it, hf, mf) = build_two_caller_push_mod()?;
    let res = specialize_rc_ownership(&m, &it, &RcSpecConfig::release())?;
    let spec_fid = res.cert.clones[0].spec_func;

    // 1. Entry mismatch, out-of-bounds base_func / spec_func, duplicate spec_func, memo/tier/intrinsic.
    let mut m_ent = res.module.clone();
    m_ent.entry = None;
    let c_ent = build_rc_spec_cert(&m, &m_ent, &it, res.cert.clones.clone())?;
    assert!(matches!(
        verify_rc_spec_cert(&m, &m_ent, &it, &c_ent),
        Err(RcSpecCertError::InvalidCloneMeta { .. })
    ));

    let c_oob_b = build_rc_spec_cert(
        &m,
        &res.module,
        &it,
        vec![RcSpecCloneEntry {
            base_func: FuncId(99),
            spec_func: spec_fid,
            param_sig: vec![StaticCard::Unique, StaticCard::Scalar],
            self_recursive_remapped: false,
        }],
    )?;
    assert!(matches!(
        verify_rc_spec_cert(&m, &res.module, &it, &c_oob_b),
        Err(RcSpecCertError::InvalidCloneMeta { .. })
    ));

    let c_oob_s = build_rc_spec_cert(
        &m,
        &res.module,
        &it,
        vec![RcSpecCloneEntry {
            base_func: hf,
            spec_func: FuncId(99),
            param_sig: vec![StaticCard::Unique, StaticCard::Scalar],
            self_recursive_remapped: false,
        }],
    )?;
    assert!(matches!(
        verify_rc_spec_cert(&m, &res.module, &it, &c_oob_s),
        Err(RcSpecCertError::InvalidCloneMeta { .. })
    ));

    // Duplicate spec_func with matching total func count so we pass the len check!
    let mut m_dup = res.module.clone();
    let empty_r = m_dup.regions.push(Region {
        kind: RegionKind::Function,
        params: Vec::new(),
        nodes: Vec::new(),
        results: Vec::new(),
    });
    let h_name = m.funcs.get(hf).map(|f| f.name).ok_or("missing hf")?;
    m_dup.funcs.push(FuncDef {
        name: h_name,
        body: empty_r,
        exported: false,
        span: sp,
    });
    let c_dup = build_rc_spec_cert(
        &m,
        &m_dup,
        &it,
        vec![res.cert.clones[0].clone(), res.cert.clones[0].clone()],
    )?;
    assert!(matches!(
        verify_rc_spec_cert(&m, &m_dup, &it, &c_dup),
        Err(RcSpecCertError::InvalidCloneMeta { .. })
    ));

    // Memoized, tier_variant, and intrinsic isolation errors on `after`.
    let mut m_memo = res.module.clone();
    m_memo.memoized_funcs.push(spec_fid);
    let c_memo = build_rc_spec_cert(&m, &m_memo, &it, res.cert.clones.clone())?;
    assert!(matches!(
        verify_rc_spec_cert(&m, &m_memo, &it, &c_memo),
        Err(RcSpecCertError::IsolationViolation { .. })
    ));

    let mut m_tier = res.module.clone();
    m_tier.cpu_tiers.push(CpuTierSpec {
        name: "v1".to_owned(),
        arch: TargetArch::X86_64,
        req_mask: 0,
        vector_width_bits: 128,
        ct_dit_active: false,
    });
    m_tier.tier_variants.push(TierVariantEntry {
        base_func: mf,
        tier_idx: 0,
        variant_func: spec_fid,
    });
    let c_tier = build_rc_spec_cert(&m, &m_tier, &it, res.cert.clones.clone())?;
    assert!(matches!(
        verify_rc_spec_cert(&m, &m_tier, &it, &c_tier),
        Err(RcSpecCertError::IsolationViolation { .. })
    ));

    let mut m_intr = res.module.clone();
    m_intr.intrinsics.push(IntrinsicTag {
        func: spec_fid,
        id: IntrinsicId::BitPopcount,
    });
    let c_intr = build_rc_spec_cert(&m, &m_intr, &it, res.cert.clones.clone())?;
    assert!(matches!(
        verify_rc_spec_cert(&m, &m_intr, &it, &c_intr),
        Err(RcSpecCertError::IsolationViolation { .. })
    ));

    // 2. Structural iso mismatches on `spec_fid`: result wiring & swapped node inputs.
    let mut m_res = res.module.clone();
    let sbody = m_res.funcs.get(spec_fid).ok_or("missing spec")?.body;
    let p0 = m_res.regions.get(sbody).ok_or("missing reg")?.params[0];
    if let Some(r) = m_res.regions.get_mut(sbody) {
        r.results[0] = p0;
    }
    let c_res = build_rc_spec_cert(&m, &m_res, &it, res.cert.clones.clone())?;
    assert!(matches!(
        verify_rc_spec_cert(&m, &m_res, &it, &c_res),
        Err(RcSpecCertError::CloneBodyMismatch { .. })
    ));

    let mut m_in = res.module.clone();
    let sb_in = m_in.funcs.get(spec_fid).ok_or("missing spec")?.body;
    let nid0 = m_in.regions.get(sb_in).ok_or("missing reg")?.nodes[0];
    let in_span = m_in.nodes.get(nid0).ok_or("missing node")?.inputs;
    m_in.value_pool
        .swap(in_span.start as usize, (in_span.start + 1) as usize);
    let c_in = build_rc_spec_cert(&m, &m_in, &it, res.cert.clones.clone())?;
    assert!(matches!(
        verify_rc_spec_cert(&m, &m_in, &it, &c_in),
        Err(RcSpecCertError::CloneBodyMismatch { .. })
    ));
    Ok(())
}
