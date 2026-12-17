//! Final branch-coverage closure tests for UMP-2 (`rc_specialize` + `rc_spec_check` + `rc_spec_iso`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::rc_specialize::{RcSpecConfig, specialize_rc_ownership};
use zed_span::Span;
use zed_verify::{Grade, RcSpecCertError, build_rc_spec_cert, verify_rc_spec_cert};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, ForkMode, IntInterval, JoinMode,
    ModuleBuilder, ParForkEmitSpec, ParamSpec, PrimOp, RegionKind, WorkQuantum, ZirType,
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

#[test]
fn covers_all_pruned_rollback_per_func_budget_drop_benefit_and_else_no_default_clone() -> TestRes {
    let sp = Span::synthetic();

    // 1. Sole candidate is unprofitable after Pass 1 (`keep_cands.is_empty()` rollback!).
    let mut it1 = Interner::new();
    let f_s = it1.intern("sink");
    let f_f = it1.intern("fwd");
    let f_m = it1.intern("m1");
    let mut mb1 = ModuleBuilder::new();
    let (sf, sr, sps) = mb1.begin_function(f_s, &[ParamSpec::new(arr_f())], true, sp)?;
    mb1.set_region_results(sr, &[sps[0]])?;
    let (ff, fr, fps) = mb1.begin_function(f_f, &[ParamSpec::new(arr_f())], false, sp)?;
    let (_, fo) = mb1.emit_apply(fr, ApplyTarget::Direct(sf), &[fps[0]], &[arr_f()], sp)?;
    mb1.set_region_results(fr, &[fo[0]])?;
    let (mf, rm, mps) = mb1.begin_function(f_m, &[ParamSpec::new(arr_f())], true, sp)?;
    mb1.set_entry(mf);
    let (_, k) = mb1.emit_const(rm, ConstVal::Int(Int::from(2)), i64_f(), sp)?;
    let (_, a) = mb1.emit_prim(rm, PrimOp::ArrayMake, &[k], arr_f(), sp)?;
    let (_, r1) = mb1.emit_apply(rm, ApplyTarget::Direct(ff), &[a], &[arr_f()], sp)?;
    let (_, r2) = mb1.emit_apply(rm, ApplyTarget::Direct(ff), &[mps[0]], &[arr_f()], sp)?;
    let (_, l1) = mb1.emit_prim(rm, PrimOp::ArrayLen, &[r1[0]], i64_f(), sp)?;
    let (_, l2) = mb1.emit_prim(rm, PrimOp::ArrayLen, &[r2[0]], i64_f(), sp)?;
    let (_, s) = mb1.emit_prim(rm, PrimOp::Add, &[l1, l2], i64_f(), sp)?;
    mb1.set_region_results(rm, &[s])?;
    let m1 = mb1.finish();
    let res1 = specialize_rc_ownership(&m1, &it1, &RcSpecConfig::release())?;
    assert_eq!(res1.stats.functions_specialized, 0);
    assert_eq!(res1.stats.rollbacks, 1);

    // 2. Two distinct Unique signatures on same callee + `max_clones_per_func = 1` +
    //    callee with `ElseHandle { default_arm: None }` + region-entry drop & node-post drop!
    let mut it2 = Interner::new();
    let f_two = it2.intern("two_arr");
    let f_drop_exit = it2.intern("drop_exit");
    let f_drop_post = it2.intern("drop_post");
    let f_m2 = it2.intern("m2");
    let oob = it2.intern("oob");
    let mut mb2 = ModuleBuilder::new();
    let (tf, tr, tps) = mb2.begin_function(
        f_two,
        &[
            ParamSpec::new(arr_f()),
            ParamSpec::new(arr_f()),
            ParamSpec::new(i64_f()),
        ],
        false,
        sp,
    )?;
    let (_, tp0) = mb2.emit_prim(tr, PrimOp::ArrayPush, &[tps[0], tps[2]], arr_f(), sp)?;
    let (eb, _) = mb2.create_region(RegionKind::ElseBody, &[])?;
    mb2.set_region_results(eb, &[tp0])?;
    let (eh, _) = mb2.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    let (_, em) = mb2.emit_prim(eh, PrimOp::ArrayMake, &[tps[2]], arr_f(), sp)?;
    mb2.set_region_results(eh, &[em])?;
    let (_, eo) = mb2.emit_else_handle(
        tr,
        eb,
        &[ElseArm {
            atom: oob,
            handler: eh,
        }],
        None,
        &[],
        &[arr_f()],
        sp,
    )?;
    let (_, tp1) = mb2.emit_prim(tr, PrimOp::ArrayPush, &[tps[1], tps[2]], arr_f(), sp)?;
    let (_, tc) = mb2.emit_prim(tr, PrimOp::ArrayConcat, &[eo[0], tp1], arr_f(), sp)?;
    mb2.set_region_results(tr, &[tc])?;

    // `drop_exit`: owned param returned in branch 0 (`Owned`!) and unused/dropped in branch 1 (`entry_ops` `Drop`!).
    let (df1, dr1, dps1) = mb2.begin_function(
        f_drop_exit,
        &[ParamSpec::new(arr_f()), ParamSpec::new(i64_f())],
        false,
        sp,
    )?;
    let (_, flg1) = mb2.emit_const(dr1, ConstVal::Bool(true), bool_f(), sp)?;
    let (d0, d0p) = mb2.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_f())])?;
    mb2.set_region_results(d0, &[d0p[0]])?;
    let (d1, _d1p) = mb2.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_f())])?;
    let (_, d1m) = mb2.emit_prim(d1, PrimOp::ArrayMake, &[dps1[1]], arr_f(), sp)?;
    mb2.set_region_results(d1, &[d1m])?;
    let (_, d1o) = mb2.emit_gamma(dr1, flg1, &[dps1[0]], &[d0, d1], &[arr_f()], sp)?;
    mb2.set_region_results(dr1, &[d1o[0]])?;

    // `drop_post`: owned param returned in branch 0 (`Owned`!) and read via `ArrayLen` + dropped in node `post` in branch 1!
    let (df2, dr2, dps2) = mb2.begin_function(
        f_drop_post,
        &[ParamSpec::new(arr_f()), ParamSpec::new(i64_f())],
        false,
        sp,
    )?;
    let (_, flg) = mb2.emit_const(dr2, ConstVal::Bool(true), bool_f(), sp)?;
    let (g0, g0p) = mb2.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_f())])?;
    let (_, g0l) = mb2.emit_prim(g0, PrimOp::ArrayLen, &[g0p[0]], i64_f(), sp)?;
    let (_, g0m) = mb2.emit_prim(g0, PrimOp::ArrayMake, &[g0l], arr_f(), sp)?;
    mb2.set_region_results(g0, &[g0m])?;
    let (g1, g1p) = mb2.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr_f())])?;
    mb2.set_region_results(g1, &[g1p[0]])?;
    let (_, go) = mb2.emit_gamma(dr2, flg, &[dps2[0]], &[g0, g1], &[arr_f()], sp)?;
    mb2.set_region_results(dr2, &[go[0]])?;

    let (mf2, rm2, mps2) = mb2.begin_function(f_m2, &[ParamSpec::new(arr_f())], true, sp)?;
    mb2.set_entry(mf2);
    let (_, k2) = mb2.emit_const(rm2, ConstVal::Int(Int::from(3)), i64_f(), sp)?;
    let (_, u1) = mb2.emit_prim(rm2, PrimOp::ArrayMake, &[k2], arr_f(), sp)?;
    let (_, u2) = mb2.emit_prim(rm2, PrimOp::ArrayMake, &[k2], arr_f(), sp)?;
    let (_, u3) = mb2.emit_prim(rm2, PrimOp::ArrayMake, &[k2], arr_f(), sp)?;
    let (_, u4) = mb2.emit_prim(rm2, PrimOp::ArrayMake, &[k2], arr_f(), sp)?;
    // Two distinct Unique signatures on `two_arr`: (Unique, Dynamic) and (Dynamic, Unique)!
    let (_, t1) = mb2.emit_apply(
        rm2,
        ApplyTarget::Direct(tf),
        &[u1, mps2[0], k2],
        &[arr_f()],
        sp,
    )?;
    let (_, t2) = mb2.emit_apply(
        rm2,
        ApplyTarget::Direct(tf),
        &[mps2[0], u2, k2],
        &[arr_f()],
        sp,
    )?;
    let (_, de1) = mb2.emit_apply(rm2, ApplyTarget::Direct(df1), &[u3, k2], &[arr_f()], sp)?;
    let (_, de2) = mb2.emit_apply(
        rm2,
        ApplyTarget::Direct(df1),
        &[mps2[0], k2],
        &[arr_f()],
        sp,
    )?;
    let (_, dp1) = mb2.emit_apply(rm2, ApplyTarget::Direct(df2), &[u4, k2], &[arr_f()], sp)?;
    let (_, dp2) = mb2.emit_apply(
        rm2,
        ApplyTarget::Direct(df2),
        &[mps2[0], k2],
        &[arr_f()],
        sp,
    )?;
    let (_, lt1) = mb2.emit_prim(rm2, PrimOp::ArrayLen, &[t1[0]], i64_f(), sp)?;
    let (_, lt2) = mb2.emit_prim(rm2, PrimOp::ArrayLen, &[t2[0]], i64_f(), sp)?;
    let (_, lde1) = mb2.emit_prim(rm2, PrimOp::ArrayLen, &[de1[0]], i64_f(), sp)?;
    let (_, lde2) = mb2.emit_prim(rm2, PrimOp::ArrayLen, &[de2[0]], i64_f(), sp)?;
    let (_, ldp1) = mb2.emit_prim(rm2, PrimOp::ArrayLen, &[dp1[0]], i64_f(), sp)?;
    let (_, ldp2) = mb2.emit_prim(rm2, PrimOp::ArrayLen, &[dp2[0]], i64_f(), sp)?;
    let (_, s0) = mb2.emit_prim(rm2, PrimOp::Add, &[lt1, lt2], i64_f(), sp)?;
    let (_, s1) = mb2.emit_prim(rm2, PrimOp::Add, &[lde1, lde2], i64_f(), sp)?;
    let (_, s2) = mb2.emit_prim(rm2, PrimOp::Add, &[ldp1, ldp2], i64_f(), sp)?;
    let (_, s3) = mb2.emit_prim(rm2, PrimOp::Add, &[s0, s1], i64_f(), sp)?;
    let (_, s4) = mb2.emit_prim(rm2, PrimOp::Add, &[s3, s2], i64_f(), sp)?;
    mb2.set_region_results(rm2, &[s4])?;
    let m2 = mb2.finish();

    let cfg = RcSpecConfig {
        max_clones_per_func: 1,
        ..RcSpecConfig::release()
    };
    let res2 = specialize_rc_ownership(&m2, &it2, &cfg)?;
    assert!(res2.stats.functions_specialized >= 1);
    assert!(res2.stats.skipped_budget >= 1);
    assert_eq!(
        verify_rc_spec_cert(&m2, &res2.module, &it2, &res2.cert)?.grade,
        Grade::Proved
    );
    Ok(())
}

#[test]
fn covers_iso_mismatches_in_par_else_atoms_default_presence_and_region_counts() -> TestRes {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let f_h = it.intern("h_else");
    let f_m = it.intern("m_else");
    let a1 = it.intern("a1");
    let a2 = it.intern("a2");
    let mut mb = ModuleBuilder::new();
    let (hf, hr, hps) = mb.begin_function(
        f_h,
        &[ParamSpec::new(arr_f()), ParamSpec::new(i64_f())],
        false,
        sp,
    )?;
    let (_, hp) = mb.emit_prim(hr, PrimOp::ArrayPush, &[hps[0], hps[1]], arr_f(), sp)?;
    let (eb, _) = mb.create_region(RegionKind::ElseBody, &[])?;
    mb.set_region_results(eb, &[hp])?;
    let (eh, _) = mb.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    let (_, em) = mb.emit_prim(eh, PrimOp::ArrayMake, &[hps[1]], arr_f(), sp)?;
    mb.set_region_results(eh, &[em])?;
    let (ed, _) = mb.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    let (_, em2) = mb.emit_prim(ed, PrimOp::ArrayMake, &[hps[1]], arr_f(), sp)?;
    mb.set_region_results(ed, &[em2])?;
    let (_, eo) = mb.emit_else_handle(
        hr,
        eb,
        &[ElseArm {
            atom: a1,
            handler: eh,
        }],
        Some(ed),
        &[],
        &[arr_f()],
        sp,
    )?;
    mb.set_region_results(hr, &[eo[0]])?;

    let (mf, rm, mps) = mb.begin_function(f_m, &[ParamSpec::new(arr_f())], true, sp)?;
    mb.set_entry(mf);
    let (_, k) = mb.emit_const(rm, ConstVal::Int(Int::from(3)), i64_f(), sp)?;
    let (_, fr) = mb.emit_prim(rm, PrimOp::ArrayMake, &[k], arr_f(), sp)?;
    let (_, r1) = mb.emit_apply(rm, ApplyTarget::Direct(hf), &[fr, k], &[arr_f()], sp)?;
    let (_, r2) = mb.emit_apply(rm, ApplyTarget::Direct(hf), &[mps[0], k], &[arr_f()], sp)?;
    // Add ParFork calling `hf` so we can test unauthorized rewire inside `in_par == true`!
    let (p0, _) = mb.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, pf_a) = mb.emit_prim(p0, PrimOp::ArrayMake, &[k], arr_f(), sp)?;
    let (_, pf_r) = mb.emit_apply(p0, ApplyTarget::Direct(hf), &[pf_a, k], &[arr_f()], sp)?;
    mb.set_region_results(p0, &[pf_r[0]])?;
    let (p1, _) = mb.create_region(RegionKind::ParForkBranch, &[])?;
    mb.set_region_results(p1, &[k])?;
    let (_, _) = mb.emit_par_fork(
        rm,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[],
            branches: &[p0, p1],
            branch_quanta: vec![
                WorkQuantum::constant(10, 10, 0),
                WorkQuantum::constant(10, 10, 0),
            ],
            out_facts: &[arr_f(), i64_f()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp,
    )?;
    let (_, l1) = mb.emit_prim(rm, PrimOp::ArrayLen, &[r1[0]], i64_f(), sp)?;
    let (_, l2) = mb.emit_prim(rm, PrimOp::ArrayLen, &[r2[0]], i64_f(), sp)?;
    let (_, s) = mb.emit_prim(rm, PrimOp::Add, &[l1, l2], i64_f(), sp)?;
    mb.set_region_results(rm, &[s])?;
    let m = mb.finish();

    let res = specialize_rc_ownership(&m, &it, &RcSpecConfig::release())?;
    let spec_fid = res.cert.clones[0].spec_func;
    let sbody = res.module.funcs.get(spec_fid).ok_or("missing spec")?.body;
    let else_nid = res.module.regions.get(sbody).ok_or("missing sbody")?.nodes[1];

    // 1. ElseHandle arm atom mismatch.
    let mut m_atom = res.module.clone();
    if let Some(zed_zir::NodeKind::ElseHandle { arms, .. }) =
        m_atom.nodes.get(else_nid).map(|n| n.kind)
    {
        m_atom.else_arm_pool[arms.start as usize].atom = a2;
    }
    let c_atom = build_rc_spec_cert(&m, &m_atom, &it, res.cert.clones.clone())?;
    assert!(matches!(
        verify_rc_spec_cert(&m, &m_atom, &it, &c_atom),
        Err(RcSpecCertError::CloneBodyMismatch { .. })
    ));

    // 2. ElseHandle default_arm presence mismatch (cleanly built without orphan regions!).
    let mut mb_nd = ModuleBuilder::new();
    let (_, hr_nd, hps_nd) = mb_nd.begin_function(
        f_h,
        &[ParamSpec::new(arr_f()), ParamSpec::new(i64_f())],
        false,
        sp,
    )?;
    let (_, hp_nd) = mb_nd.emit_prim(
        hr_nd,
        PrimOp::ArrayPush,
        &[hps_nd[0], hps_nd[1]],
        arr_f(),
        sp,
    )?;
    let (eb_nd, _) = mb_nd.create_region(RegionKind::ElseBody, &[])?;
    mb_nd.set_region_results(eb_nd, &[hp_nd])?;
    let (eh_nd, _) = mb_nd.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    let (_, em_nd) = mb_nd.emit_prim(eh_nd, PrimOp::ArrayMake, &[hps_nd[1]], arr_f(), sp)?;
    mb_nd.set_region_results(eh_nd, &[em_nd])?;
    let (_, eo_nd) = mb_nd.emit_else_handle(
        hr_nd,
        eb_nd,
        &[ElseArm {
            atom: a1,
            handler: eh_nd,
        }],
        None,
        &[],
        &[arr_f()],
        sp,
    )?;
    mb_nd.set_region_results(hr_nd, &[eo_nd[0]])?;
    let (mf_nd, rm_nd, mps_nd) = mb_nd.begin_function(f_m, &[ParamSpec::new(arr_f())], true, sp)?;
    mb_nd.set_entry(mf_nd);
    let (_, k_nd) = mb_nd.emit_const(rm_nd, ConstVal::Int(Int::from(3)), i64_f(), sp)?;
    let (_, l_nd) = mb_nd.emit_prim(rm_nd, PrimOp::ArrayLen, &[mps_nd[0]], i64_f(), sp)?;
    let (_, s_nd) = mb_nd.emit_prim(rm_nd, PrimOp::Add, &[k_nd, l_nd], i64_f(), sp)?;
    mb_nd.set_region_results(rm_nd, &[s_nd])?;
    let m_nd = mb_nd.finish();
    let c_def = build_rc_spec_cert(&m_nd, &res.module, &it, res.cert.clones.clone())?;
    assert!(matches!(
        verify_rc_spec_cert(&m_nd, &res.module, &it, &c_def),
        Err(RcSpecCertError::CloneBodyMismatch { .. })
    ));

    // 3. ElseHandle arm count mismatch (2 arms vs 1 arm, cleanly built without orphan regions!).
    let mut mb_2a = ModuleBuilder::new();
    let (_, hr_2a, hps_2a) = mb_2a.begin_function(
        f_h,
        &[ParamSpec::new(arr_f()), ParamSpec::new(i64_f())],
        false,
        sp,
    )?;
    let (_, hp_2a) = mb_2a.emit_prim(
        hr_2a,
        PrimOp::ArrayPush,
        &[hps_2a[0], hps_2a[1]],
        arr_f(),
        sp,
    )?;
    let (eb_2a, _) = mb_2a.create_region(RegionKind::ElseBody, &[])?;
    mb_2a.set_region_results(eb_2a, &[hp_2a])?;
    let (eh1_2a, _) = mb_2a.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    let (_, em1_2a) = mb_2a.emit_prim(eh1_2a, PrimOp::ArrayMake, &[hps_2a[1]], arr_f(), sp)?;
    mb_2a.set_region_results(eh1_2a, &[em1_2a])?;
    let (eh2_2a, _) = mb_2a.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(EdgeFact::unknown())],
    )?;
    let (_, em2_2a) = mb_2a.emit_prim(eh2_2a, PrimOp::ArrayMake, &[hps_2a[1]], arr_f(), sp)?;
    mb_2a.set_region_results(eh2_2a, &[em2_2a])?;
    let (_, eo_2a) = mb_2a.emit_else_handle(
        hr_2a,
        eb_2a,
        &[
            ElseArm {
                atom: a1,
                handler: eh1_2a,
            },
            ElseArm {
                atom: a2,
                handler: eh2_2a,
            },
        ],
        None,
        &[],
        &[arr_f()],
        sp,
    )?;
    mb_2a.set_region_results(hr_2a, &[eo_2a[0]])?;
    let (mf_2a, rm_2a, mps_2a) = mb_2a.begin_function(f_m, &[ParamSpec::new(arr_f())], true, sp)?;
    mb_2a.set_entry(mf_2a);
    let (_, k_2a) = mb_2a.emit_const(rm_2a, ConstVal::Int(Int::from(3)), i64_f(), sp)?;
    let (_, l_2a) = mb_2a.emit_prim(rm_2a, PrimOp::ArrayLen, &[mps_2a[0]], i64_f(), sp)?;
    let (_, s_2a) = mb_2a.emit_prim(rm_2a, PrimOp::Add, &[k_2a, l_2a], i64_f(), sp)?;
    mb_2a.set_region_results(rm_2a, &[s_2a])?;
    let m_2a = mb_2a.finish();
    let c_arms = build_rc_spec_cert(&m_2a, &res.module, &it, res.cert.clones.clone())?;
    assert!(matches!(
        verify_rc_spec_cert(&m_2a, &res.module, &it, &c_arms),
        Err(RcSpecCertError::CloneBodyMismatch { .. })
    ));

    // 4. Unauthorized rewire inside ParFork branch (`in_par == true`) rejected fail-closed!
    let mut m_par = res.module.clone();
    for nid in m_par
        .regions
        .get(p0)
        .map(|r| r.nodes.clone())
        .unwrap_or_default()
    {
        if let Some(n) = m_par.nodes.get_mut(nid)
            && n.kind
                == (zed_zir::NodeKind::Apply {
                    target: ApplyTarget::Direct(hf),
                })
        {
            n.kind = zed_zir::NodeKind::Apply {
                target: ApplyTarget::Direct(spec_fid),
            };
        }
    }
    let c_par = build_rc_spec_cert(&m, &m_par, &it, res.cert.clones.clone())?;
    assert!(matches!(
        verify_rc_spec_cert(&m, &m_par, &it, &c_par),
        Err(RcSpecCertError::CloneBodyMismatch { .. })
    ));

    // 5. Region node count mismatch in `before` vs `spec_fid` (cleanly built, 0 orphan regions).
    let mut mb_cnt = ModuleBuilder::new();
    let (_, hr_c, hps_c) = mb_cnt.begin_function(
        f_h,
        &[ParamSpec::new(arr_f()), ParamSpec::new(i64_f())],
        false,
        sp,
    )?;
    mb_cnt.set_region_results(hr_c, &[hps_c[0]])?;
    let (mf_c, rm_c, mps_c) = mb_cnt.begin_function(f_m, &[ParamSpec::new(arr_f())], true, sp)?;
    mb_cnt.set_entry(mf_c);
    let (_, l_c) = mb_cnt.emit_prim(rm_c, PrimOp::ArrayLen, &[mps_c[0]], i64_f(), sp)?;
    mb_cnt.set_region_results(rm_c, &[l_c])?;
    let m_cnt = mb_cnt.finish();
    let c_cnt = build_rc_spec_cert(&m_cnt, &res.module, &it, res.cert.clones.clone())?;
    assert!(matches!(
        verify_rc_spec_cert(&m_cnt, &res.module, &it, &c_cnt),
        Err(RcSpecCertError::CloneBodyMismatch { .. })
    ));

    // 6. Invalid before/after ZIR and @cryptosafe on `before` base_func fail closed.
    let mut bad_before = m.clone();
    bad_before.entry = Some(zed_zir::FuncId(99));
    assert!(matches!(
        build_rc_spec_cert(&bad_before, &res.module, &it, res.cert.clones.clone()),
        Err(RcSpecCertError::InvalidZir(_))
    ));
    assert!(matches!(
        verify_rc_spec_cert(&bad_before, &res.module, &it, &res.cert),
        Err(RcSpecCertError::InvalidZir(_))
    ));
    assert!(matches!(
        verify_rc_spec_cert(&m, &bad_before, &it, &res.cert),
        Err(RcSpecCertError::InvalidZir(_))
    ));
    let mut ct_before = m.clone();
    ct_before.cryptosafe_funcs.push(hf);
    let c_ctb = build_rc_spec_cert(&ct_before, &res.module, &it, res.cert.clones.clone())?;
    assert!(matches!(
        verify_rc_spec_cert(&ct_before, &res.module, &it, &c_ctb),
        Err(RcSpecCertError::IsolationViolation { .. })
    ));
    Ok(())
}
