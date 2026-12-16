//! Wave O30 end-to-end integration tests for called-function LICM seeding,
//! `HoistCert` verification, 4-way differential parity, and per-function
//! `@cryptosafe` `FixFusion` protection with 6-table compaction.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/helpers.rs"]
mod opt_helpers;

use std::error::Error;

use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, compile_source_with_mode,
    middle_end::{MiddleEndLevel, unsupported_table},
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::hoist::{
    HoistDirective, HoistKind, HoistPlan, build_hoist_cert, hoist_invariant_subgraphs,
};
use zed_opt::{LawConfig, PipelineOptConfig, optimize_laws, optimize_module};
use zed_span::Span;
use zed_stage::reactive::{
    ChangeStratum, ReactiveAction, ReactivityProfile, WaveRootSpec, plan_reactivity,
};
use zed_verify::{
    AlgebraLawId, CombinedReplayContext, Grade, StepJustification, verify_combined_cert,
    verify_hoist_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, CpuTierSpec, DdgEdgeRank, EdgeFact, FuncId, IntrinsicId, IntrinsicTag,
    ModuleBuilder, NodeId, NodeKind, ParamSpec, PrimOp, RegionId, RegionKind, TargetArch,
    TierVariantEntry, ValueDdgRank, ValueId, VersionRank, ZirModule, ZirType, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

struct CalledLoopFixture {
    module: ZirModule,
    interner: Interner,
    callee_param_k: ValueId,
    n_inv: NodeId,
    n_theta: NodeId,
    f_callee: FuncId,
}

fn build_called_function_with_theta(cryptosafe: bool) -> Result<CalledLoopFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let pi = ParamSpec::typed(None, ZirType::Int);

    // Callee: `helper(n, k)` runs a Theta loop that computes `inv = k * k` inside the loop.
    let (f_callee, r_c, p_c) = b.begin_function(
        interner.intern("helper"),
        &[pi.clone(), pi.clone()],
        false,
        sp,
    )?;
    if cryptosafe {
        b.record_cryptosafe(f_callee);
    }
    let (_, c0) = b.emit_const(r_c, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
    let (r_th, tp) =
        b.create_region(RegionKind::ThetaBody, &[pi.clone(), pi.clone(), pi.clone()])?;
    let (_, tc1) = b.emit_const(r_th, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    let (_, tc0) = b.emit_const(r_th, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;
    let (n_inv, v_inv) = b.emit_prim(r_th, PrimOp::Mul, &[tp[2], tp[2]], fi.clone(), sp)?;
    let (_, v_acc) = b.emit_prim(r_th, PrimOp::Add, &[tp[1], v_inv], fi.clone(), sp)?;
    let (_, v_i) = b.emit_prim(r_th, PrimOp::Sub, &[tp[0], tc1], fi.clone(), sp)?;
    let (_, v_cont) = b.emit_prim(r_th, PrimOp::Gt, &[v_i, tc0], fb, sp)?;
    b.set_region_results(r_th, &[v_cont, v_i, v_acc, tp[2]])?;
    let (n_theta, t_outs) = b.emit_theta(
        r_c,
        r_th,
        &[p_c[0], c0, p_c[1]],
        &[fi.clone(), fi.clone(), fi.clone()],
        sp,
    )?;
    b.set_region_results(r_c, &[t_outs[1]])?;

    // Entry `main(x)` calls `helper(x, x)`.
    let (f_main, r_m, p_m) = b.begin_function(interner.intern("main"), &[pi], true, sp)?;
    b.set_entry(f_main);
    let (_, call_outs) = b.emit_apply(
        r_m,
        ApplyTarget::Direct(f_callee),
        &[p_m[0], p_m[0]],
        &[fi],
        sp,
    )?;
    b.set_region_results(r_m, &[call_outs[0]])?;

    let module = b.finish();
    validate_module(&module)?;
    Ok(CalledLoopFixture {
        module,
        interner,
        callee_param_k: p_c[1],
        n_inv,
        n_theta,
        f_callee,
    })
}

#[test]
fn wave_o30_called_function_theta_invariant_hoists_and_verifies_hoist_cert() -> TestRes {
    let fx = build_called_function_with_theta(false)?;
    let mut spec = WaveRootSpec::default();
    spec.loop_min_trips.insert(fx.n_theta, 8);
    let plan = plan_reactivity(&fx.module, &spec, &ReactivityProfile::balanced())?;

    // Non-reactive called-function param is seeded at LoopInvariant(0), never WaveReactive(0).
    assert_eq!(
        plan.stratum_of(fx.n_inv),
        Some(ChangeStratum::LoopInvariant(0))
    );
    assert_eq!(
        plan.action_of(fx.n_inv),
        Some(ReactiveAction::HoistLoopInvariant {
            target_depth: 0,
            lazy_guarded: false,
        })
    );

    let mut hplan = HoistPlan::default();
    hplan.directives.push(HoistDirective {
        node: fx.n_inv,
        kind: HoistKind::LoopInvariant {
            target_depth: 0,
            lazy_guarded: false,
        },
    });
    hplan.known_non_zero_trip_loops.insert(fx.n_theta);

    let outcome = hoist_invariant_subgraphs(&fx.module, &hplan)?;
    assert_eq!(outcome.report.hoisted_loop_invariant, 1);
    assert_eq!(outcome.report.refused_unsafe_count, 0);

    // Certify and independently verify HoistCert in tiny-TCB zed-verify!
    let cert = build_hoist_cert(&fx.module, &outcome, &hplan, &fx.interner)?;
    let audit = verify_hoist_cert(&fx.module, &outcome.module, &cert, &fx.interner)?;
    assert_eq!(audit.grade, Grade::Proved);
    assert_eq!(audit.steps_verified, 1);

    // Negative controls: reactive wave root, @cryptosafe, and #secret params MUST NOT hoist.
    let mut wave_spec = spec.clone();
    wave_spec.wave_values.insert(fx.callee_param_k);
    let wave_plan = plan_reactivity(&fx.module, &wave_spec, &ReactivityProfile::balanced())?;
    assert_eq!(
        wave_plan.stratum_of(fx.n_inv),
        Some(ChangeStratum::WaveReactive(0))
    );
    assert_eq!(
        wave_plan.action_of(fx.n_inv),
        Some(ReactiveAction::InlineRecompute)
    );

    let mut sec_spec = spec.clone();
    sec_spec.secret_values.insert(fx.callee_param_k);
    let sec_plan = plan_reactivity(&fx.module, &sec_spec, &ReactivityProfile::balanced())?;
    assert_eq!(
        sec_plan.stratum_of(fx.n_inv),
        Some(ChangeStratum::HotTransient)
    );
    assert_eq!(
        sec_plan.action_of(fx.n_inv),
        Some(ReactiveAction::InlineRecompute)
    );

    let fx_cs = build_called_function_with_theta(true)?;
    let cs_plan = plan_reactivity(
        &fx_cs.module,
        &WaveRootSpec::default(),
        &ReactivityProfile::balanced(),
    )?;
    assert_eq!(
        cs_plan.stratum_of(fx_cs.n_inv),
        Some(ChangeStratum::HotTransient)
    );
    assert_eq!(
        cs_plan.action_of(fx_cs.n_inv),
        Some(ReactiveAction::InlineRecompute)
    );
    let _ = fx.f_callee;
    Ok(())
}

#[test]
fn wave_o30_called_function_licm_4way_differential_parity() -> TestRes {
    let src = r#"
helper(n: int, k: int) -> int {
  loop i {
    initial .acc = 0;
    while i < n;
    inv = k * k + 17;
    acc' = acc + inv + i;
  }.acc
}

main() -> int = helper(12, 5);
"#;
    let compiled = compile_source_with_mode(
        "wave_o30_licm.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    assert!(!compiled.diagnostics.has_errors());
    let me = compiled.middle_end.ok_or("missing middle_end report")?;
    assert!(me.applied && me.skipped.is_none());

    let diff = verify_differential_with_mode(
        "wave_o30_licm.zed",
        src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    // 12 * (25 + 17) + (0 + 1 + ... + 11) = 12 * 42 + 66 = 504 + 66 = 570
    assert_eq!(diff.kernel_canonical, "int:570");
    assert_eq!(diff.jit_pre_pe_canonical, "int:570");
    assert_eq!(diff.jit_post_pe_canonical, "int:570");
    assert_eq!(diff.aot_canonical, "int:570");
    assert!(diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

fn emit_lockstep_theta_pair(
    b: &mut ModuleBuilder,
    r_fn: RegionId,
    seed: ValueId,
    sp: Span,
) -> Result<(), Box<dyn Error>> {
    let fi = EdgeFact::typed(ZirType::Int);
    let fb = EdgeFact::typed(ZirType::Bool);
    let pi = ParamSpec::typed(None, ZirType::Int);
    let (_, c0) = b.emit_const(r_fn, ConstVal::Int(Int::from(0)), fi.clone(), sp)?;

    let (tb1, p1) = b.create_region(RegionKind::ThetaBody, &[pi.clone(), pi.clone()])?;
    let (_, one1) = b.emit_const(tb1, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    let (_, ten1) = b.emit_const(tb1, ConstVal::Int(Int::from(10)), fi.clone(), sp)?;
    let (_, step1) = b.emit_const(tb1, ConstVal::Int(Int::from(2)), fi.clone(), sp)?;
    let (_, i1) = b.emit_prim(tb1, PrimOp::Add, &[p1[0], one1], fi.clone(), sp)?;
    let (_, a1) = b.emit_prim(tb1, PrimOp::Add, &[p1[1], step1], fi.clone(), sp)?;
    let (_, k1) = b.emit_prim(tb1, PrimOp::Lt, &[i1, ten1], fb.clone(), sp)?;
    b.set_region_results(tb1, &[k1, i1, a1])?;
    let (_, o1) = b.emit_theta(r_fn, tb1, &[c0, seed], &[fi.clone(), fi.clone()], sp)?;

    let (tb2, p2) = b.create_region(RegionKind::ThetaBody, &[pi.clone(), pi])?;
    let (_, one2) = b.emit_const(tb2, ConstVal::Int(Int::from(1)), fi.clone(), sp)?;
    let (_, ten2) = b.emit_const(tb2, ConstVal::Int(Int::from(10)), fi.clone(), sp)?;
    let (_, step2) = b.emit_const(tb2, ConstVal::Int(Int::from(3)), fi.clone(), sp)?;
    let (_, i2) = b.emit_prim(tb2, PrimOp::Add, &[p2[0], one2], fi.clone(), sp)?;
    let (_, a2) = b.emit_prim(tb2, PrimOp::Add, &[p2[1], step2], fi.clone(), sp)?;
    let (_, k2) = b.emit_prim(tb2, PrimOp::Lt, &[i2, ten2], fb, sp)?;
    b.set_region_results(tb2, &[k2, i2, a2])?;
    let (_, o2) = b.emit_theta(r_fn, tb2, &[c0, seed], &[fi.clone(), fi.clone()], sp)?;

    let (_, sum) = b.emit_prim(r_fn, PrimOp::Add, &[o1[1], o2[1]], fi, sp)?;
    b.set_region_results(r_fn, &[sum])?;
    Ok(())
}

fn count_thetas(m: &ZirModule, fid: FuncId) -> usize {
    let Some(f) = m.funcs.get(fid) else { return 0 };
    let mut stack = vec![f.body];
    let mut count = 0usize;
    while let Some(rid) = stack.pop() {
        let Some(r) = m.regions.get(rid) else {
            continue;
        };
        for &nid in &r.nodes {
            let Some(n) = m.nodes.get(nid) else { continue };
            match n.kind {
                NodeKind::Theta { body } => {
                    count += 1;
                    stack.push(body);
                }
                NodeKind::Gamma { branches } => {
                    for &br in m.gamma_branches(branches).unwrap_or(&[]) {
                        stack.push(br);
                    }
                }
                _ => {}
            }
        }
    }
    count
}

#[test]
fn wave_o30_fix_fusion_skips_cryptosafe_fuses_public_and_compacts_6_tables() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let pi = ParamSpec::typed(None, ZirType::Int);

    let (f_sec, r_sec, p_sec) = b.begin_function(
        interner.intern("secret_loops"),
        std::slice::from_ref(&pi),
        true,
        sp,
    )?;
    emit_lockstep_theta_pair(&mut b, r_sec, p_sec[0], sp)?;

    let (f_pub, r_pub, p_pub) = b.begin_function(interner.intern("pub_loops"), &[pi], true, sp)?;
    b.set_entry(f_pub);
    emit_lockstep_theta_pair(&mut b, r_pub, p_pub[0], sp)?;

    b.record_cryptosafe(f_sec);
    let mut m = b.finish();
    m.intrinsics.push(IntrinsicTag {
        func: f_pub,
        id: IntrinsicId::BitPopcount,
    });
    m.cpu_tiers.push(CpuTierSpec::baseline(TargetArch::X86_64));
    m.tier_variants.push(TierVariantEntry {
        base_func: f_pub,
        tier_idx: 0,
        variant_func: f_pub,
    });
    m.ddg_ranks.push(ValueDdgRank::new(
        p_pub[0],
        None,
        DdgEdgeRank::Tier1Static,
        VersionRank::new(0, 1),
    ));
    validate_module(&m)?;

    assert_eq!(unsupported_table(&m), None);
    assert_eq!(count_thetas(&m, f_sec), 2);
    assert_eq!(count_thetas(&m, f_pub), 2);

    // 1. Direct FixFusion pass: fuses public sibling (2 -> 1 Theta), leaves @cryptosafe untouched (2 Thetas),
    //    and compacts all 6 side tables cleanly under verify_law_cert.
    let mut cfg = LawConfig::release();
    cfg.enabled_mask = 1u32 << (AlgebraLawId::FixFusion.number() - 1);
    let fused = optimize_laws(&m, &interner, &cfg)?;
    validate_module(&fused.module)?;
    let law_audit = verify_combined_cert(
        &m,
        &fused.module,
        &fused.cert,
        &interner,
        &CombinedReplayContext::strict(),
    )?;
    assert_eq!(law_audit.grade, Grade::Proved);
    assert!(fused.cert.steps.iter().any(|s| matches!(
        s.justification,
        StepJustification::Law {
            law: AlgebraLawId::FixFusion,
            ..
        }
    )));
    assert_eq!(count_thetas(&fused.module, f_pub), 1);
    assert_eq!(count_thetas(&fused.module, f_sec), 2);
    assert_eq!(fused.module.intrinsics, m.intrinsics);
    assert_eq!(fused.module.cryptosafe_funcs, m.cryptosafe_funcs);
    assert_eq!(fused.module.cpu_tiers, m.cpu_tiers);
    assert_eq!(fused.module.tier_variants, m.tier_variants);
    assert_eq!(fused.module.ddg_ranks.len(), m.ddg_ranks.len());

    // 2. Full optimize_module pipeline + verify_combined_cert on the same mixed module.
    let out = optimize_module(&m, &interner, &PipelineOptConfig::release())?;
    validate_module(&out.module)?;
    let audit = verify_combined_cert(
        &m,
        &out.module,
        &out.cert,
        &interner,
        &CombinedReplayContext::strict(),
    )?;
    assert_eq!(audit.grade, Grade::Proved);
    assert!(!out.cert.steps.is_empty());
    assert_eq!(count_thetas(&out.module, f_sec), 2);
    assert_eq!(out.module.intrinsics, m.intrinsics);
    assert_eq!(out.module.cryptosafe_funcs, m.cryptosafe_funcs);
    assert_eq!(out.module.cpu_tiers, m.cpu_tiers);
    assert_eq!(out.module.tier_variants, m.tier_variants);
    assert_eq!(out.module.ddg_ranks.len(), m.ddg_ranks.len());
    Ok(())
}

#[test]
fn selfhost_hoist_check_runtime_parity() -> TestRes {
    let glue = r#"
import verify.hoist_check.{hoist_cert_hash_tag};
main() -> int = if hoist_cert_hash_tag() == "zed.verify.hoist_cert.v1" then 1 else 0;
"#;
    assert_eq!(
        opt_helpers::run_staged_jit("hoist_check_selfhost", glue)?,
        "1"
    );
    Ok(())
}
