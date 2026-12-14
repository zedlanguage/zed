//! Targeted Wave O17 unit tests closing remaining branch and error-propagation
//! regions in `crates/zed-driver/src/middle_end.rs`.

#![forbid(unsafe_code)]

use super::*;
use zed_zir::{CpuTierSpec, FuncId, RegionId, TargetArch, ZirAdKind, ZirAdSite};

fn compile_off(tag: &str, src: &str) -> crate::CompiledUnit {
    let unit = crate::compile_source(tag, src, CompileConfig::at(MiddleEndLevel::Off)).unwrap();
    assert!(!unit.has_errors(), "{:?}", unit.diagnostics);
    unit
}

fn residual_of(unit: &crate::CompiledUnit) -> ZirModule {
    unit.residual().unwrap().residual_module.clone()
}

fn broken(mut m: ZirModule) -> ZirModule {
    let f = m.funcs.get_mut(FuncId(0)).unwrap();
    f.body = RegionId(u32::MAX);
    m
}

fn ad_site(func: FuncId, use_reals: bool, lowered: bool) -> ZirAdSite {
    ZirAdSite {
        func,
        primal_func: func,
        kind: ZirAdKind::Jvp,
        axis: 0,
        use_reals,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered,
    }
}

#[test]
fn unsupported_table_path_covers_early_opt_ddg_cpu_tiers_and_debug() {
    let unit = compile_off("o17_cs.zed", "@cryptosafe\nmain() -> int = 42;\n");
    let base = residual_of(&unit);
    assert_eq!(unsupported_table(&base), Some("cryptosafe_funcs"));
    assert!(!base.ddg_ranks.is_empty());

    let mut with_ad_ddg = base.clone();
    with_ad_ddg.ad_sites.push(ad_site(FuncId(0), true, true));
    with_ad_ddg
        .cpu_tiers
        .push(CpuTierSpec::baseline(TargetArch::host()));
    let out1 = optimize_residual_with_certs(&with_ad_ddg, &unit.interner, MiddleEndLevel::Release)
        .unwrap();
    assert!(out1.optimized.is_some() && out1.report.applied);
    assert_eq!(out1.report.skipped, Some("cryptosafe_funcs"));
    assert!(out1.report.tier_vector_plans >= 1);

    let mut with_ad_no_ddg = base.clone();
    with_ad_no_ddg.ddg_ranks.clear();
    with_ad_no_ddg.ad_sites.push(ad_site(FuncId(0), true, true));
    let out2 = optimize_residual_with_certs(&with_ad_no_ddg, &unit.interner, MiddleEndLevel::Debug)
        .unwrap();
    assert!(out2.optimized.is_some() && out2.report.applied);
    assert_eq!(out2.report.tier_vector_plans, 0);

    let mut plain = base;
    plain.cryptosafe_funcs.clear();
    let rep = MiddleEndReport {
        level: MiddleEndLevel::Release,
        ..MiddleEndReport::default()
    };
    let out3 = run_unsupported_table_path(
        &plain,
        &unit.interner,
        "other_table",
        MiddleEndLevel::Release,
        None,
        rep,
    )
    .unwrap();
    assert!(out3.optimized.is_none());
    assert_eq!(out3.report.skipped, Some("other_table"));
    assert!(out3.report.tier_vector_plans >= 1);
}

#[test]
fn unsupported_table_path_propagates_tier_ddg_and_rc_errors() {
    let unit = compile_off("o17_cs_err.zed", "@cryptosafe\nmain() -> int = 42;\n");
    let mut plain = residual_of(&unit);
    plain.cryptosafe_funcs.clear();
    let rep = MiddleEndReport {
        level: MiddleEndLevel::Release,
        ..MiddleEndReport::default()
    };
    let brk_with_ddg = broken(plain.clone());
    let mut brk_no_ddg = brk_with_ddg.clone();
    brk_no_ddg.ddg_ranks.clear();

    assert!(
        run_unsupported_table_path(
            &brk_no_ddg,
            &unit.interner,
            "other_table",
            MiddleEndLevel::Release,
            None,
            rep,
        )
        .is_err()
    );
    assert!(
        run_unsupported_table_path(
            &plain,
            &unit.interner,
            "other_table",
            MiddleEndLevel::Debug,
            Some(brk_with_ddg),
            rep,
        )
        .is_err()
    );
    assert!(
        run_unsupported_table_path(
            &plain,
            &unit.interner,
            "other_table",
            MiddleEndLevel::Debug,
            Some(brk_no_ddg),
            rep,
        )
        .is_err()
    );
}

#[test]
fn middle_end_ddg_errors_ad_opt_and_egraph_fusion_branches() {
    let mut unit = compile_off("o17_diag.zed", "main() -> int = 42;\n");
    let mut err_diags = zed_diag::DiagBag::new();
    err_diags.push(zed_diag::DiagDoc::error(
        "E0001",
        zed_span::Span::synthetic(),
        "synthetic diagnostic",
    ));
    let ddg_out = run_middle_end_and_ddg(
        &mut unit.staged,
        &err_diags,
        &unit.interner,
        MiddleEndLevel::Release,
    )
    .unwrap();
    assert!(ddg_out.middle_end.is_none());

    let (rep_off, certs_off) =
        run_middle_end_with_certs(&mut unit.staged, &unit.interner, MiddleEndLevel::Off).unwrap();
    assert_eq!(rep_off.skipped, Some("disabled"));
    assert!(certs_off.is_empty());

    let mut with_ad = residual_of(&unit);
    with_ad.ddg_ranks.clear();
    with_ad.ad_sites.push(ad_site(FuncId(0), true, true));
    let (opt_ad, rep_ad) =
        optimize_residual(&with_ad, &unit.interner, MiddleEndLevel::Release).unwrap();
    assert!(opt_ad.is_some() && rep_ad.applied);

    let mut broken_ad = broken(residual_of(&unit));
    broken_ad.ad_sites.push(ad_site(FuncId(0), true, false));
    assert!(optimize_residual(&broken_ad, &unit.interner, MiddleEndLevel::Release).is_err());

    let mut triv = residual_of(&unit);
    triv.ddg_ranks.clear();
    let (opt_triv, rep_triv) =
        optimize_residual(&triv, &unit.interner, MiddleEndLevel::Release).unwrap();
    assert!(opt_triv.is_some() && rep_triv.applied);
}

#[test]
fn egraph_fusion_reemits_ddg_after_inlining_and_propagates_errors() {
    let inl_src = "step_tuple(pos: int, acc: int) -> (int, int) = (pos + 1, acc + pos * 3 + 1);\n\
        run_loop(n: int) -> int = loop {\n\
            initial .pos: int = 0;\n\
            initial .acc: int = 0;\n\
            while pos < n;\n\
            (np, na) = step_tuple(pos, acc);\n\
            pos' = np;\n\
            acc' = na;\n\
        }.acc;\n\
        main() -> int = run_loop(100);\n";
    let inl_u = compile_off("o17_inl.zed", inl_src);
    let inl_mod = residual_of(&inl_u);
    assert!(!inl_mod.ddg_ranks.is_empty());
    let (opt_inl, rep_inl) =
        optimize_residual(&inl_mod, &inl_u.interner, MiddleEndLevel::Release).unwrap();
    assert!(opt_inl.is_some() && rep_inl.applied);
    assert!(rep_inl.inlined_small_helpers >= 1);

    let unit = compile_off("o17_eg_err.zed", "main() -> int = 1 + 2;\n");
    let valid = residual_of(&unit);
    let rc_base = zed_zir::plan_module_rc(&valid).unwrap();
    let schedule = validate_strategy_for_mode(
        OptStrategyMode::R7EGraphSpeed,
        MiddleEndLevel::Release,
        host_target_kind(),
    )
    .unwrap();

    let mut bad1 = broken(valid.clone());
    let mut rc1 = rc_base.clone();
    let mut rep1 = MiddleEndReport::default();
    assert!(
        run_egraph_and_fusion_passes(
            &mut bad1,
            &mut rc1,
            &unit.interner,
            &schedule,
            true,
            &mut rep1
        )
        .is_err()
    );

    let mut bad2 = broken(valid);
    let mut rc2 = rc_base;
    let mut rep2 = MiddleEndReport::default();
    assert!(
        run_egraph_and_fusion_passes(
            &mut bad2,
            &mut rc2,
            &unit.interner,
            &schedule,
            false,
            &mut rep2
        )
        .is_err()
    );
}
