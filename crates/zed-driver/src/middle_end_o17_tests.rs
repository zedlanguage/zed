//! Targeted Wave O17/O19 unit tests closing remaining branch and error-propagation
//! regions in `crates/zed-driver/src/middle_end.rs`.

#![forbid(unsafe_code)]

use super::*;
use zed_zir::{
    CpuTierSpec, FuncId, IntrinsicId, IntrinsicTag, RegionId, TargetArch, TierVariantEntry,
    ZirAdKind, ZirAdSite,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

fn compile_off(tag: &str, src: &str) -> Result<crate::CompiledUnit, Box<dyn std::error::Error>> {
    let unit = crate::compile_source(tag, src, CompileConfig::at(MiddleEndLevel::Off))?;
    assert!(!unit.has_errors(), "{:?}", unit.diagnostics);
    Ok(unit)
}

fn residual_of(unit: &crate::CompiledUnit) -> Result<ZirModule, Box<dyn std::error::Error>> {
    Ok(unit
        .residual()
        .ok_or("missing residual")?
        .residual_module
        .clone())
}

fn broken(mut m: ZirModule) -> Result<ZirModule, Box<dyn std::error::Error>> {
    let f = m.funcs.get_mut(FuncId(0)).ok_or("missing FuncId(0)")?;
    f.body = RegionId(u32::MAX);
    Ok(m)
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
fn unsupported_table_path_covers_tier_meta_arms_and_levels() -> TestRes {
    let unit = compile_off("o17_cs.zed", "@cryptosafe\nmain() -> int = 42;\n")?;
    let base = residual_of(&unit)?;
    assert_eq!(unsupported_table(&base), Some("cryptosafe_funcs"));
    assert!(!base.ddg_ranks.is_empty());

    let mut with_ad_tiers = base.clone();
    with_ad_tiers.ad_sites.push(ad_site(FuncId(0), true, true));
    with_ad_tiers
        .cpu_tiers
        .push(CpuTierSpec::baseline(TargetArch::host()));
    let out1 =
        optimize_residual_with_certs(&with_ad_tiers, &unit.interner, MiddleEndLevel::Release)?;
    assert!(out1.optimized.is_none() && !out1.report.applied);
    assert_eq!(out1.report.skipped, Some("cryptosafe_funcs"));
    assert!(out1.report.tier_vector_plans >= 1);

    let mut with_ad_dbg = base.clone();
    with_ad_dbg.ddg_ranks.clear();
    with_ad_dbg.ad_sites.push(ad_site(FuncId(0), true, true));
    let out2 = optimize_residual_with_certs(&with_ad_dbg, &unit.interner, MiddleEndLevel::Debug)?;
    assert!(out2.optimized.is_none() && !out2.report.applied);
    assert_eq!(out2.report.tier_vector_plans, 0);

    let mut plain = base;
    plain.cryptosafe_funcs.clear();
    let rep_rel = MiddleEndReport {
        level: MiddleEndLevel::Release,
        ..MiddleEndReport::default()
    };
    let out_empty = run_unsupported_table_path(
        &plain,
        &unit.interner,
        "other_table",
        MiddleEndLevel::Release,
        rep_rel,
    )?;
    assert!(out_empty.optimized.is_none());
    assert_eq!(out_empty.report.skipped, Some("other_table"));
    assert_eq!(out_empty.report.tier_vector_plans, 0);

    let mut with_intr = plain.clone();
    with_intr.intrinsics.push(IntrinsicTag {
        func: FuncId(0),
        id: IntrinsicId::BitPopcount,
    });
    let out_intr = run_unsupported_table_path(
        &with_intr,
        &unit.interner,
        "other_table",
        MiddleEndLevel::Release,
        rep_rel,
    )?;
    assert!(out_intr.report.tier_vector_plans >= 1);

    let mut with_tv = plain;
    with_tv.tier_variants.push(TierVariantEntry {
        base_func: FuncId(0),
        tier_idx: 0,
        variant_func: FuncId(0),
    });
    let out_tv_dbg = run_unsupported_table_path(
        &with_tv,
        &unit.interner,
        "other_table",
        MiddleEndLevel::Debug,
        MiddleEndReport::default(),
    )?;
    assert_eq!(out_tv_dbg.report.tier_vector_plans, 0);
    Ok(())
}

#[test]
fn unsupported_table_path_propagates_cryptosafe_and_tier_errors() -> TestRes {
    let unit = compile_off("o17_cs_err.zed", "@cryptosafe\nmain() -> int = 42;\n")?;
    let base = residual_of(&unit)?;
    let rep = MiddleEndReport {
        level: MiddleEndLevel::Release,
        ..MiddleEndReport::default()
    };

    let brk_cs = broken(base.clone())?;
    assert!(
        run_unsupported_table_path(
            &brk_cs,
            &unit.interner,
            "cryptosafe_funcs",
            MiddleEndLevel::Release,
            rep,
        )
        .is_err()
    );

    let mut brk_tier = broken(base)?;
    brk_tier.cryptosafe_funcs.clear();
    brk_tier.ddg_ranks.clear();
    brk_tier
        .cpu_tiers
        .push(CpuTierSpec::baseline(TargetArch::host()));
    assert!(
        run_unsupported_table_path(
            &brk_tier,
            &unit.interner,
            "other_table",
            MiddleEndLevel::Release,
            rep,
        )
        .is_err()
    );
    Ok(())
}

#[test]
fn middle_end_ddg_errors_ad_opt_fuel_and_mixed_cryptosafe_branches() -> TestRes {
    let mut unit = compile_off("o17_diag.zed", "main() -> int = 42;\n")?;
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
    )?;
    assert!(ddg_out.middle_end.is_none());

    let (rep_off, certs_off) =
        run_middle_end_with_certs(&mut unit.staged, &unit.interner, MiddleEndLevel::Off)?;
    assert_eq!(rep_off.skipped, Some("disabled"));
    assert!(certs_off.is_empty());

    let mut with_ad = residual_of(&unit)?;
    with_ad.ddg_ranks.clear();
    with_ad.ad_sites.push(ad_site(FuncId(0), true, true));
    let (opt_ad, rep_ad) = optimize_residual(&with_ad, &unit.interner, MiddleEndLevel::Release)?;
    assert!(opt_ad.is_some() && rep_ad.applied);

    let mut broken_ad = broken(residual_of(&unit)?)?;
    broken_ad.ad_sites.push(ad_site(FuncId(0), true, false));
    assert!(optimize_residual(&broken_ad, &unit.interner, MiddleEndLevel::Release).is_err());

    // `@fuel`-bounded StagedUnit exercises `allow_rec_transform == false` to completion.
    let fuel_src = "@fuel(16)\nstep_up(n: int) -> int | #fuelExhausted = \
        if n >= 4 { n } else { step_up(n + 1) };\n\
        pair_add(x: int) -> (int, int) = (x + 1, x + 2);\n\
        main() -> int = {\n\
            (a, b) = pair_add(step_up(0) else #fuelExhausted -> -1);\n\
            a + b\n\
        };\n";
    let fuel_u = crate::compile_source("o17_fuel.zed", fuel_src, CompileConfig::default())?;
    assert!(!fuel_u.has_errors(), "{:?}", fuel_u.diagnostics);
    let fuel_rep = fuel_u.middle_end.ok_or("missing middle_end report")?;
    assert!(fuel_rep.applied);
    assert_eq!(fuel_rep.inlined_small_helpers, 0);

    // Mixed `@cryptosafe` helper + normal `main` exercises `skip_cryptosafe: true` in e-graph.
    let mix_src = "@cryptosafe\ncs_mask(x: int) -> int = bitXor(x, 255);\n\
        main() -> int = cs_mask(42) + 0;\n";
    let mix_u = crate::compile_source("o17_mix_cs.zed", mix_src, CompileConfig::default())?;
    assert!(!mix_u.has_errors(), "{:?}", mix_u.diagnostics);
    assert!(mix_u.middle_end.is_some_and(|r| r.applied));
    Ok(())
}

#[test]
fn egraph_fusion_reemits_ddg_after_inlining_unpacking_and_propagates_errors() -> TestRes {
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
    let inl_u = compile_off("o17_inl.zed", inl_src)?;
    let inl_mod = residual_of(&inl_u)?;
    assert!(!inl_mod.ddg_ranks.is_empty());
    let (opt_inl, rep_inl) = optimize_residual(&inl_mod, &inl_u.interner, MiddleEndLevel::Release)?;
    assert!(opt_inl.is_some() && rep_inl.applied);
    assert!(rep_inl.inlined_small_helpers >= 1);

    let mut inl_no_ddg = inl_mod;
    inl_no_ddg.ddg_ranks.clear();
    let (opt_nd, rep_nd) =
        optimize_residual(&inl_no_ddg, &inl_u.interner, MiddleEndLevel::Release)?;
    assert!(opt_nd.is_some() && rep_nd.applied);

    let unit = compile_off("o17_eg_err.zed", "main() -> int = 1 + 2;\n")?;
    let valid = residual_of(&unit)?;
    let rc_base = zed_zir::plan_module_rc(&valid)?;
    let schedule = validate_strategy_for_mode(
        OptStrategyMode::R7EGraphSpeed,
        MiddleEndLevel::Release,
        host_target_kind(),
    )?;

    let mut bad1 = broken(valid.clone())?;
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

    let mut bad_cs = broken(valid.clone())?;
    bad_cs.cryptosafe_funcs.push(FuncId(0));
    let mut rc_cs = rc_base.clone();
    let mut rep_cs = MiddleEndReport::default();
    assert!(
        run_egraph_and_fusion_passes(
            &mut bad_cs,
            &mut rc_cs,
            &unit.interner,
            &schedule,
            true,
            &mut rep_cs
        )
        .is_err()
    );
    assert!(reemit_ddg_and_replan_rc(&mut bad_cs, &mut rc_cs, &unit.interner, false).is_err());
    assert!(reemit_ddg_and_replan_rc(&mut bad_cs, &mut rc_cs, &unit.interner, true).is_err());

    let mut bad2 = broken(valid)?;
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
    Ok(())
}

#[test]
fn rec_dp_ddg_reemit_and_trailing_pass_error_edges() -> TestRes {
    let dp_src = "fib(n: int) -> int = if n <= 1 { n } else { fib(n - 1) + fib(n - 2) };\n\
        sum_up(n: int) -> int = loop { initial .i: int = 0; initial .s: int = 0; while i < n; i' = i + 1; s' = s + i; }.s;\n\
        main() -> int = fib(8) + sum_up(4);\n";
    let dp_u = compile_off("o17_dp_ddg.zed", dp_src)?;
    let mut dp_mod = residual_of(&dp_u)?;
    crate::ddg_emit::emit_module_ddg_ranks(&mut dp_mod, &dp_u.interner)?;
    assert!(!dp_mod.ddg_ranks.is_empty());
    let mut dp_rc = zed_zir::plan_module_rc(&dp_mod)?;
    let mut dp_rep = MiddleEndReport::default();
    guard::run_rec_dp_pass(&mut dp_mod, &mut dp_rc, &dp_u.interner, true, &mut dp_rep)?;
    assert!(dp_rep.rec_dp_lowered >= 1);

    let unit = compile_off("o17_trail_err.zed", "main() -> int = 1 + 2;\n")?;
    let valid = residual_of(&unit)?;
    let rc_base = zed_zir::plan_module_rc(&valid)?;
    let mut no_eg = validate_strategy_for_mode(
        OptStrategyMode::R7EGraphSpeed,
        MiddleEndLevel::Release,
        host_target_kind(),
    )?;
    no_eg.run_egraph = false;

    let mut bad_stream = broken(valid.clone())?;
    let mut rc_s = rc_base.clone();
    let mut rep_s = MiddleEndReport::default();
    let _ = guard::run_reactive_and_stream_passes(
        &mut bad_stream,
        &mut rc_s,
        &unit.interner,
        &mut rep_s,
    );

    let mut bad_eg = broken(valid)?;
    let mut rc_e = rc_base;
    let mut rep_e = MiddleEndReport::default();
    assert!(
        run_egraph_and_fusion_passes(
            &mut bad_eg,
            &mut rc_e,
            &unit.interner,
            &no_eg,
            false,
            &mut rep_e
        )
        .is_err()
    );
    Ok(())
}

#[test]
fn middle_end_and_pure_zed_cache_error_propagation_edges() -> TestRes {
    use crate::oracle::TempDirGuard;
    use crate::pure_zed_be::{PureZedConfig, cache};
    use std::fs;
    use std::path::Path;

    let unit = compile_off("o17_err_edges.zed", "main() -> int = 1 + 2;\n")?;
    let base = residual_of(&unit)?;

    // Trigger validate_cryptosafe_entries Err path in run_unsupported_table_path.
    let mut bad_cs = base.clone();
    bad_cs.cryptosafe_funcs.push(FuncId(9999));
    let rep_cs = MiddleEndReport {
        level: MiddleEndLevel::Release,
        ..MiddleEndReport::default()
    };
    assert!(
        run_unsupported_table_path(
            &bad_cs,
            &unit.interner,
            "cryptosafe_funcs",
            MiddleEndLevel::Release,
            rep_cs,
        )
        .is_err()
    );

    // Trigger optimize_and_check Err path in optimize_residual_with_certs.
    let bad_mod = broken(base)?;
    assert!(optimize_residual_with_certs(&bad_mod, &unit.interner, MiddleEndLevel::Debug).is_err());

    // Trigger run_rec_dp_pass Err path (line 452) by skipping cross_fn_fuse_pass via a
    // non-fib cryptosafe_funcs entry while leaving an invalid module entry for post-pass RC.
    let dp_u = compile_off(
        "o17_rec_dp_err.zed",
        "fib(n: int) -> int = if n <= 1 { n } else { fib(n - 1) + fib(n - 2) };\n\
         main() -> int = fib(6);\n",
    )?;
    let mut bad_dp = residual_of(&dp_u)?;
    bad_dp.cryptosafe_funcs.push(FuncId(999));
    bad_dp.entry = Some(FuncId(999));
    let mut rc_dp = zed_zir::plan_module_rc(&residual_of(&dp_u)?)?;
    let sched = validate_strategy_for_mode(
        OptStrategyMode::R7EGraphSpeed,
        MiddleEndLevel::Release,
        host_target_kind(),
    )?;
    let mut rep_dp = MiddleEndReport::default();
    assert!(
        run_egraph_and_fusion_passes(
            &mut bad_dp,
            &mut rc_dp,
            &dp_u.interner,
            &sched,
            true,
            &mut rep_dp,
        )
        .is_err()
    );

    // Trigger compute_module_proof_unlocks Err (line 393) via duplicate Tier3Hyperplane
    // schedule_id on a valid zero-rewrite module (passes validate_module, optimize_and_check,
    // and run_egraph_and_fusion_passes with needs_rc == false, then fails check_ddg_rank_dag).
    let hp_u = compile_off(
        "o17_dup_hp.zed",
        "@cryptosafe\nkeep(x: int, y: int) -> int = x - y;\nmain() -> int = 42;\n",
    )?;
    let mut bad_hp = residual_of(&hp_u)?;
    assert!(bad_hp.ddg_ranks.len() >= 2);
    bad_hp.ddg_ranks[0].edge_rank = zed_zir::DdgEdgeRank::Tier3Hyperplane { schedule_id: 7 };
    bad_hp.ddg_ranks[1].edge_rank = zed_zir::DdgEdgeRank::Tier3Hyperplane { schedule_id: 7 };
    let hp_err = optimize_residual_with_certs(&bad_hp, &hp_u.interner, MiddleEndLevel::Release)
        .expect_err("duplicate Tier3Hyperplane schedule_id must fail at proof unlocks");
    assert!(
        hp_err.to_string().contains("hyperplane")
            || hp_err.to_string().contains("strategy")
            || hp_err.to_string().contains("schedule"),
        "{hp_err}"
    );

    // Trigger cache.rs error-propagation & edge regions (including read_dir Err on regular files).
    let tmp = TempDirGuard::new("pz_cache_err_edges")?;
    let cfg = PureZedConfig::default();
    let not_a_dir = tmp.dir.join("regular_file");
    fs::write(&not_a_dir, "x")?;
    assert!(cache::copy_tree_io(&tmp.dir.join("missing_src"), &tmp.dir.join("dst")).is_err());
    assert!(cache::copy_tree_io(&not_a_dir, &tmp.dir.join("dst_file")).is_err());
    let bad_fp_root = tmp.dir.join("bad_fp_root");
    fs::create_dir_all(bad_fp_root.join("zed/selfhost"))?;
    fs::write(bad_fp_root.join("zed/selfhost/span"), "not-a-dir")?;
    assert!(cache::compute_pure_zed_compiler_fingerprint(&bad_fp_root).is_err());
    assert!(
        cache::build_and_install_stage1(
            &tmp.dir.join("missing_ws"),
            &tmp.dir,
            &tmp.dir.join("s1_out"),
            &cfg,
        )
        .is_err()
    );
    assert!(
        cache::bootstrap_and_install_stage2(
            Path::new("/bin/false"),
            &tmp.dir,
            &tmp.dir.join("missing_shim.c"),
            &tmp.dir,
            &tmp.dir.join("s2_out"),
            &cfg,
        )
        .is_err()
    );
    assert!(
        cache::bootstrap_and_install_stage2(
            Path::new("/bin/false"),
            &tmp.dir,
            &tmp.dir.join("missing_shim.c"),
            &not_a_dir,
            &tmp.dir.join("s2_out"),
            &cfg,
        )
        .is_err()
    );
    let _caps = cache::stage1_port_caps_scoped(&[Path::new("/")], &[Path::new("/")]);
    assert!(!cache::is_executable_file(&tmp.dir.join("no_such_bin")));
    Ok(())
}

#[test]
fn debug_middle_end_lowers_const_maps_and_reemits_ddg() -> TestRes {
    let src = "M = { #a -> 10, #b -> 20 };\nlookup(k: #a | #b) -> int = M[k];\nmain() -> int = lookup(#a) + lookup(#b);\n";
    let unit = compile_off("o17_dbg_cmap.zed", src)?;
    let base = residual_of(&unit)?;
    let (opt, rep) = optimize_residual(&base, &unit.interner, MiddleEndLevel::Debug)?;
    assert!(opt.is_some() && rep.applied);
    Ok(())
}
