use super::*;

#[test]
fn middle_end_and_ddg_and_validate_helper_propagate_errors_and_vector_par_replans() {
    let mut unit = unoptimized();
    let mut bad_mod = broken(residual_of(&unit));
    assert!(validate_and_plan_rc(&mut bad_mod).is_err());

    // `run_middle_end_and_ddg` propagates `run_middle_end_with_certs` error on corrupted residual.
    if let Some(res) = unit.staged.residual.as_mut() {
        res.residual_module.entry = Some(FuncId(99));
    }
    let empty_diags = zed_diag::DiagBag::new();
    assert!(
        run_middle_end_and_ddg(
            &mut unit.staged,
            &empty_diags,
            &unit.interner,
            MiddleEndLevel::Release
        )
        .is_err()
    );

    // `run_middle_end_and_ddg` propagates `attach_compiled_ddg_certs` error on corrupted elaborated.
    let mut unit_elab_bad = unoptimized();
    if let Some(elab) = unit_elab_bad.staged.elaborated.as_mut() {
        elab.module.entry = Some(FuncId(99));
    }
    assert!(
        run_middle_end_and_ddg(
            &mut unit_elab_bad.staged,
            &empty_diags,
            &unit_elab_bad.interner,
            MiddleEndLevel::Off,
        )
        .is_err()
    );

    // Invalid attached `StreamPlan` propagates fail-closed through `run_stream_fuse_pass` (L429).
    let simple = crate::compile_source(
        "stream_err.zed",
        "main() -> int = 1 + 2;\n",
        CompileConfig::at(MiddleEndLevel::Off),
    )
    .unwrap();
    let mut bad_stream = residual_of(&simple);
    bad_stream.ddg_ranks.clear();
    bad_stream.stream_plans.push(zed_zir::StreamPlan {
        stages: Vec::new(),
        outputs: vec![zed_zir::StreamStageId(99)],
    });
    assert!(optimize_residual(&bad_stream, &simple.interner, MiddleEndLevel::Release).is_err());

    // Directly exercise both Ok and Err paths of `validate_and_plan_rc`.
    let mut ok_mod = residual_of(&simple);
    assert!(validate_and_plan_rc(&mut ok_mod).is_ok());
    let mut err_mod = broken(residual_of(&simple));
    assert!(validate_and_plan_rc(&mut err_mod).is_err());

    // Unsupported-table + `ad_sites` path propagates `validate_and_plan_rc` failure (L367).
    let mut bad_ad_mod = residual_of(&simple);
    bad_ad_mod.ad_sites.push(zed_zir::ZirAdSite {
        func: FuncId(0),
        primal_func: FuncId(0),
        kind: zed_zir::ZirAdKind::Jvp,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: true,
    });
    bad_ad_mod.entry = Some(FuncId(99));
    assert!(optimize_residual(&bad_ad_mod, &simple.interner, MiddleEndLevel::Release).is_err());

    // Exercise `vector_par_pass::run_vector_par_passes` promotion error / RC re-plan path via
    // heavy ParBool inside `optimize_residual`.
    let mut interner = Interner::new();
    let sp = zed_span::Span::synthetic();
    let f_int = zed_zir::EdgeFact::typed(zed_zir::ZirType::Int);
    let f_bool = zed_zir::EdgeFact::typed(zed_zir::ZirType::Bool);
    let mut pb = zed_zir::ModuleBuilder::new();
    let (fid, rid, ps) = pb
        .begin_function(
            interner.intern("heavy_pb"),
            &[zed_zir::ParamSpec::new(f_int.clone())],
            true,
            sp,
        )
        .unwrap();
    pb.set_entry(fid);
    let mut branches = Vec::new();
    for _ in 0..2 {
        let (arid, bp) = pb
            .create_region(
                zed_zir::RegionKind::ParBoolBranch,
                &[zed_zir::ParamSpec::new(f_int.clone())],
            )
            .unwrap();
        let mut acc = bp[0];
        for _ in 0..200 {
            let (_, nxt) = pb
                .emit_prim(arid, PrimOp::Mul, &[acc, bp[0]], f_int.clone(), sp)
                .unwrap();
            acc = nxt;
        }
        let (_, z) = pb
            .emit_const(arid, ConstVal::Int(Int::zero()), f_int.clone(), sp)
            .unwrap();
        let (_, cmp) = pb
            .emit_prim(arid, PrimOp::Gt, &[acc, z], f_bool.clone(), sp)
            .unwrap();
        pb.set_region_results(arid, &[cmp]).unwrap();
        branches.push(arid);
    }
    let (_, pb_out) = pb
        .emit_par_bool(
            rid,
            zed_zir::ParBoolOp::Or,
            false,
            &[ps[0]],
            &branches,
            f_bool,
            sp,
        )
        .unwrap();
    pb.set_region_results(rid, &[pb_out]).unwrap();
    let pb_mod = pb.finish();
    let _ = optimize_residual(&pb_mod, &interner, MiddleEndLevel::Release);
}

#[test]
fn ddg_emit_tier3_real_span_mismatch_rejected_and_exact_matches_reserved() {
    use zed_span::{BytePos, FileId, Span};
    use zed_verify::{GenPlanRef, Grade, verify_trace_order_cert};

    let src = "fib_ring(n: int) -> int {\n\
        w = loop t {\n\
          initial .x = 1;\n\
          initial w::frames[-2].x = 0;\n\
          while t < n;\n\
          x' = x + (w::frames[t - 2].x else #outOfBounds -> 0);\n\
        };\n\
        w.x\n\
      }\n\
      main() -> int = fib_ring(7);\n";
    let cu = crate::compile_source_with_mode(
        "span_r3_a4.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Off),
        zed_syntax::SyntaxMode::DotAssign,
    )
    .unwrap();
    assert!(!cu.has_errors(), "{:?}", cu.diagnostics);
    let base = cu.elaborated().unwrap().module.clone();

    // 1. Control: exact real span yields 1 proved witness.
    let mut ctrl = base.clone();
    let cert_ok = crate::emit_module_ddg_ranks(&mut ctrl, &cu.interner).unwrap();
    assert_eq!(cert_ok.gen_lag_witnesses.len(), 1);
    assert_eq!(
        verify_trace_order_cert(&ctrl, &cert_ok, &cu.interner)
            .unwrap()
            .grade,
        Grade::Proved
    );

    // 2. Real-span mismatch must NOT fall back positionally to an unrelated Theta.
    let mut mismatched = base.clone();
    let distinct = Span::new(FileId(77), BytePos(1), BytePos(2));
    for p in &mut mismatched.frame_plans {
        p.span = distinct;
    }
    for p in &mut mismatched.theta_plans {
        p.span = distinct;
    }
    let cert_mis = crate::emit_module_ddg_ranks(&mut mismatched, &cu.interner).unwrap();
    assert!(
        cert_mis.gen_lag_witnesses.is_empty(),
        "unmatched real span must not produce a lag witness: {:?}",
        cert_mis.gen_lag_witnesses
    );

    // 3. Exact real-span plan reserves its Theta ahead of an earlier synthetic-span plan,
    //    and duplicate real-span plans advance the bucket cursor past claimed entries.
    let mut dup = base.clone();
    if let Some(orig) = dup.frame_plans.first().cloned() {
        let mut synth = orig.clone();
        synth.span = Span::synthetic();
        let dup_real = orig.clone();
        dup.frame_plans = vec![synth, orig, dup_real];
        let cert_dup = crate::emit_module_ddg_ranks(&mut dup, &cu.interner).unwrap();
        assert_eq!(cert_dup.gen_lag_witnesses.len(), 1);
        assert_eq!(
            cert_dup.gen_lag_witnesses[0].plan,
            GenPlanRef::FramePlan(1),
            "exact real-span plan (idx 1) must beat earlier synthetic plan (idx 0)"
        );
    }

    // 4. Two-loop module sharing one real span: both real plans advance the bucket cursor cleanly,
    //    and a trailing synthetic plan scans past already-claimed Thetas without mis-attributing.
    let two_src = "fib2(n: int) -> int {\n\
        w1 = loop t { initial .x = 1; initial w1::frames[-2].x = 0; while t < n; x' = x + (w1::frames[t - 2].x else #outOfBounds -> 0); };\n\
        w2 = loop t { initial .y = 1; initial w2::frames[-2].y = 0; while t < n; y' = y + (w2::frames[t - 2].y else #outOfBounds -> 0); };\n\
        w1.x + w2.y\n\
      }\n\
      main() -> int = fib2(5);\n";
    let cu2 = crate::compile_source_with_mode(
        "span_r3_a4_two.zed",
        two_src,
        CompileConfig::at(MiddleEndLevel::Off),
        zed_syntax::SyntaxMode::DotAssign,
    )
    .unwrap();
    let mut m2 = cu2.elaborated().unwrap().module.clone();
    let shared_sp = Span::new(FileId(0), BytePos(10), BytePos(20));
    for (nid, node) in m2.nodes.iter_enumerated() {
        if matches!(node.kind, zed_zir::NodeKind::Theta { .. })
            && let Some(sp) = m2.node_spans.get_mut(nid.0 as usize)
        {
            *sp = shared_sp;
        }
    }
    for p in &mut m2.frame_plans {
        p.span = shared_sp;
    }
    if let Some(p0) = m2.frame_plans.first().cloned() {
        let mut s = p0;
        s.span = Span::synthetic();
        m2.frame_plans.push(s);
    }
    let cert2 = crate::emit_module_ddg_ranks(&mut m2, &cu2.interner).unwrap();
    assert_eq!(cert2.gen_lag_witnesses.len(), 2);
}

#[test]
fn cryptosafe_precedence_independent_of_ddg_and_invalid_entries_fail_closed() {
    let unit = crate::compile_source_with_mode(
        "cs_r3_a5.zed",
        "@cryptosafe\nmain() -> int = 42;\n",
        CompileConfig::at(MiddleEndLevel::Off),
        zed_syntax::SyntaxMode::DotAssign,
    )
    .unwrap();
    assert!(!unit.has_errors(), "{:?}", unit.diagnostics);
    let with_ddg = residual_of(&unit);
    assert!(!with_ddg.cryptosafe_funcs.is_empty());
    assert!(!with_ddg.ddg_ranks.is_empty());
    let mut no_ddg = with_ddg.clone();
    no_ddg.ddg_ranks.clear();

    assert_eq!(unsupported_table(&with_ddg), Some("cryptosafe_funcs"));
    assert_eq!(unsupported_table(&no_ddg), Some("cryptosafe_funcs"));
    let (opt_a, rep_a) =
        optimize_residual(&with_ddg, &unit.interner, MiddleEndLevel::Release).unwrap();
    let (opt_b, rep_b) =
        optimize_residual(&no_ddg, &unit.interner, MiddleEndLevel::Release).unwrap();
    assert!(opt_a.is_none() && opt_b.is_none());
    assert_eq!(rep_a.skipped, Some("cryptosafe_funcs"));
    assert_eq!(rep_b.skipped, Some("cryptosafe_funcs"));
    assert_eq!(rep_a.tier_vector_plans, 0);
    assert_eq!(rep_b.tier_vector_plans, 0);
    assert_ne!(rep_a.strategy_digest, [0u8; 32]);
    assert_eq!(rep_a.strategy_digest, rep_b.strategy_digest);
    assert_eq!(rep_a.proof_unlocks, rep_b.proof_unlocks);

    // `@cryptosafe` carrying `intrinsics` or `tier_variants` still keeps cryptosafe precedence
    // AND runs read-only tier vector planning with `is_cryptosafe = true`.
    let mut cs_intr = no_ddg.clone();
    cs_intr.intrinsics.push(zed_zir::IntrinsicTag {
        func: FuncId(0),
        id: zed_zir::IntrinsicId::BitPopcount,
    });
    let (_, rep_intr) =
        optimize_residual(&cs_intr, &unit.interner, MiddleEndLevel::Release).unwrap();
    assert_eq!(rep_intr.skipped, Some("cryptosafe_funcs"));
    assert!(rep_intr.tier_vector_plans >= 1);

    let mut cs_tv = no_ddg.clone();
    cs_tv
        .cpu_tiers
        .push(zed_zir::CpuTierSpec::baseline(zed_zir::TargetArch::X86_64));
    cs_tv.tier_variants.push(zed_zir::TierVariantEntry {
        base_func: FuncId(0),
        tier_idx: 0,
        variant_func: FuncId(0),
    });
    let (_, rep_tv) = optimize_residual(&cs_tv, &unit.interner, MiddleEndLevel::Release).unwrap();
    assert_eq!(rep_tv.skipped, Some("cryptosafe_funcs"));
    assert!(rep_tv.tier_vector_plans >= 1);

    // Invalid FuncId in cryptosafe_funcs fails closed.
    let mut bad_fid = no_ddg;
    bad_fid.cryptosafe_funcs.push(FuncId(999));
    assert!(optimize_residual(&bad_fid, &unit.interner, MiddleEndLevel::Release).is_err());
}

#[test]
fn release_optimize_residual_reemits_trace_order_cert_on_prepopulated_ddg() {
    use super::vector_par_pass::{VectorParConfig, analyze_module_vector_par};

    let src = "loop_0(k: int) -> int = loop j {\n\
        initial .acc = 0;\n\
        while j < k;\n\
        acc' = acc + j * 3 + 1;\n\
      }.acc;\n\
      main() -> int = loop_0(4);\n";
    let cu = crate::compile_source(
        "vec_r3_a12.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Off),
    )
    .unwrap();
    assert!(!cu.has_errors(), "{:?}", cu.diagnostics);
    let m = residual_of(&cu);
    assert!(m.ddg_ranks.iter().any(|r| matches!(
        r.edge_rank,
        zed_zir::DdgEdgeRank::Tier2DisjointWrite { .. }
            | zed_zir::DdgEdgeRank::Tier3Hyperplane { .. }
    )));

    let public_bundle =
        analyze_module_vector_par(&m, &cu.interner, &VectorParConfig::default()).unwrap();
    let (rel_opt, rel_rep) = optimize_residual(&m, &cu.interner, MiddleEndLevel::Release).unwrap();
    assert_eq!(rel_rep.skipped, None);
    assert!(rel_rep.applied);
    assert!(public_bundle.stats.vectorized_loops > 0);
    assert!(rel_rep.vectorized_loops >= public_bundle.stats.vectorized_loops);
    let _ = rel_opt;

    // Non-witness-only pre-populated ddg_ranks also runs the full Release middle end.
    let mut tier1_only = m;
    for r in &mut tier1_only.ddg_ranks {
        r.edge_rank = zed_zir::DdgEdgeRank::Tier1Static;
    }
    let (_, t1_rep) =
        optimize_residual(&tier1_only, &cu.interner, MiddleEndLevel::Release).unwrap();
    assert_eq!(t1_rep.skipped, None);
    assert!(t1_rep.applied);
}

#[test]
fn guard_ad_opt_and_cryptosafe_edge_coverage() {
    let empty = ZirModule::new();
    assert_eq!(unsupported_table(&empty), None);
    let unit = unoptimized();
    let mut m = residual_of(&unit);
    let mut rep = MiddleEndReport::default();
    assert!(
        super::guard::run_ad_opt_pass(&m, &mut rep)
            .unwrap()
            .is_none()
    );
    let mk_site = |use_reals, lowered| zed_zir::ZirAdSite {
        func: FuncId(0),
        primal_func: FuncId(0),
        kind: zed_zir::ZirAdKind::Grad,
        axis: 0,
        use_reals,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered,
    };
    m.ad_sites.push(mk_site(true, true));
    let out1 = super::guard::run_ad_opt_pass(&m, &mut rep)
        .unwrap()
        .unwrap();
    assert!(out1.ad_sites.is_empty());
    m.ad_sites = vec![mk_site(false, false)];
    let out2 = super::guard::run_ad_opt_pass(&m, &mut rep)
        .unwrap()
        .unwrap();
    assert_eq!(out2.ad_sites.len(), 1);
    // Duplicate + OOB cryptosafe entries do not falsely cover all functions.
    m.cryptosafe_funcs = vec![FuncId(0), FuncId(0), FuncId(999)];
    assert_eq!(unsupported_table(&m), None);
    assert!(super::guard::validate_cryptosafe_entries(&m).is_err());
    m.cryptosafe_funcs = vec![FuncId(0)];
    assert!(super::guard::validate_cryptosafe_entries(&m).is_ok());
    // Cover AliasClass::Unique scrubbing in untrusted_unique during optimize_and_check.
    let mut with_uniq = m.clone();
    with_uniq.cryptosafe_funcs.clear();
    if let Some(f) = with_uniq.edge_facts.first_mut() {
        f.alias = zed_zir::AliasClass::Unique;
    }
    let _ = optimize_residual(&with_uniq, &unit.interner, MiddleEndLevel::Release).unwrap();
    let mut bad = broken(m.clone());
    bad.ad_sites = vec![mk_site(true, false)];
    bad.cryptosafe_funcs.clear();
    assert!(super::guard::run_ad_opt_pass(&bad, &mut rep).is_err());
    let mut rc = zed_zir::plan_module_rc(&m).unwrap();
    assert!(
        super::guard::run_contify_scc_pass(&mut bad, &mut rc, &unit.interner, true, &mut rep)
            .is_err()
    );
    assert!(!rep.to_string().is_empty());
    rep.skipped = Some("test");
    assert!(rep.to_string().contains("skipped=test"));
    struct FailAfter(usize);
    impl std::fmt::Write for FailAfter {
        fn write_str(&mut self, _s: &str) -> std::fmt::Result {
            if self.0 == 0 {
                return Err(std::fmt::Error);
            }
            self.0 -= 1;
            Ok(())
        }
    }
    for n in 0..16 {
        let _ = std::fmt::write(&mut FailAfter(n), format_args!("{rep}"));
    }
    // Exercise egraph_subdag invalid-limits error propagation (`converge_one_subdag` + caller `?`).
    let loop_u = crate::compile_source(
        "o4b_subdag_err.zed",
        "main(n: int) -> int = loop i { initial .a = 0; while i < n; a' = (a + 0) + i; }.a;\n",
        CompileConfig::at(MiddleEndLevel::Off),
    )
    .unwrap();
    let mut bad_cfg = EGraphPassConfig::default();
    bad_cfg.converge.limits.max_nodes = 0;
    assert!(egraph_pass_with_config(&residual_of(&loop_u), &loop_u.interner, &bad_cfg).is_err());
}
