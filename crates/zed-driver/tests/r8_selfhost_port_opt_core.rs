//! Rust-to-Zed differential parity for `opt.lib`, `opt.strategy`, `opt.proof_catalog`,
//! `opt.newton_fix`, and `opt.bilinear_lower`, plus a live `.zed` mutation negative control and
//! 4-way stripped AOT ELF (< 1 MB) audit.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/corpus.rs"]
mod corpus;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/helpers.rs"]
mod helpers;

use corpus::{Oracle, hex, wrap_glue};
use helpers::{StagedWorkspace, TestRes, assert_4way_and_elf};
use zed_num::Int;
use zed_opt::{
    AlgebraicCarrier, BilinearLoweringPolicy, BilinearSchemeKind, NewtonConfig, NicheContext,
    OPTIMIZATION_UNLOCK_COUNT, PolyExpr, PolySystem, PolyTerm, PolyVar, TropicalI64, TropicalU64,
    all_strategy_eliminated_and_simplified_covered, classify_niche_unboxing,
    de_groote_quat_8mul_cert, eval_bilinear_cert_exact, fold_constants, gauss_complex_cert,
    karatsuba_2limb_cert, kleene_star_matrix, opt_strategy_digest, proof_catalog_digest,
    solve_kleene_naive, solve_newton, solve_selective_superior, strassen_winograd_2x2_cert,
    survey_digest, toom_cook_3way_cert, verify_and_lower_bilinear,
};
use zed_verify::bilinear_cert_digest;
use zed_zir::{DomainSummary, IntInterval, NodeId, ZirGraph, ZirNode, ZirOp, ZirRegion, ZirType};

#[test]
fn lib_fold_constants_strategy_and_proof_catalog_differential_parity() -> TestRes {
    // Multi-region ZirGraph testing N1 multi-region constant folding + certificate digests.
    let graph = ZirGraph {
        regions: vec![
            ZirRegion {
                nodes: vec![
                    ZirNode {
                        op: ZirOp::ConstI64(19),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::ConstI64(23),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::AddI64,
                        inputs: vec![NodeId(0), NodeId(1)],
                    },
                    ZirNode {
                        op: ZirOp::SubI64,
                        inputs: vec![NodeId(2), NodeId(0)],
                    },
                    ZirNode {
                        op: ZirOp::MulI64,
                        inputs: vec![NodeId(3), NodeId(0)],
                    },
                ],
                result: Some(NodeId(4)),
            },
            ZirRegion {
                nodes: vec![
                    ZirNode {
                        op: ZirOp::ConstI64(10),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::ConstI64(5),
                        inputs: vec![],
                    },
                    ZirNode {
                        op: ZirOp::AddI64,
                        inputs: vec![NodeId(0), NodeId(1)],
                    },
                ],
                result: Some(NodeId(2)),
            },
        ],
    };
    let (folded, cert) = fold_constants(&graph)?;
    let r0_val = match folded.regions[0].nodes[4].op {
        ZirOp::ConstI64(v) => v,
        _ => -1,
    };
    let r1_val = match folded.regions[1].nodes[2].op {
        ZirOp::ConstI64(v) => v,
        _ => -1,
    };
    let rust_fold = format!(
        "{r0_val}:{r1_val}:{}:{}:{}",
        cert.steps.len(),
        cert.initial.to_hex(),
        cert.final_addr.to_hex()
    );

    let rust_survey = hex(&survey_digest());
    let rust_strat = hex(&opt_strategy_digest());
    let rust_pc_dig = hex(&proof_catalog_digest());
    let rust_pc_cov = all_strategy_eliminated_and_simplified_covered();
    let rust_niche = classify_niche_unboxing(
        &ZirType::Int,
        Some(&DomainSummary::from_interval(IntInterval::closed(
            Int::from(0),
            Int::from(100),
        ))),
        NicheContext::default(),
    );

    let glue = wrap_glue(
        "import num.error.{int_dec_str};\n\
         import opt.lib.{fold_constants, lib_fold_constants_self_check};\n\
         import opt.proof_catalog.{pc_all_strategy_covered, pc_catalog_digest, pc_classify_niche, \
           pc_unlock_count};\n\
         import opt.proof_catalog.niche.{niche_context_default, niche_kind_tag};\n\
         import opt.strategy.{strategy_digest_pair, strategy_self_check};\n\
         import zir.facts.{domain_summary_from_interval, int_interval_closed};\n\
         import zir.rc_plan.{ZirGraph, ZirNode, ZirRegion};\n",
        r#"
/// Runs multi-region `fold_constants` and returns `r0:r1:steps:init_hex:final_hex`.
probe_fold() -> Utf8String = {
  g = ZirGraph(
    regions: [
      ZirRegion(
        nodes: [
          ZirNode(op: #constI64(19), inputs: []),
          ZirNode(op: #constI64(23), inputs: []),
          ZirNode(op: #addI64, inputs: [0, 1]),
          ZirNode(op: #subI64, inputs: [2, 0]),
          ZirNode(op: #mulI64, inputs: [3, 0]),
        ],
        result: #some(4),
      ),
      ZirRegion(
        nodes: [
          ZirNode(op: #constI64(10), inputs: []),
          ZirNode(op: #constI64(5), inputs: []),
          ZirNode(op: #addI64, inputs: [0, 1]),
        ],
        result: #some(2),
      ),
    ],
  );
  match fold_constants(g) {
    #invalidZir(_) -> "err_zir",
    #invalidCert(_) -> "err_cert",
    out -> {
      def_nodes: [ZirNode] = [];
      def_r = ZirRegion(nodes: def_nodes, result: #none);
      def_n = ZirNode(op: #addI64, inputs: []);
      r0 = out.graph.regions[0] else #outOfBounds -> def_r;
      r1 = out.graph.regions[1] else #outOfBounds -> def_r;
      v0 = match (r0.nodes[4] else #outOfBounds -> def_n).op { #constI64(v) -> v, _ -> -1 };
      v1 = match (r1.nodes[2] else #outOfBounds -> def_n).op { #constI64(v) -> v, _ -> -1 };
      int_dec_str(v0) ++ ":" ++ int_dec_str(v1) ++ ":" ++ int_dec_str(out.cert.steps.len)
        ++ ":" ++ out.cert.initial_addr.to_hex ++ ":" ++ out.cert.final_addr.to_hex
    },
  }
};

/// Returns strategy + proof_catalog digests, coverage, and niche classification.
probe_meta() -> Utf8String = {
  pair = strategy_digest_pair();
  np = pc_classify_niche(#int, domain_summary_from_interval(int_interval_closed(0, 100)), niche_context_default());
  sc = if lib_fold_constants_self_check() == 0 && strategy_self_check() == 0 then "ok" else "bad";
  cov = if pc_all_strategy_covered() then "1" else "0";
  sc ++ "|" ++ pair.survey.to_hex ++ "|" ++ pair.strategy.to_hex ++ "|" ++ pc_catalog_digest().to_hex
    ++ "|" ++ int_dec_str(pc_unlock_count()) ++ "|" ++ cov ++ "|" ++ int_dec_str(niche_kind_tag(np.kind))
};
"#,
    );
    let oracle = Oracle::compile("core_lib_strat_pc", &glue, &["probe_fold", "probe_meta"])?;
    assert_eq!(oracle.call_str("probe_fold", &[])?, rust_fold);
    let niche_tag = match rust_niche.kind {
        zed_opt::NicheKind::NichedI64 { .. } => 1,
        zed_opt::NicheKind::NichedPtr { .. } => 2,
        zed_opt::NicheKind::NichedF64 => 3,
        zed_opt::NicheKind::UnboxedSingleton => 4,
        zed_opt::NicheKind::UnboxedScalar => 5,
        zed_opt::NicheKind::StandardWord => 6,
    };
    let expected_meta = format!(
        "ok|{rust_survey}|{rust_strat}|{rust_pc_dig}|{OPTIMIZATION_UNLOCK_COUNT}|{}|{niche_tag}",
        if rust_pc_cov { 1 } else { 0 }
    );
    assert_eq!(oracle.call_str("probe_meta", &[])?, expected_meta);
    Ok(())
}

#[test]
fn newton_fix_semiring_solvers_and_overflow_differential_parity() -> TestRes {
    // 1. TropicalU64 shortest-path system: x0 = 0 + x1, x1 = 3 + x0*2 (wait: linear DAG/cycle).
    let mut sys_u = PolySystem::<TropicalU64>::new();
    let v0 = PolyVar(0);
    let v1 = PolyVar(1);
    let e0 = PolyExpr::new()
        .with_term(PolyTerm::constant(TropicalU64::Finite(5)))
        .with_term(PolyTerm::new(TropicalU64::Finite(1), vec![v1]));
    let e1 = PolyExpr::new()
        .with_term(PolyTerm::constant(TropicalU64::Finite(2)))
        .with_term(PolyTerm::new(TropicalU64::Finite(4), vec![v0]));
    sys_u.add_equation(e0);
    sys_u.add_equation(e1);
    let (u_newt, _) = solve_newton(&sys_u, NewtonConfig::default())?;
    let (u_kl, _) = solve_kleene_naive(&sys_u, 64)?;
    let u_sel = solve_selective_superior(&sys_u)?;
    assert_eq!(u_newt, u_kl);
    assert_eq!(u_newt, u_sel);

    // 2. TropicalI64 negative-cycle + exact Trop128 i64::MAX+1 Overflow projection.
    let mut mat = vec![
        TropicalI64::Inf,
        TropicalI64::Finite(i64::MAX),
        TropicalI64::Inf,
        TropicalI64::Inf,
        TropicalI64::Inf,
        TropicalI64::Finite(1),
        TropicalI64::Inf,
        TropicalI64::Inf,
        TropicalI64::Inf,
    ];
    kleene_star_matrix(&mut mat, 3)?;
    assert_eq!(mat[2], TropicalI64::Overflow);

    let mut sys_neg = PolySystem::<TropicalI64>::new();
    let ne0 = PolyExpr::new()
        .with_term(PolyTerm::constant(TropicalI64::Finite(0)))
        .with_term(PolyTerm::new(TropicalI64::Finite(-1), vec![PolyVar(0)]));
    sys_neg.add_equation(ne0);
    let (neg_vals, _) = solve_newton(&sys_neg, NewtonConfig::default())?;
    assert_eq!(neg_vals[0], TropicalI64::NegInf);

    let glue = wrap_glue(
        "import num.error.{int_dec_str};\n\
         import opt.newton_fix.{newton_default_config, newton_kleene_star_matrix, \
           newton_poly_expr_new, newton_poly_system_new, newton_poly_term_constant, \
           newton_poly_term_new, newton_solve, newton_solve_kleene_naive, \
           newton_solve_selective_superior};\n\
         import opt.newton_fix.poly.{PolyVar, poly_expr_with_term, poly_system_add_equation};\n\
         import opt.newton_fix.semiring.{SemiVal};\n\
         import opt.newton_fix.tropical_exact_ops.{exact_kleene_star_matrix_tropical_i128};\n",
        r#"
/// Formats a `SemiVal` for differential comparison.
fmt_sv(v: SemiVal) -> Utf8String = match v {
  #tropU64Fin(x) -> "u:" ++ int_dec_str(x),
  #tropU64Inf -> "u:inf",
  #tropI64NegInf -> "i:-inf",
  #tropI64Fin(x) -> "i:" ++ int_dec_str(x),
  #tropI64Overflow -> "i:ovf",
  #tropI64Inf -> "i:inf",
  _ -> "other",
};

/// Solves TropicalU64 + TropicalI64 overflow/neg-cycle systems and returns formatted results.
probe_newton() -> Utf8String = {
  s0 = newton_poly_system_new(#tropicalU64);
  e0 = poly_expr_with_term(
    poly_expr_with_term(newton_poly_expr_new(), newton_poly_term_constant(#tropU64Fin(5))),
    newton_poly_term_new(#tropU64Fin(1), [PolyVar(id: 1)]),
  );
  e1 = poly_expr_with_term(
    poly_expr_with_term(newton_poly_expr_new(), newton_poly_term_constant(#tropU64Fin(2))),
    newton_poly_term_new(#tropU64Fin(4), [PolyVar(id: 0)]),
  );
  s1 = poly_system_add_equation(s0, e0).sys;
  s2 = poly_system_add_equation(s1, e1).sys;
  u_str = match newton_solve(s2, newton_default_config()) {
    #overflow -> "err",
    #invalidConfig(_) -> "err",
    #invalidVar(_, _) -> "err",
    #sccDimExceeded(_, _) -> "err",
    #matrixDimMismatch(_, _) -> "err",
    out -> {
      a = out.values[0] else #outOfBounds -> #tropU64Inf;
      b = out.values[1] else #outOfBounds -> #tropU64Inf;
      fmt_sv(a) ++ "," ++ fmt_sv(b)
    },
  };
  k_str = match newton_solve_kleene_naive(s2, 64) {
    #overflow -> "err",
    #invalidConfig(_) -> "err",
    #invalidVar(_, _) -> "err",
    #sccDimExceeded(_, _) -> "err",
    #matrixDimMismatch(_, _) -> "err",
    out -> {
      a = out.values[0] else #outOfBounds -> #tropU64Inf;
      b = out.values[1] else #outOfBounds -> #tropU64Inf;
      fmt_sv(a) ++ "," ++ fmt_sv(b)
    },
  };
  sel_str = match newton_solve_selective_superior(s2) {
    #overflow -> "err",
    #invalidConfig(_) -> "err",
    #invalidVar(_, _) -> "err",
    #sccDimExceeded(_, _) -> "err",
    #matrixDimMismatch(_, _) -> "err",
    vals -> {
      a = vals[0] else #outOfBounds -> #tropU64Inf;
      b = vals[1] else #outOfBounds -> #tropU64Inf;
      fmt_sv(a) ++ "," ++ fmt_sv(b)
    },
  };
  mat0: [SemiVal] = [
    #tropI64Inf, #tropI64Fin(9223372036854775807), #tropI64Inf,
    #tropI64Inf, #tropI64Inf, #tropI64Fin(1),
    #tropI64Inf, #tropI64Inf, #tropI64Inf,
  ];
  ovf_str = match exact_kleene_star_matrix_tropical_i128(mat0, 3, #tropicalI64) {
    #overflow -> "err_ovf",
    #invalidConfig(_) -> "err",
    #invalidVar(_, _) -> "err",
    #sccDimExceeded(_, _) -> "err",
    #matrixDimMismatch(_, _) -> "err",
    ms -> fmt_sv(ms[2] else #outOfBounds -> #tropI64Inf),
  };
  ovf2 = match newton_kleene_star_matrix(mat0, 3, #tropicalI64) {
    #overflow -> "err_ovf",
    #invalidConfig(_) -> "err",
    #invalidVar(_, _) -> "err",
    #sccDimExceeded(_, _) -> "err",
    #matrixDimMismatch(_, _) -> "err",
    ms -> fmt_sv(ms[2] else #outOfBounds -> #tropI64Inf),
  };
  ovf_eq = if ovf_str == ovf2 then ovf_str else "mismatch";
  ns0 = newton_poly_system_new(#tropicalI64);
  ne0 = poly_expr_with_term(
    poly_expr_with_term(newton_poly_expr_new(), newton_poly_term_constant(#tropI64Fin(0))),
    newton_poly_term_new(#tropI64Fin(-1), [PolyVar(id: 0)]),
  );
  ns1 = poly_system_add_equation(ns0, ne0).sys;
  neg_str = match newton_solve(ns1, newton_default_config()) {
    #overflow -> "err",
    #invalidConfig(_) -> "err",
    #invalidVar(_, _) -> "err",
    #sccDimExceeded(_, _) -> "err",
    #matrixDimMismatch(_, _) -> "err",
    out -> fmt_sv(out.values[0] else #outOfBounds -> #tropI64Inf),
  };
  u_str ++ "|" ++ k_str ++ "|" ++ sel_str ++ "|" ++ ovf_eq ++ "|" ++ neg_str
};
"#,
    );
    let oracle = Oracle::compile("core_newton", &glue, &["probe_newton"])?;
    let expected = format!(
        "u:{},u:{}|u:{},u:{}|u:{},u:{}|i:ovf|i:-inf",
        match u_newt[0] {
            TropicalU64::Finite(x) => x,
            TropicalU64::Inf => 0,
        },
        match u_newt[1] {
            TropicalU64::Finite(x) => x,
            TropicalU64::Inf => 0,
        },
        match u_kl[0] {
            TropicalU64::Finite(x) => x,
            TropicalU64::Inf => 0,
        },
        match u_kl[1] {
            TropicalU64::Finite(x) => x,
            TropicalU64::Inf => 0,
        },
        match u_sel[0] {
            TropicalU64::Finite(x) => x,
            TropicalU64::Inf => 0,
        },
        match u_sel[1] {
            TropicalU64::Finite(x) => x,
            TropicalU64::Inf => 0,
        },
    );
    assert_eq!(oracle.call_str("probe_newton", &[])?, expected);
    Ok(())
}

#[test]
fn bilinear_lower_parity_mutation_negative_control_and_4way_elf() -> TestRes {
    let certs = [
        gauss_complex_cert(),
        de_groote_quat_8mul_cert(),
        karatsuba_2limb_cert(),
        toom_cook_3way_cert(),
        strassen_winograd_2x2_cert(),
    ];
    let rust_digs: Vec<String> = certs
        .iter()
        .map(|c| bilinear_cert_digest(c).to_hex())
        .collect();
    let rust_eval = eval_bilinear_cert_exact(
        &certs[0],
        &[Int::from(3), Int::from(5)],
        &[Int::from(7), Int::from(-2)],
    )?;
    let pol = BilinearLoweringPolicy::standard(64, false);
    let dec_mod = verify_and_lower_bilinear(
        BilinearSchemeKind::StrassenWinograd2x2,
        &AlgebraicCarrier::ModRing { modulus: 17 },
        128,
        &pol,
    )?;
    let dec_small = verify_and_lower_bilinear(
        BilinearSchemeKind::StrassenWinograd2x2,
        &AlgebraicCarrier::ExactInt,
        16,
        &pol,
    )?;
    let err_one = verify_and_lower_bilinear(
        BilinearSchemeKind::StrassenWinograd2x2,
        &AlgebraicCarrier::ExactInt,
        1,
        &pol,
    );
    assert!(err_one.is_err());

    let rust_mod_hex = match dec_mod {
        zed_opt::BilinearLoweringDecision::LowerToScheme {
            decision_digest, ..
        } => hex(&decision_digest),
        _ => return Err("expected LowerToScheme for n=128".into()),
    };
    let rust_small_hex = match dec_small {
        zed_opt::BilinearLoweringDecision::KeepSchoolbook {
            decision_digest, ..
        } => hex(&decision_digest),
        _ => return Err("expected KeepSchoolbook for n=16".into()),
    };

    let glue = wrap_glue(
        "import num.error.{int_dec_str};\n\
         import opt.bilinear_lower.{bilinear_de_groote_quat_8mul_cert, bilinear_eval_cert_exact, \
           bilinear_gauss_complex_cert, bilinear_karatsuba_2limb_cert, bilinear_standard_policy, \
           bilinear_strassen_winograd_2x2_cert, bilinear_toom_cook_3way_cert, \
           bilinear_verify_and_lower};\n\
         import verify.bilinear.{bilinear_digest};\n",
        r#"
/// Verifies all 5 checked-in bilinear certs, exact evaluation, ModRing lowering, crossover, and size<2 rejection.
probe_bilinear() -> Utf8String = {
  c0 = bilinear_gauss_complex_cert();
  c1 = bilinear_de_groote_quat_8mul_cert();
  c2 = bilinear_karatsuba_2limb_cert();
  c3 = bilinear_toom_cook_3way_cert();
  c4 = bilinear_strassen_winograd_2x2_cert();
  ev = match bilinear_eval_cert_exact(c0, [3, 5], [7, -2]) {
    #certVerification(_) -> "ev_err",
    #fpTaylorVerification(_) -> "ev_err",
    #ringIncompatibility(_, _) -> "ev_err",
    #strictFloatForbidden(_) -> "ev_err",
    #approxFloatUnsupportedScheme(_) -> "ev_err",
    #unsupportedFloatFormat(_) -> "ev_err",
    #budgetBelowUnitRoundoff(_) -> "ev_err",
    #cryptosafeApproxForbidden -> "ev_err",
    #complexityFloorViolation(_) -> "ev_err",
    #invalidProblemSize(_) -> "ev_err",
    ys -> int_dec_str(ys[0] else #outOfBounds -> 0) ++ "," ++ int_dec_str(ys[1] else #outOfBounds -> 0),
  };
  pol = bilinear_standard_policy(64, false);
  d_mod = match bilinear_verify_and_lower(#strassenWinograd2x2, #modRing(17), 128, pol) {
    #lowerToScheme(d) -> "lower:" ++ d.decision_digest.to_hex,
    #keepSchoolbook(_) -> "school",
    _ -> "err",
  };
  d_sm = match bilinear_verify_and_lower(#strassenWinograd2x2, #exactInt, 16, pol) {
    #lowerToScheme(_) -> "lower",
    #keepSchoolbook(d) -> "school:" ++ d.decision_digest.to_hex,
    _ -> "err",
  };
  d_one = match bilinear_verify_and_lower(#strassenWinograd2x2, #exactInt, 1, pol) {
    #invalidProblemSize(1) -> "rej1",
    _ -> "bad1",
  };
  bilinear_digest(c0).to_hex ++ "|" ++ bilinear_digest(c1).to_hex ++ "|"
    ++ bilinear_digest(c2).to_hex ++ "|" ++ bilinear_digest(c3).to_hex ++ "|"
    ++ bilinear_digest(c4).to_hex ++ "|" ++ ev ++ "|" ++ d_mod ++ "|" ++ d_sm ++ "|" ++ d_one
};
"#,
    );
    let expected = format!(
        "{}|{}|{}|{}|{}|{},{}|lower:{rust_mod_hex}|school:{rust_small_hex}|rej1",
        rust_digs[0],
        rust_digs[1],
        rust_digs[2],
        rust_digs[3],
        rust_digs[4],
        rust_eval[0],
        rust_eval[1],
    );
    let oracle = Oracle::compile("core_bilinear", &glue, &["probe_bilinear"])?;
    assert_eq!(oracle.call_str("probe_bilinear", &[])?, expected);

    // Live `.zed`-source mutation negative control #1: flip crossover guard in `bilinear_lower/lower.zed`.
    let ws_mut = StagedWorkspace::new("core_bilinear_mut")?;
    ws_mut.mutate(
        "bilinear_lower/lower.zed",
        "if is_strassen && problem_size < policy.strassen_crossover_n {",
        "if is_strassen && problem_size > policy.strassen_crossover_n {",
    )?;
    let mut_oracle =
        Oracle::compile_with_ws("core_bilinear_mut", ws_mut, &glue, &["probe_bilinear"])?;
    let mut_out = mut_oracle.call_str("probe_bilinear", &[])?;
    assert_ne!(
        mut_out, expected,
        "mutation negative control #1 failed: mutated bilinear crossover still matched Rust!"
    );
    assert!(
        mut_out.contains("|school|") || mut_out.contains("|lower|"),
        "expected inverted crossover decision in mutated output, got `{mut_out}`"
    );

    // 4-Way Stripped AOT ELF Probe #1: focused `opt.bilinear_lower.templates` + `opt.fold_plan` (< 1 MB).
    let four_way_src = r#"//! 4-way differential probe #1 for `opt.bilinear_lower.templates` and `opt.fold_plan`.
import opt.bilinear_lower.templates.{eval_bilinear_cert_exact};
import opt.bilinear_lower.templates_data.{gauss_complex_cert};
import opt.fold_plan.{fold_plan_new};

/// Verifies `gauss_complex_cert` exact evaluation and `fold_plan_new`, returning `42`.
main() -> int {
  ok_plan = match fold_plan_new(#add, #int, #auto, #bitIdentical) {
    #unsupportedCombiner(_, _) -> false,
    #policyRejected(_, _, _, _) -> false,
    #carrierMismatch(_, _) -> false,
    p -> p.spec.props.exact && p.spec.props.associative,
  };
  ok_bi = match eval_bilinear_cert_exact(gauss_complex_cert(), [3, 5], [7, -2]) {
    #certVerification(_) -> false,
    #fpTaylorVerification(_) -> false,
    #ringIncompatibility(_, _) -> false,
    #strictFloatForbidden(_) -> false,
    #approxFloatUnsupportedScheme(_) -> false,
    #unsupportedFloatFormat(_) -> false,
    #budgetBelowUnitRoundoff(_) -> false,
    #cryptosafeApproxForbidden -> false,
    #complexityFloorViolation(_) -> false,
    #invalidProblemSize(_) -> false,
    ys -> (ys[0] else #outOfBounds -> 0) == 31 && (ys[1] else #outOfBounds -> 0) == 29,
  };
  if ok_plan && ok_bi then 42 else 0
}
"#;
    assert_4way_and_elf("opt_4way_bilinear_fold_plan", four_way_src, "42")?;
    Ok(())
}
