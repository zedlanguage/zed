//! Rust-to-Zed differential parity for the leaf proof, algebra, numeric, and discharge subsystems
//! of `zed/selfhost/verify/`: `grade`, `codec`, `linear`, `farkas`, `bilinear`, `cost_cert`,
//! `fptaylor`, `proof_kernel`, `tactics`, and `discharge`, plus a `.zed` mutation negative control
//! and a 4-way stripped AOT ELF (< 1 MB) audit.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_verify/corpus.rs"]
mod corpus;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_verify/helpers.rs"]
mod helpers;

use corpus::{Oracle, bytes_val, hex, wrap_glue};
use helpers::{StagedWorkspace, TestRes, assert_4way_and_elf};
use zed_hash::{Domain, Hasher};
use zed_intern::Interner;
use zed_intern::SymId;
use zed_num::{Int, Rat};
use zed_verify::{
    BilinearCert, BinOp, CaseArm, CaseDomain, CostBoundsSummary, CostCert, CostClaim,
    CostClaimKind, CostExpr, DischargeConfig, DischargeRequest, ErrorBudget, FactorEntry,
    FarkasCert, FarkasStep, FixedFormat, FpFormat, FpNode, FpOp, FpTaylorDag, Grade, LawContext,
    LinearIneq, LinearProblem, LinearWitness, MemoryContract, ObligationBinder, OmegaWorkBudget,
    ProofExpr, ProofKernel, ProofTerm, ProofVal, RatInterval, SizeVar, TensorEntry, VarDomain,
    bilinear_cert_digest, certify_fptaylor, cost_cert_digest, dag_digest, discharge_obligation,
    encode_bilinear_cert, encode_cost_cert, encode_fptaylor_cert, encode_linear_witness,
    encode_proof_term, fixed_container_bits, fptaylor_cert_digest, linear_witness_digest,
    proof_artifact_digest, proof_term_digest, prove_presburger_with_kernel, stirling_second_kind,
    strassen_winograd_2x2_cert, verify_bilinear_cert, verify_cost_cert, verify_farkas,
    verify_fptaylor_cert, verify_hash_chain,
};
use zed_zir::{NodeId, ZirGraph, ZirNode, ZirOp, ZirRegion};

fn i(v: i64) -> Int {
    Int::from(v)
}

fn r(n: i64, d: i64) -> Rat {
    Rat::new(i(n), i(d)).unwrap_or_else(|_| Rat::zero())
}

#[test]
fn farkas_linear_grade_and_codec_differential_parity() -> TestRes {
    // Valid Gomory-Chvatal entailment + infeasible + adversarial tampered cert.
    let prob = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![
            LinearIneq::from_pairs(&[(0, 2)], 5),
            LinearIneq::from_pairs(&[(0, -2)], -5),
        ],
        goal: None,
    };
    let good_cert = FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::gomory_cut(0, i(2)),
            FarkasStep::Premise(1),
            FarkasStep::gomory_cut(2, i(2)),
            FarkasStep::add_scaled(i(1), 1, i(1), 3),
        ],
    };
    let good_w = LinearWitness {
        problem: prob.clone(),
        cert: good_cert.clone(),
    };
    let mut bad_cert = good_cert.clone();
    bad_cert.steps.pop();
    let bad_w = LinearWitness {
        problem: prob,
        cert: bad_cert,
    };
    let mut non_div = good_w.clone();
    non_div.cert.steps[1] = FarkasStep::gomory_cut(0, i(3));

    let good_bytes = encode_linear_witness(&good_w);
    let bad_bytes = encode_linear_witness(&bad_w);
    let non_div_bytes = encode_linear_witness(&non_div);
    let mut corrupt = good_bytes.clone();
    let last_idx = corrupt.len().saturating_sub(1);
    corrupt[last_idx] ^= 0xFF;

    let glue = wrap_glue(
        "import verify.cert_codec.{decode_linear_witness};\n\
         import verify.cert_codec_enc.{linear_witness_digest};\n\
         import verify.farkas.{verify_farkas};\n\
         import verify.grade.{HashChainStep, verify_hash_chain};\n\
         import zir.rc_plan.{ZirGraph, ZirNode, ZirRegion, zir_graph_content_address};\n",
        r#"
/// Decodes and replays a `LinearWitness` binary payload.
probe_linear(bs: [int]) -> Utf8String = match decode_linear_witness(bs) {
  #err(_) -> "dec_err",
  #ok(w) -> match verify_farkas(w.problem, w.cert) {
    #ok(#infeasible) -> "infeasible:" ++ linear_witness_digest(w).to_hex,
    #ok(#entailsGoal) -> "entails:" ++ linear_witness_digest(w).to_hex,
    #err(#notContradiction) -> "err:not_contra",
    #err(#cutNotDivisible(_, _)) -> "err:cut_not_div",
    #err(_) -> "err:other",
  },
};

/// Exercises `verify_hash_chain` on valid and broken `ZirGraph` chains.
probe_chain() -> Utf8String = {
  g1 = ZirGraph(regions: [ZirRegion(nodes: [ZirNode(op: #constI64(1), inputs: [])], result: #some(0))]);
  g2 = ZirGraph(regions: [ZirRegion(nodes: [ZirNode(op: #constI64(2), inputs: [])], result: #some(0))]);
  a1 = zir_graph_content_address(g1);
  a2 = zir_graph_content_address(g2);
  r1 = match verify_hash_chain(g1, g2, [HashChainStep(from: a1, to: a2)]) { #hcOk(#proved) -> "ok", _ -> "bad" };
  r2 = match verify_hash_chain(g1, g2, []) { #hcErr(#finalHashMismatch) -> "fin", _ -> "bad" };
  r1 ++ "|" ++ r2 ++ "|" ++ a1.to_hex
};
"#,
    );
    let oracle = Oracle::compile("proofs_farkas", &glue, &["probe_linear", "probe_chain"])?;
    assert_eq!(
        oracle.call_str("probe_linear", &[bytes_val(&good_bytes)])?,
        format!("infeasible:{}", linear_witness_digest(&good_w).to_hex())
    );
    assert!(verify_farkas(&good_w.problem, &good_w.cert).is_ok());
    assert!(verify_farkas(&bad_w.problem, &bad_w.cert).is_err());
    assert_eq!(
        oracle.call_str("probe_linear", &[bytes_val(&bad_bytes)])?,
        "err:not_contra"
    );
    assert!(verify_farkas(&non_div.problem, &non_div.cert).is_err());
    assert_eq!(
        oracle.call_str("probe_linear", &[bytes_val(&non_div_bytes)])?,
        "err:cut_not_div"
    );
    assert_eq!(
        oracle.call_str("probe_linear", &[bytes_val(&corrupt)])?,
        "dec_err"
    );

    let g1 = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![ZirNode {
                op: ZirOp::ConstI64(1),
                inputs: vec![],
            }],
            result: Some(NodeId(0)),
        }],
    };
    let g2 = ZirGraph {
        regions: vec![ZirRegion {
            nodes: vec![ZirNode {
                op: ZirOp::ConstI64(2),
                inputs: vec![],
            }],
            result: Some(NodeId(0)),
        }],
    };
    assert_eq!(
        verify_hash_chain(&g1, &g2, &[(g1.content_address(), g2.content_address())]),
        Ok(Grade::Proved)
    );
    assert_eq!(
        oracle.call_str("probe_chain", &[])?,
        format!("ok|fin|{}", g1.content_address().to_hex())
    );
    Ok(())
}

#[test]
fn bilinear_cost_cert_and_fptaylor_differential_parity() -> TestRes {
    // 1. Bilinear: valid Strassen-Winograd 2x2 + adversarial tampered entry.
    let strassen = strassen_winograd_2x2_cert();
    let strassen_wire = encode_bilinear_cert(&strassen);
    let mut bad_bi: BilinearCert = strassen.clone();
    bad_bi.target[0].value = i(99);
    let bad_bi_wire = encode_bilinear_cert(&bad_bi);
    assert!(verify_bilinear_cert(&strassen).is_ok());
    assert!(verify_bilinear_cert(&bad_bi).is_err());

    // 2. CostCert: valid O(n) vs adversarial impossible O(1) claim.
    let subj = Hasher::hash_str(Domain::Cert, "cost-subject");
    let n_expr = CostExpr::var(SizeVar::Param(0));
    let c_expr = CostExpr::constant(1);
    let summary = CostBoundsSummary {
        work_lb: n_expr.clone(),
        work_ub: n_expr.clone(),
        depth_ub: c_expr.clone(),
        alloc_bytes_ub: CostExpr::zero(),
        stack_bytes_ub: 64,
        fused: true,
        preallocated_bytes: None,
    };
    let good_cost = CostCert {
        subject_digest: subj,
        summary,
        work_claim: Some(CostClaim {
            kind: CostClaimKind::BigO,
            bound: n_expr,
        }),
        depth_claim: Some(CostClaim {
            kind: CostClaimKind::AtMost,
            bound: c_expr.clone(),
        }),
        memory_contract: MemoryContract {
            noalloc: true,
            preallocated_bytes: None,
            fused: true,
            stack_bytes_limit: Some(128),
        },
        unit_cost_required: true,
        super_linearithmic_reason: None,
    };
    let mut bad_cost = good_cost.clone();
    bad_cost.work_claim = Some(CostClaim {
        kind: CostClaimKind::BigO,
        bound: c_expr,
    });
    assert!(verify_cost_cert(&good_cost).is_ok());
    assert!(verify_cost_cert(&bad_cost).is_err());
    let good_cost_wire = encode_cost_cert(&good_cost);
    let bad_cost_wire = encode_cost_cert(&bad_cost);

    // 3. FpTaylor: valid add DAG + RPR-7 fixed container bits + tampered cert.
    let iv = RatInterval::new(r(1, 1), r(2, 1)).ok_or("invalid RatInterval")?;
    let mut dag = FpTaylorDag::new();
    let n0 = dag.push(FpNode::new(
        FpOp::Input {
            index: 0,
            domain: iv.clone(),
        },
        FpFormat::F64,
    ));
    let n1 = dag.push(FpNode::new(
        FpOp::Input {
            index: 1,
            domain: iv,
        },
        FpFormat::F64,
    ));
    let _ = dag.push(FpNode::new(FpOp::Add(n0, n1), FpFormat::F64));
    let fp_cert = certify_fptaylor(&dag, ErrorBudget::Abs(r(1, 1_000_000)))?;
    assert_eq!(verify_fptaylor_cert(&dag, &fp_cert)?, Grade::Proved);
    let fp_wire = encode_fptaylor_cert(&fp_cert);
    let mut bad_fp = fp_cert.clone();
    bad_fp.total_abs_error = r(0, 1);
    assert!(verify_fptaylor_cert(&dag, &bad_fp).is_err());
    let bad_fp_wire = encode_fptaylor_cert(&bad_fp);

    let glue = wrap_glue(
        "import verify.bilinear.{bilinear_decode, bilinear_digest, verify_bilinear_cert};\n\
         import verify.codec_int.{rat_new_zed};\n\
         import verify.cost_cert.{cost_decode, cost_digest, cost_verify};\n\
         import verify.fptaylor.{ErrorBudget, FpFormat, FpNode, FpTaylorDag, \
           dag_digest, decode_fptaylor_cert, fixed_container_bits, fp_node_new, \
           fp_taylor_dag_new, fp_taylor_dag_push, fptaylor_cert_digest, int_container_bits, \
           verify_fptaylor_cert};\n\
         import verify.fptaylor.format.{FixedFormat};\n\
         import verify.fptaylor.interval_base.{RatInterval, rat_iv_new};\n\
         import verify.fptaylor.model.{FpBinOp, FpInputOp};\n\
         import num.rat.{rat_zero};\n",
        r#"
/// Decodes and verifies a `BilinearCert` wire payload.
probe_bi(bs: [int]) -> Utf8String = match bilinear_decode(bs) {
  #err(_) -> "dec_err",
  #ok(c) -> match verify_bilinear_cert(c) {
    #ok(rep) -> "ok:" ++ bilinear_digest(c).to_hex,
    #err(_) -> "err",
  },
};

/// Decodes and verifies a `CostCert` wire payload.
probe_cost(bs: [int]) -> Utf8String = match cost_decode(bs) {
  #err(_) -> "dec_err",
  #ok(c) -> match cost_verify(c) {
    #ok(_) -> "ok:" ++ cost_digest(c).to_hex,
    #err(_) -> "err",
  },
};

/// Builds the matching `x + y` DAG and verifies an `FpTaylorCert` wire payload.
probe_fp(bs: [int]) -> Utf8String = {
  r1 = rat_new_zed(1, 1) else #divByZero -> rat_zero();
  r2 = rat_new_zed(2, 1) else #divByZero -> rat_zero();
  iv = match rat_iv_new(r1, r2) { #some(v) -> v, #none -> RatInterval(lo: r1, hi: r1) };
  fmt: FpFormat = #fmtF64;
  d0 = fp_taylor_dag_new();
  d1 = fp_taylor_dag_push(d0, fp_node_new(#opInput(FpInputOp(index: 0, domain: iv)), fmt)).dag;
  d2 = fp_taylor_dag_push(d1, fp_node_new(#opInput(FpInputOp(index: 1, domain: iv)), fmt)).dag;
  d3 = fp_taylor_dag_push(d2, fp_node_new(#opAdd(FpBinOp(a: 0, b: 1)), fmt)).dag;
  c_bits = match fixed_container_bits(FixedFormat(int_bits: 16, frac_bits: 16, signed: true)) {
    #none -> 0,
    #some(c) -> int_container_bits(c),
  };
  match decode_fptaylor_cert(bs) {
    #err(_) -> "dec_err",
    #ok(cert) -> match verify_fptaylor_cert(d3, cert) {
      #ok(#proved) -> "ok:" ++ dag_digest(d3).to_hex ++ ":" ++ fptaylor_cert_digest(cert).to_hex ++ ":" ++ if c_bits == 32 then "32" else "0",
      #ok(_) -> "weak",
      #err(_) -> "err",
    },
  }
};
"#,
    );
    let oracle = Oracle::compile("proofs_alg", &glue, &["probe_bi", "probe_cost", "probe_fp"])?;
    assert_eq!(
        oracle.call_str("probe_bi", &[bytes_val(&strassen_wire)])?,
        format!("ok:{}", bilinear_cert_digest(&strassen).to_hex())
    );
    assert_eq!(
        oracle.call_str("probe_bi", &[bytes_val(&bad_bi_wire)])?,
        "err"
    );
    assert_eq!(
        oracle.call_str("probe_cost", &[bytes_val(&good_cost_wire)])?,
        format!("ok:{}", cost_cert_digest(&good_cost).to_hex())
    );
    assert_eq!(
        oracle.call_str("probe_cost", &[bytes_val(&bad_cost_wire)])?,
        "err"
    );
    let rust_bits = fixed_container_bits(FixedFormat {
        int_bits: 16,
        frac_bits: 16,
        signed: true,
    })
    .map_or(0, |c| c.bits());
    assert_eq!(rust_bits, 32);
    assert_eq!(
        oracle.call_str("probe_fp", &[bytes_val(&fp_wire)])?,
        format!(
            "ok:{}:{}:32",
            dag_digest(&dag).to_hex(),
            fptaylor_cert_digest(&fp_cert).to_hex()
        )
    );
    assert_eq!(
        oracle.call_str("probe_fp", &[bytes_val(&bad_fp_wire)])?,
        "err"
    );
    Ok(())
}

#[test]
fn proof_kernel_tactics_omega_and_discharge_differential_parity() -> TestRes {
    let mut interner = Interner::new();
    let x = interner.intern("x");
    // Valid Rung-2 Presburger integer obligation requiring Gomory-Chvatal cut: `2*x >= 3 => x >= 2`.
    let hyps = vec![ProofExpr::le(
        ProofExpr::int_lit(3),
        ProofExpr::binary(BinOp::Mul, ProofExpr::int_lit(2), ProofExpr::var(x)),
    )];
    let goal = ProofExpr::le(ProofExpr::int_lit(2), ProofExpr::var(x));
    let ctx = LawContext::new();
    let omega_res =
        prove_presburger_with_kernel(&ctx, &[x], &hyps, &goal, OmegaWorkBudget::DEFAULT)?;
    let (rust_term_hex, rust_thm_hex) = match omega_res {
        zed_verify::KernelOmegaOutcome::Proved {
            theorem,
            proof_term,
            ..
        } => {
            let wire = encode_proof_term(&proof_term);
            assert_eq!(
                ProofKernel::verify(&ctx, &theorem.prop().clone(), &proof_term)?.digest(),
                theorem.digest()
            );
            (hex(&wire), theorem.digest().to_hex())
        }
        other => return Err(format!("expected Proved from Omega, got {other:?}").into()),
    };

    // RPR-1 negative control: inverted IntRange (lo > hi) MUST be rejected by both Rust and Zed.
    let bad_case_term = ProofTerm::Cases {
        on: Box::new(ProofExpr::var(x)),
        domain: CaseDomain::IntRange { lo: i(5), hi: i(2) },
        arms: vec![CaseArm {
            value: ProofVal::Int(i(5)),
            proof: ProofTerm::Eval {
                domains: vec![],
                max_points: 1,
            },
        }],
    };
    let bad_case_wire = encode_proof_term(&bad_case_term);
    assert!(ProofKernel::verify(&ctx, &ProofExpr::bool_lit(true), &bad_case_term).is_err());

    // Repeated-squaring bigint DoS negative control: MUST fail closed in both Rust and selfhost Zed.
    let mut sq_goal = ProofExpr::eq(ProofExpr::var(SymId(120)), ProofExpr::var(SymId(120)));
    for k in (1..=20u32).rev() {
        let prev = ProofExpr::var(SymId(100 + k - 1));
        sq_goal = ProofExpr::Let {
            name: SymId(100 + k),
            value: Box::new(ProofExpr::binary(BinOp::Mul, prev.clone(), prev)),
            body: Box::new(sq_goal),
        };
    }
    sq_goal = ProofExpr::Let {
        name: SymId(100),
        value: Box::new(ProofExpr::int_lit(2)),
        body: Box::new(sq_goal),
    };
    let sq_chain = ProofTerm::Chain {
        kind: zed_verify::ChainKind::Equality,
        claims: vec![
            ProofExpr::bool_lit(true),
            sq_goal,
            ProofExpr::bool_lit(true),
        ],
        steps: vec![
            ProofTerm::Eval {
                domains: vec![],
                max_points: 1,
            },
            ProofTerm::Eval {
                domains: vec![],
                max_points: 1,
            },
        ],
    };
    let sq_wire = encode_proof_term(&sq_chain);
    let t_eq_t = ProofExpr::eq(ProofExpr::bool_lit(true), ProofExpr::bool_lit(true));
    assert!(ProofKernel::verify(&ctx, &t_eq_t, &sq_chain).is_err());

    // Discharge Rung-2 Omega + Stirling second kind parity.
    let mut req = DischargeRequest::soundness(
        "omega_test",
        vec![ObligationBinder::new(x, zed_verify::BinderDomain::Int)],
        goal.clone(),
    );
    req.premises = hyps;
    req.law_ctx = Some(&ctx);
    let rust_verdict = discharge_obligation(&req, &DischargeConfig::default());
    assert!(rust_verdict.grade.is_proof_grade());
    let rust_art_hex = rust_verdict
        .witness_artifact
        .as_ref()
        .map(|a| proof_artifact_digest(a).to_hex())
        .ok_or("expected Rung-2 Omega witness_artifact on `2*x >= 3 => x >= 2`")?;
    let s52 = stirling_second_kind(5, 2);

    let glue = wrap_glue(
        "import intern.interner.{sym_id};\n\
         import hash.error.{hash_byte_to_hex};\n\
         import num.error.{int_dec_str};\n\
         import verify.discharge.{discharge_run, discharge_stirling_second_kind};\n\
         import verify.discharge.types_ops.{discharge_config_default, discharge_request_soundness, \
           obligation_binder_new};\n\
         import verify.proof_kernel.{kernel_decode_proof_term, kernel_encode_proof_term, \
           kernel_law_context_new, kernel_verify};\n\
         import verify.proof_kernel.context.{theorem_digest};\n\
         import verify.proof_kernel.expr.{expr_binary, expr_bool, expr_int, expr_le, expr_var};\n\
         import verify.proof_kernel.term_clone.{term_clone};\n\
         import verify.proof_kernel.term_ops.{term_eq};\n\
         import verify.proof_replay.codec.{proof_artifact_digest};\n\
         import verify.tactics.{tactics_default_budget, tactics_prove_with_kernel, tactics_verify_catalog};\n",
        r#"
/// Lowercase hex of a byte array.
bhex(bs: [int]) -> Utf8String = loop i {
  initial .out = "";
  while i < bs.len;
  out' = out ++ hash_byte_to_hex(bs[i] else #outOfBounds -> 0);
}.out;

/// Runs Omega + ProofKernel + term_clone/term_eq + bilinear catalog + Discharge Rung-2 Omega.
probe_omega_discharge(bad_case_wire: [int], sq_wire: [int]) -> Utf8String = {
  x = sym_id(0);
  hyps = [expr_le(expr_int(3), expr_binary(#mul, expr_int(2), expr_var(x)))];
  goal = expr_le(expr_int(2), expr_var(x));
  ctx = kernel_law_context_new();
  om = match tactics_prove_with_kernel(ctx, [x], hyps, goal, tactics_default_budget()) {
    #ok(#proved(thm, pt, _fc)) -> {
      eq_ok = term_eq(pt, term_clone(pt));
      wire = bhex(kernel_encode_proof_term(pt));
      if eq_ok then wire ++ "|" ++ theorem_digest(thm).to_hex else "clone_mismatch"
    },
    _ -> "omega_err",
  };
  rpr1 = match kernel_decode_proof_term(bad_case_wire) {
    #err(_) -> "dec_err",
    #ok(t) -> match kernel_verify(ctx, expr_bool(true), t) { #err(_) -> "rej", #ok(_) -> "bad_acc" },
  };
  dos1 = match kernel_decode_proof_term(sq_wire) {
    #err(_) -> "dec_err",
    #ok(t) -> match kernel_verify(ctx, expr_binary(#eq, expr_bool(true), expr_bool(true)), t) {
      #err(_) -> "rej",
      #ok(_) -> "bad_acc",
    },
  };
  cat = match tactics_verify_catalog() { #ok(xs) -> int_dec_str(xs.len), #err(_) -> "cat_err" };
  req0 = discharge_request_soundness("omega_test", [obligation_binder_new(x, #bdInt)], goal) with {
    premises = hyps,
    law_ctx = #lcSome(ctx),
  };
  v = discharge_run(req0, discharge_config_default());
  dis = match v.grade {
    #ogProved(_) -> match v.witness_artifact {
      #zpaSome(a) -> proof_artifact_digest(a).to_hex,
      #zpaNone -> "no_art",
    },
    _ -> "not_proved",
  };
  st = int_dec_str(discharge_stirling_second_kind(5, 2));
  om ++ "|" ++ rpr1 ++ "|" ++ dos1 ++ "|" ++ cat ++ "|" ++ dis ++ "|" ++ st
};
"#,
    );
    let oracle = Oracle::compile("proofs_omega", &glue, &["probe_omega_discharge"])?;
    assert_eq!(
        oracle.call_str(
            "probe_omega_discharge",
            &[bytes_val(&bad_case_wire), bytes_val(&sq_wire)],
        )?,
        format!("{rust_term_hex}|{rust_thm_hex}|rej|rej|5|{rust_art_hex}|{s52}")
    );
    Ok(())
}

#[test]
fn mutation_negative_control_farkas_and_4way_elf_proofs() -> TestRes {
    // 1. Real `.zed`-source mutation negative control on `verify/farkas.zed`: `x <= -2 => x <= -1`.
    let prob = LinearProblem {
        domains: vec![VarDomain::Int],
        premises: vec![LinearIneq::from_pairs(&[(0, 1)], -2)],
        goal: Some(LinearIneq::from_pairs(&[(0, 1)], -1)),
    };
    let witness = LinearWitness {
        problem: prob,
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::add_scaled(i(1), 0, i(1), 1),
            ],
        },
    };
    assert!(verify_farkas(&witness.problem, &witness.cert).is_ok());
    let wire = encode_linear_witness(&witness);
    let probe = wrap_glue(
        "import verify.cert_codec.{decode_linear_witness};\n\
         import verify.farkas.{verify_farkas};\n",
        "/// Returns `1` on `#entailsGoal`, `0` otherwise.\n\
         probe(bs: [int]) -> int = match decode_linear_witness(bs) {\n\
           #err(_) -> -1,\n\
           #ok(w) -> match verify_farkas(w.problem, w.cert) {\n\
             #ok(#entailsGoal) -> 1,\n\
             _ -> 0,\n\
           },\n\
         };\n",
    );
    let clean = Oracle::compile("farkas_mut_clean", &probe, &["probe"])?;
    assert_eq!(clean.call_int("probe", &[bytes_val(&wire)])?, 1);

    let ws_mut = StagedWorkspace::new("farkas_mut_bad")?;
    ws_mut.mutate(
        "farkas.zed",
        "if !ok_contra { #err(#notContradiction) }",
        "if ok_contra { #err(#notContradiction) }",
    )?;
    let mutated = Oracle::compile_with_ws("farkas_mut_bad", ws_mut, &probe, &["probe"])?;
    assert_eq!(mutated.call_int("probe", &[bytes_val(&wire)])?, 0);

    // 2. 4-Way Differential Parity + Stripped AOT ELF (< 1 MB) #1 (`bilinear` + `farkas`).
    let _ = proof_term_digest(&ProofTerm::Eval {
        domains: vec![],
        max_points: 1,
    });
    let expected_bi_dig = bilinear_cert_digest(&BilinearCert {
        dim_a: 1,
        dim_b: 1,
        dim_c: 1,
        rank_count: 1,
        scale: i(1),
        target: vec![TensorEntry::new(0, 0, 0, 1)],
        u: vec![FactorEntry::new(0, 0, 1)],
        v: vec![FactorEntry::new(0, 0, 1)],
        w: vec![FactorEntry::new(0, 0, 1)],
    })
    .to_hex();
    let entry_4way = r#"//! 4-way differential entry for core bilinear and Farkas verifiers.
import verify.bilinear.{bilinear_digest, verify_bilinear_cert};
import verify.bilinear.types.{BilinearCert, FactorEntry, TensorEntry};
import verify.farkas.{verify_farkas};
import verify.linear.{Combine, FarkasCert, LinearIneq, LinearProblem, LinearTerm, VarDomain};

/// Verifies a 1x1 bilinear cert and a 3-step Farkas entailment across all 4 backends.
main() -> Utf8String = {
  bi = BilinearCert(
    dim_a: 1,
    dim_b: 1,
    dim_c: 1,
    rank_count: 1,
    scale: 1,
    target: [TensorEntry(i: 0, j: 0, k: 0, value: 1)],
    u: [FactorEntry(rank: 0, index: 0, value: 1)],
    v: [FactorEntry(rank: 0, index: 0, value: 1)],
    w: [FactorEntry(rank: 0, index: 0, value: 1)],
  );
  b_out = match verify_bilinear_cert(bi) { #ok(_) -> bilinear_digest(bi).to_hex, #err(_) -> "bi_err" };
  dom: VarDomain = #intDom;
  prob = LinearProblem(
    domains: [dom],
    premises: [LinearIneq(terms: [LinearTerm(var: 0, coeff: 1)], bound: -2)],
    goal: #some(LinearIneq(terms: [LinearTerm(var: 0, coeff: 1)], bound: -1)),
  );
  cert = FarkasCert(steps: [#premise(0), #negatedGoal, #combine(Combine(w1: 1, r1: 0, w2: 1, r2: 1, divisor: #none))]);
  f_out = match verify_farkas(prob, cert) { #ok(#entailsGoal) -> "entails", _ -> "f_err" };
  b_out ++ "|" ++ f_out
};
"#;
    assert_4way_and_elf(
        "r8_selfhost_port_verify_4way_proofs",
        entry_4way,
        &format!("\"{expected_bi_dig}|entails\""),
    )?;
    Ok(())
}
