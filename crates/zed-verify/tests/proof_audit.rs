//! Zero-false-accept proof mutation audit across ALL shipped Ring-`R6`
//! certificate and proof-kernel kinds (`R6-03/tactics-audit`):
//! - `ProofKernel` (`>= 40` mutations)
//! - `FarkasCert` / Omega-produced (`>= 45` mutations)
//! - `BilinearCert` across ALL 5 catalog schemes (`>= 100` mutations)
//! - `DischargeVerdict` + Stirling + `BuildPolicy` (`>= 20` mutations)
//! - `FpTaylorCert` (`>= 30` mutations)
//! - `CostCert` (`>= 30` mutations)
//! - `TraceOrderCert` (`>= 25` mutations)
//! - `ZedProofArtifact` (`zed.proof --replay-only` + `zed.pins`, `>= 40` mutations)
//!
//! Asserts `total_mutations >= 250` and `false_accepts == 0`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_verify::{
    BILINEAR_CATALOG_PACKAGE, BinOp, BinderDomain, BuildPolicy, CaseArm, CaseDomain, Combine,
    CostBoundsSummary, CostCert, CostClaim, CostClaimKind, CostExpr, DischargeConfig,
    DischargeRequest, ErrorBudget, FarkasCert, FarkasStep, FpFormat, FpNode, FpOp, FpTaylorDag,
    Grade, KernelOmegaOutcome, LawContext, LawId, LinearIneq, LinearProblem, LinearWitness,
    MemoryContract, ObligationBinder, ObligationCategory, OmegaVerdict, OmegaWorkBudget,
    PROOF_KERNEL_VERSION, ProofCacheKey, ProofExpr, ProofKernel, ProofKernelReplayInput, ProofTerm,
    ProofVal, RatInterval, ReplayContext, SizeVar, StirlingCongruenceResult, TierAction,
    TraceOrderCert, TraceOrderReplayInput, VarDomain, WaiverKind, WaiverRecord, WitnessBlock,
    WitnessKind, ZedProofArtifact, all_bilinear_catalog_certs,
    build_bilinear_catalog_proof_artifact, certify_fptaylor, cost_cert_digest, dag_digest,
    decide_stirling_congruence, decode_bilinear_cert, decode_cost_cert, decode_fptaylor_cert,
    decode_linear_witness, decode_proof_artifact, decode_proof_artifact_text, decode_proof_term,
    decode_trace_order_cert, discharge_obligation, encode_bilinear_cert, encode_cost_cert,
    encode_fptaylor_cert, encode_linear_witness, encode_proof_artifact, encode_proof_artifact_text,
    encode_proof_term, encode_trace_order_cert, expr_digest, format_proof_pin,
    fptaylor_cert_digest, proof_artifact_digest, prove_presburger_linear,
    prove_presburger_with_kernel, verify_bilinear_cert, verify_cost_cert_with_subject,
    verify_farkas, verify_fptaylor_cert, verify_linear_witness, verify_proof_artifact_replay_only,
    verify_proof_pin, verify_trace_order_cert,
};
use zed_zir::{
    ConstVal, DdgEdgeRank, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ValueDdgRank, VersionRank,
    ZirModule, ZirType, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn tag_digest(label: &str) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("r6.proof_audit.test");
    h.write_str(label);
    h.finish()
}

fn flip_digest(d: Digest) -> Digest {
    let mut bytes = *d.as_bytes();
    bytes[0] ^= 0x01;
    Digest::from_bytes(bytes)
}

fn make_chain_problem(n: usize) -> LinearProblem {
    let mut premises = Vec::with_capacity(n);
    premises.push(LinearIneq::from_pairs(&[(0, -1)], -10));
    for i in 0..(n - 1) {
        premises.push(LinearIneq::from_pairs(
            &[(i as u32, 1), ((i + 1) as u32, -1)],
            0,
        ));
    }
    LinearProblem {
        domains: vec![VarDomain::Int; n],
        premises,
        goal: Some(LinearIneq::from_pairs(&[((n - 1) as u32, -1)], -10)),
    }
}

fn make_fptaylor_dag() -> Result<FpTaylorDag, Box<dyn Error>> {
    let mut dag = FpTaylorDag::new();
    let domain = RatInterval::new(Rat::from_int(Int::one()), Rat::from_int(Int::from(2)))
        .ok_or("bad interval")?;
    let x = dag.push(FpNode::new(FpOp::Input { index: 0, domain }, FpFormat::F64));
    let c = dag.push(FpNode::new(
        FpOp::Const(Rat::from_int(Int::from(3))),
        FpFormat::F64,
    ));
    let _sum = dag.push(FpNode::new(FpOp::Add(x, c), FpFormat::F64));
    Ok(dag)
}

fn make_cost_cert(subject_digest: Digest) -> CostCert {
    let n = CostExpr::var(SizeVar::Param(0));
    CostCert {
        subject_digest,
        unit_cost_required: true,
        summary: CostBoundsSummary {
            work_lb: CostExpr::constant(1),
            work_ub: CostExpr::constant(2).mul(&n).add(&CostExpr::constant(3)),
            depth_ub: CostExpr::constant(1),
            alloc_bytes_ub: CostExpr::zero(),
            stack_bytes_ub: 64,
            fused: true,
            preallocated_bytes: Some(128),
        },
        work_claim: Some(CostClaim {
            kind: CostClaimKind::BigO,
            bound: n,
        }),
        depth_claim: Some(CostClaim {
            kind: CostClaimKind::BigO,
            bound: CostExpr::constant(1),
        }),
        super_linearithmic_reason: None,
        memory_contract: MemoryContract {
            noalloc: true,
            preallocated_bytes: Some(128),
            fused: true,
            stack_bytes_limit: Some(256),
        },
    }
}

fn make_ranked_zir_module() -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_, body, params) = b.begin_function(
        interner.intern("inc"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_, one) = b.emit_const(body, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, out) = b.emit_prim(body, PrimOp::Add, &[params[0], one], int_f, sp)?;
    b.set_region_results(body, &[out])?;
    let mut module = b.finish();
    module.ddg_ranks = vec![
        ValueDdgRank::new(
            params[0],
            None,
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 0),
        ),
        ValueDdgRank::new(
            one,
            Some(params[0]),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 1),
        ),
        ValueDdgRank::new(
            out,
            Some(one),
            DdgEdgeRank::Tier1Static,
            VersionRank::new(0, 2),
        ),
    ];
    Ok((module, interner))
}

fn record(total: &mut usize, false_accepts: &mut usize, accepted: bool, label: &str) {
    *total += 1;
    if accepted {
        *false_accepts += 1;
        eprintln!("FALSE ACCEPT on mutation: {label}");
    }
}

fn mutate_bytes_sweep(
    bytes: &[u8],
    count: usize,
    total: &mut usize,
    false_accepts: &mut usize,
    label: &str,
    mut check: impl FnMut(&[u8]) -> bool,
) {
    let n = bytes.len();
    for i in 0..count {
        let mut mutated = bytes.to_vec();
        if i % 3 == 0 && n > 2 {
            mutated.truncate(1 + ((i * 7) % (n - 1)));
        } else {
            let pos = (i * 13 + 3) % n;
            mutated[pos] ^= 0x55u8.wrapping_add(i as u8);
            if mutated[pos] == bytes[pos] {
                mutated[pos] ^= 0x01;
            }
        }
        record(total, false_accepts, check(&mutated), label);
    }
}

fn audit_bilinear_mutations(total: &mut usize, false_accepts: &mut usize) -> TestRes {
    for (kind, base) in all_bilinear_catalog_certs() {
        let name = kind.name();
        for i in 0..base.u.len().min(4) {
            let mut m = base.clone();
            m.u[i].value = m.u[i].value.add(&Int::one());
            record(total, false_accepts, verify_bilinear_cert(&m).is_ok(), name);
        }
        for i in 0..base.v.len().min(4) {
            let mut m = base.clone();
            m.v[i].value = m.v[i].value.neg();
            record(total, false_accepts, verify_bilinear_cert(&m).is_ok(), name);
        }
        for i in 0..base.w.len().min(4) {
            let mut m = base.clone();
            m.w[i].value = m.w[i].value.add(&Int::from(2));
            record(total, false_accepts, verify_bilinear_cert(&m).is_ok(), name);
        }
        let mut m_t = base.clone();
        m_t.target[0].value = m_t.target[0].value.add(&Int::one());
        record(
            total,
            false_accepts,
            verify_bilinear_cert(&m_t).is_ok(),
            name,
        );
        let mut m_r = base.clone();
        m_r.rank_count = m_r.rank_count.saturating_sub(1);
        record(
            total,
            false_accepts,
            verify_bilinear_cert(&m_r).is_ok(),
            name,
        );
        let mut m_s = base.clone();
        m_s.scale = m_s.scale.add(&Int::one());
        record(
            total,
            false_accepts,
            verify_bilinear_cert(&m_s).is_ok(),
            name,
        );
        let mut m_s0 = base.clone();
        m_s0.scale = Int::zero();
        record(
            total,
            false_accepts,
            verify_bilinear_cert(&m_s0).is_ok(),
            name,
        );
        let mut m_d = base.clone();
        m_d.dim_a = 0;
        record(
            total,
            false_accepts,
            verify_bilinear_cert(&m_d).is_ok(),
            name,
        );
        let mut m_drop = base.clone();
        m_drop.w.pop();
        record(
            total,
            false_accepts,
            verify_bilinear_cert(&m_drop).is_ok(),
            name,
        );
        let bytes = encode_bilinear_cert(&base);
        mutate_bytes_sweep(&bytes, 6, total, false_accepts, name, |b| {
            decode_bilinear_cert(b).is_ok_and(|c| c != base && verify_bilinear_cert(&c).is_ok())
        });
    }
    Ok(())
}

fn audit_farkas_and_kernel_mutations(total: &mut usize, false_accepts: &mut usize) -> TestRes {
    let prob = make_chain_problem(8);
    let OmegaVerdict::Proved {
        cert: base_cert, ..
    } = prove_presburger_linear(&prob, OmegaWorkBudget::default())
    else {
        return Err("expected Proved".into());
    };
    let ok_f = |p: &LinearProblem, c: &FarkasCert| verify_farkas(p, c).is_ok();
    record(
        total,
        false_accepts,
        ok_f(&prob, &FarkasCert { steps: vec![] }),
        "farkas_empty",
    );
    let mut c_drop = base_cert.clone();
    c_drop.steps.pop();
    record(
        total,
        false_accepts,
        ok_f(&prob, &c_drop),
        "farkas_drop_last",
    );
    let mut c_prem = base_cert.clone();
    c_prem.steps[0] = FarkasStep::Premise(99);
    record(
        total,
        false_accepts,
        ok_f(&prob, &c_prem),
        "farkas_oob_prem",
    );
    let mut p_nogoal = prob.clone();
    p_nogoal.goal = None;
    record(
        total,
        false_accepts,
        ok_f(&p_nogoal, &base_cert),
        "farkas_missing_goal",
    );
    let mut p_rat = prob.clone();
    p_rat.domains[7] = VarDomain::Rat;
    record(
        total,
        false_accepts,
        ok_f(&p_rat, &base_cert),
        "farkas_rat_goal",
    );
    let mut p_weak = prob.clone();
    p_weak.premises[0].bound = Int::from(100);
    record(
        total,
        false_accepts,
        ok_f(&p_weak, &base_cert),
        "farkas_weaken_prem",
    );

    for (idx, step) in base_cert.steps.iter().enumerate() {
        if let FarkasStep::Combine(cb) = step {
            let final_mut = if idx + 1 == base_cert.steps.len() {
                Combine {
                    r2: cb.r1,
                    ..cb.clone()
                }
            } else {
                Combine {
                    divisor: Some(Int::from(7)),
                    ..cb.clone()
                }
            };
            for bad in [
                Combine {
                    w1: Int::zero(),
                    ..cb.clone()
                },
                Combine {
                    w2: Int::from(-1),
                    ..cb.clone()
                },
                Combine {
                    r1: idx as u32,
                    ..cb.clone()
                },
                Combine {
                    divisor: Some(Int::zero()),
                    ..cb.clone()
                },
                final_mut,
            ] {
                let mut m = base_cert.clone();
                m.steps[idx] = FarkasStep::Combine(bad);
                record(total, false_accepts, ok_f(&prob, &m), "farkas_combine");
            }
        }
    }
    let lw = LinearWitness {
        problem: prob,
        cert: base_cert.clone(),
    };
    let lw_bytes = encode_linear_witness(&lw);
    mutate_bytes_sweep(&lw_bytes, 15, total, false_accepts, "linear_bytes", |b| {
        decode_linear_witness(b).is_ok_and(|w| w != lw && verify_linear_witness(&w).is_ok())
    });

    let mut interner = Interner::new();
    let x = interner.intern("x");
    let y = interner.intern("y");
    let law_ctx = LawContext::new();
    let hyp = ProofExpr::binary(BinOp::Le, ProofExpr::var(x), ProofExpr::int_lit(5));
    let goal_ok = ProofExpr::binary(BinOp::Le, ProofExpr::var(x), ProofExpr::int_lit(10));
    let KernelOmegaOutcome::Proved {
        proof_term: ok_term,
        ..
    } = prove_presburger_with_kernel(
        &law_ctx,
        &[x],
        std::slice::from_ref(&hyp),
        &goal_ok,
        OmegaWorkBudget::default(),
    )?
    else {
        return Err("expected kernel proof".into());
    };
    let prop_ok = ProofExpr::binary(BinOp::Implies, hyp.clone(), goal_ok.clone());
    assert!(ProofKernel::verify(&law_ctx, &prop_ok, &ok_term).is_ok());

    for bad_rhs in [-10i64, 0, 1, 2, 3, 4] {
        let bad_prop = ProofExpr::binary(
            BinOp::Implies,
            hyp.clone(),
            ProofExpr::binary(BinOp::Le, ProofExpr::var(x), ProofExpr::int_lit(bad_rhs)),
        );
        record(
            total,
            false_accepts,
            ProofKernel::verify(&law_ctx, &bad_prop, &ok_term).is_ok(),
            "pk_bad_goal",
        );
    }
    let fake_domain = ProofTerm::Domain {
        var_map: vec![x],
        problem: Box::new(LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![LinearIneq::from_pairs(&[(0, 1)], 0)],
            goal: Some(LinearIneq::from_pairs(&[(0, 1)], -5)),
        }),
        cert: base_cert,
    };
    record(
        total,
        false_accepts,
        ProofKernel::verify(&law_ctx, &goal_ok, &fake_domain).is_ok(),
        "pk_unbound_prem",
    );
    for bad_n in 1..=5i64 {
        let false_eq = ProofExpr::eq(ProofExpr::int_lit(bad_n), ProofExpr::int_lit(bad_n + 1));
        record(
            total,
            false_accepts,
            ProofKernel::verify(
                &law_ctx,
                &false_eq,
                &ProofTerm::Eval {
                    domains: vec![],
                    max_points: 1,
                },
            )
            .is_ok(),
            "pk_false_eval",
        );
        record(
            total,
            false_accepts,
            ProofKernel::verify(
                &law_ctx,
                &false_eq,
                &ProofTerm::Use {
                    rule: LawId(bad_n as u32),
                    args: vec![],
                },
            )
            .is_ok(),
            "pk_unknown_law",
        );
        record(
            total,
            false_accepts,
            ProofKernel::verify(
                &law_ctx,
                &false_eq,
                &ProofTerm::Reflect {
                    sound: LawId(0),
                    formula: Box::new(false_eq.clone()),
                    formula_digest: expr_digest(&false_eq),
                },
            )
            .is_ok(),
            "pk_reflect_no_sound",
        );
    }
    let incomplete_cases = ProofTerm::Cases {
        on: Box::new(ProofExpr::var(y)),
        domain: CaseDomain::Bool,
        arms: vec![CaseArm {
            value: ProofVal::Bool(true),
            proof: ProofTerm::Eval {
                domains: vec![],
                max_points: 1,
            },
        }],
    };
    record(
        total,
        false_accepts,
        ProofKernel::verify(&law_ctx, &goal_ok, &incomplete_cases).is_ok(),
        "pk_incomplete_cases",
    );
    let assumed = ProofKernel::verify(
        &law_ctx,
        &goal_ok,
        &ProofTerm::Assume {
            why: "waiver".to_owned(),
        },
    )?;
    record(
        total,
        false_accepts,
        assumed.grade() >= Grade::Proved,
        "pk_assume_upgrade",
    );

    let pt_bytes = encode_proof_term(&ok_term);
    mutate_bytes_sweep(&pt_bytes, 18, total, false_accepts, "pt_bytes", |b| {
        decode_proof_term(b)
            .is_ok_and(|t| t != ok_term && ProofKernel::verify(&law_ctx, &prop_ok, &t).is_ok())
    });
    Ok(())
}

fn audit_discharge_fptaylor_cost_trace_artifact(
    total: &mut usize,
    false_accepts: &mut usize,
) -> TestRes {
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let cfg = DischargeConfig::default();
    let mut cubic_poly: BTreeMap<Vec<(u32, u32)>, Int> = BTreeMap::new();
    cubic_poly.insert(vec![(0, 3)], Int::one());
    cubic_poly.insert(vec![(0, 1)], Int::from(-1));
    for m in [4i64, 5, 7, 8, 9, 10, 11, 12] {
        let st = decide_stirling_congruence(&cubic_poly, &Int::from(m), &Int::zero(), &[x], 10_000);
        record(
            total,
            false_accepts,
            matches!(st, StirlingCongruenceResult::Proved),
            "stirling_false",
        );
    }
    for k in 1..=6i64 {
        let mut req = DischargeRequest::soundness(
            "false_law",
            vec![ObligationBinder::new(x, BinderDomain::Int)],
            ProofExpr::eq(
                ProofExpr::binary(BinOp::Add, ProofExpr::var(x), ProofExpr::int_lit(k)),
                ProofExpr::var(x),
            ),
        );
        record(
            total,
            false_accepts,
            discharge_obligation(&req, &cfg).is_proved(),
            "discharge_false",
        );
        req.waiver = Some(WaiverRecord {
            kind: WaiverKind::Assume,
            site: Span::synthetic(),
            reason: "bad".to_owned(),
        });
        let act = discharge_obligation(&req, &cfg)
            .policy_action(BuildPolicy::STRICT, ObligationCategory::SoundnessOrSafety);
        record(
            total,
            false_accepts,
            act != TierAction::Reject,
            "discharge_refuted_waiver",
        );
    }

    let dag = make_fptaylor_dag()?;
    let budget = ErrorBudget::Abs(Rat::new(Int::one(), Int::from(1_000_000_000))?);
    let fp_cert = certify_fptaylor(&dag, budget)?;
    assert!(verify_fptaylor_cert(&dag, &fp_cert).is_ok());
    let mut fp_d = fp_cert.clone();
    fp_d.dag_digest = flip_digest(fp_d.dag_digest);
    record(
        total,
        false_accepts,
        verify_fptaylor_cert(&dag, &fp_d).is_ok(),
        "fp_digest",
    );
    let mut fp_n = fp_cert.clone();
    fp_n.output_format = FpFormat::F32;
    record(
        total,
        false_accepts,
        verify_fptaylor_cert(&dag, &fp_n).is_ok(),
        "fp_format",
    );
    for d in [10i64, 100, 1_000, 10_000] {
        let mut m = fp_cert.clone();
        m.total_abs_error = m.total_abs_error.div(&Rat::from_int(Int::from(d)))?;
        record(
            total,
            false_accepts,
            verify_fptaylor_cert(&dag, &m).is_ok(),
            "fp_abs",
        );
        let mut m2 = fp_cert.clone();
        m2.first_order_error = m2.first_order_error.div(&Rat::from_int(Int::from(d)))?;
        record(
            total,
            false_accepts,
            verify_fptaylor_cert(&dag, &m2).is_ok(),
            "fp_fo",
        );
        let mut m3 = fp_cert.clone();
        m3.budget = ErrorBudget::Abs(Rat::zero());
        record(
            total,
            false_accepts,
            verify_fptaylor_cert(&dag, &m3).is_ok(),
            "fp_zero",
        );
    }
    let fp_bytes = encode_fptaylor_cert(&fp_cert);
    let fp_digest = fptaylor_cert_digest(&fp_cert);
    mutate_bytes_sweep(&fp_bytes, 16, total, false_accepts, "fp_bytes", |b| {
        decode_fptaylor_cert(b).is_ok_and(|c| {
            c == fp_cert
                || (fptaylor_cert_digest(&c) == fp_digest && verify_fptaylor_cert(&dag, &c).is_ok())
        })
    });

    let c_subj = tag_digest("cost_subject");
    let c_base = make_cost_cert(c_subj);
    assert!(verify_cost_cert_with_subject(&c_base, c_subj).is_ok());
    record(
        total,
        false_accepts,
        verify_cost_cert_with_subject(&c_base, flip_digest(c_subj)).is_ok(),
        "cost_subj",
    );
    let n2 = CostExpr::var(SizeVar::Param(0)).mul(&CostExpr::var(SizeVar::Param(0)));
    for mutate in [
        {
            let mut c = c_base.clone();
            c.summary.work_lb = n2.clone();
            c
        },
        {
            let mut c = c_base.clone();
            c.summary.alloc_bytes_ub = CostExpr::constant(64);
            c
        },
        {
            let mut c = c_base.clone();
            c.summary.stack_bytes_ub = 512;
            c
        },
        {
            let mut c = c_base.clone();
            c.memory_contract.preallocated_bytes = Some(32);
            c
        },
        {
            let mut c = c_base.clone();
            c.summary.work_ub = n2.clone();
            c.work_claim = Some(CostClaim {
                kind: CostClaimKind::BigO,
                bound: n2,
            });
            c
        },
    ] {
        record(
            total,
            false_accepts,
            verify_cost_cert_with_subject(&mutate, c_subj).is_ok(),
            "cost_field",
        );
    }
    for k in [
        CostClaimKind::BigO,
        CostClaimKind::LittleO,
        CostClaimKind::AtMost,
    ] {
        let mut c = c_base.clone();
        c.work_claim = Some(CostClaim {
            kind: k,
            bound: CostExpr::constant(1),
        });
        record(
            total,
            false_accepts,
            verify_cost_cert_with_subject(&c, c_subj).is_ok(),
            "cost_claim",
        );
    }
    let c_bytes = encode_cost_cert(&c_base);
    let c_digest = cost_cert_digest(&c_base);
    mutate_bytes_sweep(&c_bytes, 21, total, false_accepts, "cost_bytes", |b| {
        decode_cost_cert(b).is_ok_and(|c| {
            c == c_base
                || (cost_cert_digest(&c) == c_digest
                    && verify_cost_cert_with_subject(&c, c_subj).is_ok())
        })
    });

    let (zir_mod, zir_int) = make_ranked_zir_module()?;
    let mod_hash = alpha_hash_module(&zir_mod, &zir_int)?;
    let to_cert = TraceOrderCert::new(mod_hash, Vec::new(), Vec::new(), Vec::new());
    assert!(verify_trace_order_cert(&zir_mod, &to_cert, &zir_int).is_ok());
    let mut to_h = to_cert.clone();
    to_h.module_alpha_hash = flip_digest(mod_hash);
    record(
        total,
        false_accepts,
        verify_trace_order_cert(&zir_mod, &to_h, &zir_int).is_ok(),
        "to_hash",
    );
    let mut bad_mod = zir_mod.clone();
    bad_mod.ddg_ranks[2].version_rank = VersionRank::new(0, 0);
    let bad_to = TraceOrderCert::new(
        alpha_hash_module(&bad_mod, &zir_int)?,
        Vec::new(),
        Vec::new(),
        Vec::new(),
    );
    record(
        total,
        false_accepts,
        verify_trace_order_cert(&bad_mod, &bad_to, &zir_int).is_ok(),
        "to_rank",
    );
    let to_bytes = encode_trace_order_cert(&to_cert);
    mutate_bytes_sweep(&to_bytes, 23, total, false_accepts, "to_bytes", |b| {
        decode_trace_order_cert(b)
            .is_ok_and(|c| c != to_cert && verify_trace_order_cert(&zir_mod, &c, &zir_int).is_ok())
    });

    let (base_art, base_pin) = build_bilinear_catalog_proof_artifact()?;
    let base_ctx = ReplayContext::new().with_required_pin(&base_pin);
    assert!(verify_proof_artifact_replay_only(&base_art, &base_ctx).is_ok());
    let bad_pin = format_proof_pin(
        flip_digest(proof_artifact_digest(&base_art)),
        BILINEAR_CATALOG_PACKAGE,
    )?;
    record(
        total,
        false_accepts,
        verify_proof_pin(&base_art, &bad_pin).is_ok(),
        "art_bad_pin",
    );
    record(
        total,
        false_accepts,
        verify_proof_pin(&base_art, "proof deadbeef bad").is_ok(),
        "art_pin_fmt",
    );

    for bad_art in [
        {
            let mut a = base_art.clone();
            a.kernel_version += 1;
            a
        },
        {
            let mut a = base_art.clone();
            let w0 = a.subjects[0].witness_digest;
            a.subjects[0].witness_digest = a.subjects[1].witness_digest;
            a.subjects[1].witness_digest = w0;
            a
        },
        {
            let mut a = base_art.clone();
            a.subjects.swap(0, 1);
            a
        },
        {
            let mut a = base_art.clone();
            a.subjects.push(a.subjects[0].clone());
            a.subjects.sort_by_key(|s| s.subject_digest);
            a
        },
        {
            let mut a = base_art.clone();
            a.witnesses[0].witness_digest = flip_digest(a.witnesses[0].witness_digest);
            a
        },
        {
            let mut a = base_art.clone();
            a.subjects[0].witness_digest = flip_digest(a.subjects[0].witness_digest);
            a
        },
        {
            let mut a = base_art.clone();
            a.witnesses
                .push(WitnessBlock::new(WitnessKind::CostCert, c_bytes.clone()));
            a.witnesses.sort_by_key(|w| w.witness_digest);
            a
        },
    ] {
        record(
            total,
            false_accepts,
            verify_proof_artifact_replay_only(&bad_art, &ReplayContext::new()).is_ok(),
            "art_struct",
        );
    }
    let miss_ctx = ReplayContext::new().with_expected_subject(tag_digest("missing"));
    record(
        total,
        false_accepts,
        verify_proof_artifact_replay_only(&base_art, &miss_ctx).is_ok(),
        "art_missing_subj",
    );

    let law_ctx = LawContext::new();
    let g_ass = ProofExpr::eq(ProofExpr::int_lit(1), ProofExpr::int_lit(1));
    let ass_subj = expr_digest(&g_ass);
    let ass_art = ZedProofArtifact::build(
        PROOF_KERNEL_VERSION,
        vec![(
            ass_subj,
            ProofCacheKey::new(ass_subj, PROOF_KERNEL_VERSION, vec![], vec![]),
            WitnessBlock::new(
                WitnessKind::ProofKernel,
                encode_proof_term(&ProofTerm::Assume {
                    why: "bypass".to_owned(),
                }),
            ),
        )],
    )?;
    let ass_ctx = ReplayContext::new().with_proof_kernel_input(
        ass_subj,
        ProofKernelReplayInput {
            ctx: &law_ctx,
            goal: &g_ass,
        },
    );
    record(
        total,
        false_accepts,
        verify_proof_artifact_replay_only(&ass_art, &ass_ctx).is_ok(),
        "art_assumed",
    );

    let cost_art = ZedProofArtifact::build(
        PROOF_KERNEL_VERSION,
        vec![(
            c_subj,
            ProofCacheKey::new(c_subj, PROOF_KERNEL_VERSION, vec![], vec![]),
            WitnessBlock::new(WitnessKind::CostCert, c_bytes),
        )],
    )?;
    record(
        total,
        false_accepts,
        verify_proof_artifact_replay_only(&cost_art, &ReplayContext::new()).is_ok(),
        "art_cost_no_ctx",
    );
    let cost_bad_ctx = ReplayContext::new().with_cost_cert_input(c_subj, flip_digest(c_digest));
    record(
        total,
        false_accepts,
        verify_proof_artifact_replay_only(&cost_art, &cost_bad_ctx).is_ok(),
        "art_cost_bad_digest",
    );

    let fp_art = ZedProofArtifact::build(
        PROOF_KERNEL_VERSION,
        vec![(
            dag_digest(&dag),
            ProofCacheKey::new(dag_digest(&dag), PROOF_KERNEL_VERSION, vec![], vec![]),
            WitnessBlock::new(WitnessKind::FpTaylorCert, fp_bytes),
        )],
    )?;
    record(
        total,
        false_accepts,
        verify_proof_artifact_replay_only(&fp_art, &ReplayContext::new()).is_ok(),
        "art_fp_no_ctx",
    );
    let to_art = ZedProofArtifact::build(
        PROOF_KERNEL_VERSION,
        vec![(
            mod_hash,
            ProofCacheKey::new(mod_hash, PROOF_KERNEL_VERSION, vec![], vec![]),
            WitnessBlock::new(WitnessKind::TraceOrderCert, to_bytes),
        )],
    )?;
    record(
        total,
        false_accepts,
        verify_proof_artifact_replay_only(&to_art, &ReplayContext::new()).is_ok(),
        "art_to_no_ctx",
    );
    let to_ok_ctx = ReplayContext::new().with_trace_order_input(
        mod_hash,
        TraceOrderReplayInput {
            module: &zir_mod,
            interner: &zir_int,
        },
    );
    assert!(verify_proof_artifact_replay_only(&to_art, &to_ok_ctx).is_ok());

    let art_bin = encode_proof_artifact(&base_art);
    mutate_bytes_sweep(&art_bin, 16, total, false_accepts, "art_bin", |b| {
        decode_proof_artifact(b).is_ok_and(|a| {
            a != base_art && verify_proof_artifact_replay_only(&a, &base_ctx).is_ok()
        })
    });
    let art_txt = encode_proof_artifact_text(&base_art);
    mutate_bytes_sweep(
        art_txt.as_bytes(),
        12,
        total,
        false_accepts,
        "art_txt",
        |b| {
            std::str::from_utf8(b)
                .ok()
                .and_then(|s| decode_proof_artifact_text(s).ok())
                .is_some_and(|a| {
                    a != base_art && verify_proof_artifact_replay_only(&a, &base_ctx).is_ok()
                })
        },
    );
    Ok(())
}

#[test]
fn zero_false_accept_mutation_audit_across_all_r6_verifiers() -> TestRes {
    let mut total = 0usize;
    let mut false_accepts = 0usize;

    audit_bilinear_mutations(&mut total, &mut false_accepts)?;
    audit_farkas_and_kernel_mutations(&mut total, &mut false_accepts)?;
    audit_discharge_fptaylor_cost_trace_artifact(&mut total, &mut false_accepts)?;

    println!("[proof_audit] total_mutations={total} false_accepts={false_accepts}");
    assert!(
        total >= 250,
        "mutation audit must exercise >= 250 distinct adversarial mutations, got {total}"
    );
    assert_eq!(
        false_accepts, 0,
        "ZERO false accepts permitted across all Ring-R6 verifiers"
    );
    Ok(())
}
