//! Unit, soundness, ZIR codec, and adversarial tamper tests for
//! `zed-verify::cost_cert` and `zed-zir::CostHint::WorkSpan` (`R6-03/cost-plan`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_verify::{
    COST_CERT_HASH_TAG, CostBoundsSummary, CostCert, CostCertError, CostClaim, CostClaimKind,
    CostExpr, CostMonomial, CostTerm, ExpFactor, Grade, KIND_COST_CERT, MAX_COST_TERMS,
    MAX_REASON_BYTES, MemoryContract, SizeVar, check_claim_dominates_zero_alloc,
    cost_at_most_dominates, cost_big_o_dominates, cost_cert_digest, cost_little_o_dominates,
    decode_cost_cert, encode_cost_cert, verify_cost_cert, verify_cost_cert_with_subject,
};
use zed_zir::{
    CostHint, EdgeFact, ModuleBuilder, ParamSpec, ZirModule, alpha_hash_module, decode_binary,
    decode_text, encode_binary, encode_text,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sv_n() -> SizeVar {
    SizeVar::Param(0)
}
fn sv_m() -> SizeVar {
    SizeVar::Param(1)
}

fn term(c: u64, m: CostMonomial) -> CostTerm {
    CostTerm {
        coeff: Rat::from_int(Int::from(c)),
        monomial: m,
    }
}

fn sample_valid_cert() -> CostCert {
    let n = CostExpr::var(sv_n());
    let lg_n = CostExpr::log_var(sv_n());
    let n_log_n = n.mul(&lg_n);
    let subject = {
        let mut h = Hasher::new(Domain::Cert);
        h.write_str("subject.sort_fn");
        h.finish()
    };
    CostCert {
        subject_digest: subject,
        unit_cost_required: true,
        summary: CostBoundsSummary {
            work_lb: CostExpr::constant(1),
            work_ub: CostExpr::constant(3)
                .mul(&n_log_n)
                .add(&CostExpr::constant(5)),
            depth_ub: lg_n.mul(&lg_n).add(&CostExpr::constant(2)),
            alloc_bytes_ub: CostExpr::zero(),
            stack_bytes_ub: 256,
            fused: true,
            preallocated_bytes: Some(1024),
        },
        work_claim: Some(CostClaim {
            kind: CostClaimKind::BigO,
            bound: n_log_n,
        }),
        depth_claim: Some(CostClaim {
            kind: CostClaimKind::BigO,
            bound: lg_n.mul(&lg_n),
        }),
        super_linearithmic_reason: None,
        memory_contract: MemoryContract {
            noalloc: true,
            preallocated_bytes: Some(1024),
            fused: true,
            stack_bytes_limit: Some(512),
        },
    }
}

#[test]
fn cost_expr_algebra_and_canonical_validation() -> TestRes {
    let n = CostExpr::var(sv_n());
    let m = CostExpr::var(sv_m());
    let lg_n = CostExpr::log_var(sv_n());
    let two_n = CostExpr::from_terms(vec![term(
        1,
        CostMonomial::exp_var(sv_n(), Int::from(2), 1).ok_or("exp_var")?,
    )]);
    assert!(CostMonomial::exp_var(sv_n(), Int::from(1), 1).is_none());
    assert!(CostMonomial::exp_var(sv_n(), Int::from(2), 0).is_none());
    assert!(CostMonomial::exp_var(sv_n(), Int::from(2), 9).is_none());

    assert!(CostExpr::zero().is_zero());
    assert_eq!(CostExpr::constant(0), CostExpr::zero());
    assert_eq!(CostExpr::constant(7).eval_const_u64(), Some(7));
    assert_eq!(CostExpr::zero().eval_const_u64(), Some(0));
    assert_eq!(n.eval_const_u64(), None);
    assert_eq!(CostExpr::Unbounded.eval_const_u64(), None);
    assert!(!CostExpr::constant(5).is_super_constant());
    assert!(n.is_super_constant());
    assert!(CostExpr::Unbounded.is_super_constant());

    // Sum, mul, max_join, min_join
    let s1 = n.add(&CostExpr::constant(3));
    let s2 = CostExpr::constant(2)
        .mul(&n)
        .add(&m)
        .add(&CostExpr::constant(1));
    assert_eq!(s1.add(&CostExpr::Unbounded), CostExpr::Unbounded);
    assert_eq!(CostExpr::zero().mul(&CostExpr::Unbounded), CostExpr::zero());
    assert_eq!(n.mul(&CostExpr::Unbounded), CostExpr::Unbounded);
    let mj = s1.max_join(&s2);
    mj.validate_canonical().map_err(|e| e.to_owned())?;
    assert_eq!(s1.max_join(&CostExpr::Unbounded), CostExpr::Unbounded);
    let mn = s1.min_join(&s2);
    assert_eq!(mn.constant_floor_u64(), 1);
    assert_eq!(CostExpr::Unbounded.min_join(&s1), s1);
    assert_eq!(s1.min_join(&CostExpr::Unbounded), s1);
    assert_eq!(CostExpr::Unbounded.constant_floor_u64(), 0);

    // Monomial mul merges poly, logs, exps and enforces caps
    let e2 = CostMonomial::exp_var(sv_n(), Int::from(2), 1).ok_or("e2")?;
    let e3 = CostMonomial::exp_var(sv_n(), Int::from(3), 1).ok_or("e3")?;
    let e6 = e2.mul(&e3).ok_or("e6")?;
    assert_eq!(e6.exps[0].base, Int::from(6));
    let em = CostMonomial::exp_var(sv_m(), Int::from(2), 1).ok_or("em")?;
    let e2m = e2.mul(&em).ok_or("e2m")?;
    assert_eq!(e2m.exps.len(), 2);
    assert!(two_n.exceeds_n_log_n());
    assert!(!n.mul(&lg_n).exceeds_n_log_n());
    assert!(n.mul(&m).exceeds_n_log_n());
    assert!(n.mul(&lg_n).mul(&lg_n).exceeds_n_log_n());

    // Cap overflow promotes to Unbounded cleanly
    let mut big_terms = Vec::new();
    for i in 0..=(MAX_COST_TERMS as u16) {
        big_terms.push(term(1, CostMonomial::var(SizeVar::Param(i))));
    }
    assert_eq!(CostExpr::from_terms(big_terms), CostExpr::Unbounded);

    // Invalid canonical forms caught by validate_canonical
    let bad_zero = CostExpr::Sum(vec![CostTerm {
        coeff: Rat::zero(),
        monomial: CostMonomial::one(),
    }]);
    assert!(bad_zero.validate_canonical().is_err());

    let bad_order = CostExpr::Sum(vec![
        term(1, CostMonomial::one()),
        term(1, CostMonomial::var(sv_n())),
    ]);
    assert!(bad_order.validate_canonical().is_err());

    let bad_mono_poly = CostMonomial {
        poly: vec![(sv_n(), 0)],
        logs: vec![],
        exps: vec![],
    };
    assert!(bad_mono_poly.validate().is_err());

    let bad_mono_log = CostMonomial {
        poly: vec![],
        logs: vec![(sv_n(), 0)],
        exps: vec![],
    };
    assert!(bad_mono_log.validate().is_err());

    let bad_mono_unsorted = CostMonomial {
        poly: vec![(sv_m(), 1), (sv_n(), 1)],
        logs: vec![],
        exps: vec![],
    };
    assert!(bad_mono_unsorted.validate().is_err());

    let bad_mono_exp = CostMonomial {
        poly: vec![],
        logs: vec![],
        exps: vec![ExpFactor {
            var: sv_n(),
            var_power: 1,
            base: Int::from(1),
        }],
    };
    assert!(bad_mono_exp.validate().is_err());

    let bad_mono_exp_pow = CostMonomial {
        poly: vec![],
        logs: vec![],
        exps: vec![ExpFactor {
            var: sv_n(),
            var_power: 0,
            base: Int::from(2),
        }],
    };
    assert!(bad_mono_exp_pow.validate().is_err());

    let bad_mono_exp_order = CostMonomial {
        poly: vec![],
        logs: vec![],
        exps: vec![
            ExpFactor {
                var: sv_m(),
                var_power: 1,
                base: Int::from(2),
            },
            ExpFactor {
                var: sv_n(),
                var_power: 1,
                base: Int::from(2),
            },
        ],
    };
    assert!(bad_mono_exp_order.validate().is_err());
    Ok(())
}

#[test]
fn multivariable_big_o_little_o_and_exact_at_most_soundness() -> TestRes {
    let one = CostExpr::constant(1);
    let n = CostExpr::var(sv_n());
    let m = CostExpr::var(sv_m());
    let n2 = n.mul(&n);
    let nm = n.mul(&m);
    let lg_n = CostExpr::log_var(sv_n());
    let n_lg_n = n.mul(&lg_n);
    let two_n = CostExpr::from_terms(vec![term(
        1,
        CostMonomial::exp_var(sv_n(), Int::from(2), 1).ok_or("2^n")?,
    )]);
    let three_n = CostExpr::from_terms(vec![term(
        1,
        CostMonomial::exp_var(sv_n(), Int::from(3), 1).ok_or("3^n")?,
    )]);
    let two_n2 = CostExpr::from_terms(vec![term(
        1,
        CostMonomial::exp_var(sv_n(), Int::from(2), 2).ok_or("2^(n^2)")?,
    )]);

    // Big-O multi-variable soundness
    assert!(cost_big_o_dominates(&n, &n));
    assert!(cost_big_o_dominates(&n_lg_n, &n));
    assert!(cost_big_o_dominates(&n.add(&m), &n));
    assert!(cost_big_o_dominates(&two_n, &n2));
    assert!(cost_big_o_dominates(&three_n, &two_n));
    assert!(cost_big_o_dominates(&two_n2, &three_n));
    assert!(!cost_big_o_dominates(&m, &n));
    assert!(!cost_big_o_dominates(&n2, &nm));
    assert!(!cost_big_o_dominates(&n, &n_lg_n));
    assert!(!cost_big_o_dominates(&two_n, &three_n));
    assert!(!cost_big_o_dominates(&n2, &CostExpr::Unbounded));
    assert!(cost_big_o_dominates(&CostExpr::Unbounded, &two_n2));

    // Little-o multi-variable soundness (critical counterexample: n != o(n + m)!)
    assert!(cost_little_o_dominates(&lg_n, &one));
    assert!(!cost_little_o_dominates(&one, &one));
    assert!(cost_little_o_dominates(&n_lg_n, &n));
    assert!(cost_little_o_dominates(&n2, &n_lg_n));
    assert!(cost_little_o_dominates(&two_n, &n2));
    assert!(cost_little_o_dominates(&three_n, &two_n));
    assert!(!cost_little_o_dominates(&n.add(&m), &n));
    assert!(!cost_little_o_dominates(&n, &n));
    assert!(!cost_little_o_dominates(&n2, &nm));
    assert!(!cost_little_o_dominates(
        &CostExpr::Unbounded,
        &CostExpr::Unbounded
    ));
    assert!(cost_little_o_dominates(&CostExpr::Unbounded, &n2));

    // Multi-order exponential soundness: 2^(n^2)*5^n is NOT O(2^(n^2)*3^n)
    let m_2n2_3n = CostExpr::from_terms(vec![term(
        1,
        CostMonomial {
            poly: vec![],
            logs: vec![],
            exps: vec![
                ExpFactor {
                    var: sv_n(),
                    var_power: 1,
                    base: Int::from(3),
                },
                ExpFactor {
                    var: sv_n(),
                    var_power: 2,
                    base: Int::from(2),
                },
            ],
        },
    )]);
    let m_2n2_5n = CostExpr::from_terms(vec![term(
        1,
        CostMonomial {
            poly: vec![],
            logs: vec![],
            exps: vec![
                ExpFactor {
                    var: sv_n(),
                    var_power: 1,
                    base: Int::from(5),
                },
                ExpFactor {
                    var: sv_n(),
                    var_power: 2,
                    base: Int::from(2),
                },
            ],
        },
    )]);
    assert!(!cost_big_o_dominates(&m_2n2_3n, &m_2n2_5n));
    assert!(cost_little_o_dominates(&m_2n2_5n, &m_2n2_3n));

    // Exact atMost over Z >= 0
    assert!(cost_at_most_dominates(
        &CostExpr::constant(2).mul(&n).add(&CostExpr::constant(5)),
        &n.add(&CostExpr::constant(3)),
    ));
    assert!(cost_at_most_dominates(&n2, &n));
    assert!(!cost_at_most_dominates(&n2, &CostExpr::constant(2).mul(&n)));
    assert!(!cost_at_most_dominates(&nm, &m));
    assert!(!cost_at_most_dominates(&n, &lg_n));
    assert!(!cost_at_most_dominates(&n2, &CostExpr::Unbounded));
    assert!(cost_at_most_dominates(&CostExpr::Unbounded, &n2));

    // Zero-alloc direct claim check
    assert!(check_claim_dominates_zero_alloc(
        &n_lg_n,
        CostClaimKind::BigO,
        &n
    ));
    assert!(check_claim_dominates_zero_alloc(
        &n2,
        CostClaimKind::LittleO,
        &n_lg_n
    ));
    assert!(check_claim_dominates_zero_alloc(
        &CostExpr::constant(4).mul(&n),
        CostClaimKind::AtMost,
        &CostExpr::constant(3).mul(&n)
    ));
    assert!(!check_claim_dominates_zero_alloc(
        &CostExpr::constant(4).mul(&n),
        CostClaimKind::AtMost,
        &CostExpr::constant(5).mul(&n)
    ));
    assert!(check_claim_dominates_zero_alloc(
        &n2,
        CostClaimKind::AtMost,
        &n
    ));
    Ok(())
}

#[test]
fn verify_cost_cert_all_contracts_and_refusals() -> TestRes {
    let cert = sample_valid_cert();
    let rep = verify_cost_cert(&cert)?;
    assert_eq!(rep.grade, Grade::Proved);
    assert_eq!(rep.cert_digest, cost_cert_digest(&cert));
    assert!(matches!(
        rep.zir_cost_hint,
        CostHint::WorkSpan {
            work_lb: 1,
            work_ub: u64::MAX,
            depth_ub: u64::MAX,
            alloc_bytes_ub: 0,
            super_constant: true,
        }
    ));
    let rep_sub = verify_cost_cert_with_subject(&cert, cert.subject_digest)?;
    assert_eq!(rep_sub.grade, Grade::Proved);

    // Subject digest mismatch
    let wrong_digest = Digest::from_bytes([0x5a; 32]);
    assert!(matches!(
        verify_cost_cert_with_subject(&cert, wrong_digest),
        Err(CostCertError::SubjectDigestMismatch)
    ));

    // W_lb > W_ub rejected
    let mut bad = cert.clone();
    bad.summary.work_lb = CostExpr::constant(100);
    bad.summary.work_ub = CostExpr::constant(5);
    assert!(matches!(
        verify_cost_cert(&bad),
        Err(CostCertError::InconsistentSummary { .. })
    ));

    // D_ub > W_ub rejected (both higher degree, higher leading constant, and constant > constant)
    let mut bad = cert.clone();
    bad.summary.work_ub = CostExpr::var(sv_n());
    bad.summary.depth_ub = CostExpr::var(sv_n()).mul(&CostExpr::var(sv_n()));
    assert!(matches!(
        verify_cost_cert(&bad),
        Err(CostCertError::InconsistentSummary { .. })
    ));

    let mut bad_lead = cert.clone();
    bad_lead.summary.work_ub = CostExpr::var(sv_n()).add(&CostExpr::constant(1));
    bad_lead.summary.depth_ub = CostExpr::constant(5).mul(&CostExpr::var(sv_n()));
    assert!(matches!(
        verify_cost_cert(&bad_lead),
        Err(CostCertError::InconsistentSummary { .. })
    ));

    let mut bad_const = cert.clone();
    bad_const.summary.work_ub = CostExpr::constant(5);
    bad_const.summary.depth_ub = CostExpr::constant(10);
    assert!(matches!(
        verify_cost_cert(&bad_const),
        Err(CostCertError::InconsistentSummary { .. })
    ));

    // Unbounded claim explicitly refused
    let mut bad = cert.clone();
    bad.work_claim = Some(CostClaim {
        kind: CostClaimKind::BigO,
        bound: CostExpr::Unbounded,
    });
    assert!(matches!(
        verify_cost_cert(&bad),
        Err(CostCertError::UnboundedClaim { axis: "work" })
    ));

    // @cost(#required); missing work_claim rejected
    let mut bad = cert.clone();
    bad.work_claim = None;
    assert!(matches!(
        verify_cost_cert(&bad),
        Err(CostCertError::UnitCostRequiredViolation { .. })
    ));

    // Super-linearithmic without reason rejected; whitespace rejected; >512B rejected; valid accepted
    let n2 = CostExpr::var(sv_n()).mul(&CostExpr::var(sv_n()));
    let mut quad = cert.clone();
    quad.summary.work_ub = n2.add(&CostExpr::constant(5));
    quad.work_claim = Some(CostClaim {
        kind: CostClaimKind::BigO,
        bound: n2,
    });
    assert!(matches!(
        verify_cost_cert(&quad),
        Err(CostCertError::MissingSuperLinearithmicReason)
    ));
    quad.super_linearithmic_reason = Some("   ".to_owned());
    assert!(matches!(
        verify_cost_cert(&quad),
        Err(CostCertError::MissingSuperLinearithmicReason)
    ));
    quad.super_linearithmic_reason = Some("a".repeat(MAX_REASON_BYTES + 1));
    assert!(matches!(
        verify_cost_cert(&quad),
        Err(CostCertError::NonCanonicalExpr {
            field: "super_linearithmic_reason",
            ..
        })
    ));
    quad.super_linearithmic_reason = Some("exact all-pairs distance matrix".to_owned());
    assert_eq!(verify_cost_cert(&quad)?.grade, Grade::Proved);

    // Work claim exceeded & depth claim exceeded
    let mut bad = cert.clone();
    bad.work_claim = Some(CostClaim {
        kind: CostClaimKind::BigO,
        bound: CostExpr::var(sv_n()),
    });
    assert!(matches!(
        verify_cost_cert(&bad),
        Err(CostCertError::ClaimNotSatisfied { axis: "work", .. })
    ));

    let mut bad = cert.clone();
    bad.depth_claim = Some(CostClaim {
        kind: CostClaimKind::BigO,
        bound: CostExpr::constant(1),
    });
    assert!(matches!(
        verify_cost_cert(&bad),
        Err(CostCertError::ClaimNotSatisfied { axis: "depth", .. })
    ));

    // Non-canonical expr rejected
    let mut bad = cert.clone();
    bad.summary.work_lb = CostExpr::Sum(vec![CostTerm {
        coeff: Rat::zero(),
        monomial: CostMonomial::one(),
    }]);
    assert!(matches!(
        verify_cost_cert(&bad),
        Err(CostCertError::NonCanonicalExpr { .. })
    ));

    // @noalloc, @preallocated, @fused, @stack violations
    let mut bad = cert.clone();
    bad.summary.alloc_bytes_ub = CostExpr::constant(64);
    assert!(matches!(
        verify_cost_cert(&bad),
        Err(CostCertError::MemoryContractViolated {
            contract: "noalloc",
            ..
        })
    ));

    let mut bad = cert.clone();
    bad.memory_contract.noalloc = false;
    bad.summary.alloc_bytes_ub = CostExpr::constant(2048);
    assert!(matches!(
        verify_cost_cert(&bad),
        Err(CostCertError::MemoryContractViolated {
            contract: "preallocated",
            ..
        })
    ));

    let mut bad = cert.clone();
    bad.memory_contract.noalloc = false;
    bad.summary.alloc_bytes_ub = CostExpr::var(sv_n());
    assert!(matches!(
        verify_cost_cert(&bad),
        Err(CostCertError::MemoryContractViolated {
            contract: "preallocated",
            ..
        })
    ));

    let mut bad = cert.clone();
    bad.summary.fused = false;
    assert!(matches!(
        verify_cost_cert(&bad),
        Err(CostCertError::MemoryContractViolated {
            contract: "fused",
            ..
        })
    ));

    let mut bad = cert.clone();
    bad.summary.stack_bytes_ub = 4096;
    assert!(matches!(
        verify_cost_cert(&bad),
        Err(CostCertError::MemoryContractViolated {
            contract: "stack",
            ..
        })
    ));
    Ok(())
}

#[test]
fn cost_cert_binary_codec_roundtrip_and_16_adversarial_mutations() -> TestRes {
    assert_eq!(KIND_COST_CERT, 10);
    assert_eq!(COST_CERT_HASH_TAG, "zed.verify.cost.cert.v1");

    // Rich cert exercising ALL 5 SizeVar variants, ExpFactor, AtMost/LittleO, and reason
    let m_rich = CostMonomial {
        poly: vec![
            (SizeVar::Param(0), 2),
            (SizeVar::Len(1), 1),
            (SizeVar::Card(2), 1),
            (SizeVar::ShapeDim(3, 1), 1),
            (SizeVar::FieldSize(4, 2), 1),
        ],
        logs: vec![(SizeVar::Len(1), 2)],
        exps: vec![ExpFactor {
            var: SizeVar::Param(0),
            var_power: 1,
            base: Int::from(2),
        }],
    };
    let rich_expr = CostExpr::from_terms(vec![term(3, m_rich), term(7, CostMonomial::one())]);
    let cert = CostCert {
        subject_digest: Digest::from_bytes([0x11; 32]),
        unit_cost_required: true,
        summary: CostBoundsSummary {
            work_lb: CostExpr::constant(1),
            work_ub: rich_expr.clone(),
            depth_ub: CostExpr::constant(5),
            alloc_bytes_ub: CostExpr::constant(0),
            stack_bytes_ub: 128,
            fused: true,
            preallocated_bytes: None,
        },
        work_claim: Some(CostClaim {
            kind: CostClaimKind::AtMost,
            bound: rich_expr,
        }),
        depth_claim: Some(CostClaim {
            kind: CostClaimKind::LittleO,
            bound: CostExpr::var(SizeVar::Param(0)),
        }),
        super_linearithmic_reason: Some("combinatorial exact cover".to_owned()),
        memory_contract: MemoryContract {
            noalloc: true,
            preallocated_bytes: None,
            fused: true,
            stack_bytes_limit: Some(256),
        },
    };
    let bytes = encode_cost_cert(&cert);
    let rt = decode_cost_cert(&bytes)?;
    assert_eq!(rt, cert);
    assert_eq!(verify_cost_cert(&rt)?.grade, Grade::Proved);

    // Every strict prefix truncation MUST be rejected
    for cut in 0..bytes.len() {
        assert!(
            decode_cost_cert(&bytes[..cut]).is_err(),
            "truncated prefix {cut} accepted"
        );
    }
    // Trailing garbage byte MUST be rejected
    let mut with_tail = bytes.clone();
    with_tail.push(0x00);
    assert!(decode_cost_cert(&with_tail).is_err());

    // 16 distinct adversarial tamper mutations (0 false accepts against pinned cert digest!)
    let orig_digest = cost_cert_digest(&cert);
    let mut rejected = 0usize;
    let mutations: Vec<Vec<u8>> = (0..16)
        .map(|k| {
            let mut m = bytes.clone();
            match k {
                0 => m[0] ^= 0xFF, // bad magic
                1 => m[8] = 99,    // unsupported format version
                2 => m[10] = 9,    // wrong cert kind tag
                3 => {
                    // invalid UTF-8 in reason string
                    let p = m.len() - 1;
                    m[p] = 0xFF;
                }
                4 => {
                    // single-bit tamper inside reason text changes cert_digest
                    let p = m.len() - 2;
                    m[p] ^= 0x01;
                }
                5 => m.truncate(12),
                6 => m.extend_from_slice(&[1, 2, 3, 4]),
                7 => m[11] ^= 0x80, // subject_digest tamper
                _ => {
                    let pos = 43 + ((k - 8) * (m.len().saturating_sub(46))) / 8;
                    m[pos] ^= 0x7F;
                }
            }
            m
        })
        .collect();
    for (idx, mut_bytes) in mutations.iter().enumerate() {
        let accepted = match decode_cost_cert(mut_bytes) {
            Ok(c) => verify_cost_cert_with_subject(&c, cert.subject_digest)
                .is_ok_and(|rep| rep.cert_digest == orig_digest),
            Err(_) => false,
        };
        if !accepted {
            rejected += 1;
        } else {
            return Err(format!("adversarial mutation {idx} was falsely accepted").into());
        }
    }
    assert_eq!(rejected, 16);
    Ok(())
}

fn build_zir_with_cost(interner: &mut Interner, c: CostHint) -> Result<ZirModule, Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let mut ef = EdgeFact::unknown();
    ef.cost = c;
    let fname = interner.intern("work_fn");
    let (_, body, params) =
        b.begin_function(fname, &[ParamSpec::new(ef)], true, Span::synthetic())?;
    b.set_region_results(body, &params)?;
    Ok(b.finish())
}

#[test]
fn zir_edge_fact_work_span_binary_text_and_hash_roundtrip() -> TestRes {
    let mut interner = Interner::new();
    let hint = CostHint::WorkSpan {
        work_lb: 12,
        work_ub: 4_096,
        depth_ub: 64,
        alloc_bytes_ub: 1_024,
        super_constant: true,
    };
    let m1 = build_zir_with_cost(&mut interner, hint)?;
    let bin = encode_binary(&m1, &interner)?;
    let m_bin = decode_binary(&bin, &mut interner)?;
    assert_eq!(m_bin, m1);

    let txt = encode_text(&m1, &interner)?;
    assert!(txt.contains("(work-span 12 4096 64 1024 1)"));
    let m_txt = decode_text(&txt, &mut interner)?;
    assert_eq!(m_txt, m1);

    // Every field of CostHint::WorkSpan changes BLAKE3 alpha_hash_module
    let h_base = alpha_hash_module(&m1, &interner)?;
    let ws = |work_lb, work_ub, depth_ub, alloc_bytes_ub, super_constant| CostHint::WorkSpan {
        work_lb,
        work_ub,
        depth_ub,
        alloc_bytes_ub,
        super_constant,
    };
    for v in [
        ws(13, 4_096, 64, 1_024, true),
        ws(12, 4_097, 64, 1_024, true),
        ws(12, 4_096, 65, 1_024, true),
        ws(12, 4_096, 64, 1_025, true),
        ws(12, 4_096, 64, 1_024, false),
    ] {
        let mv = build_zir_with_cost(&mut interner, v)?;
        assert_ne!(alpha_hash_module(&mv, &interner)?, h_base);
    }

    // Corrupt text work-span (work_lb > work_ub or bad super_constant flag) MUST fail
    let bad_txt_order = txt.replace(
        "(work-span 12 4096 64 1024 1)",
        "(work-span 5000 10 64 1024 1)",
    );
    assert!(decode_text(&bad_txt_order, &mut interner).is_err());
    let bad_txt_flag = txt.replace(
        "(work-span 12 4096 64 1024 1)",
        "(work-span 12 4096 64 1024 2)",
    );
    assert!(decode_text(&bad_txt_flag, &mut interner).is_err());

    // Existing CostHint variants still round-trip losslessly
    let m_legacy = build_zir_with_cost(&mut interner, CostHint::Linear)?;
    assert_eq!(
        decode_binary(&encode_binary(&m_legacy, &interner)?, &mut interner)?,
        m_legacy
    );
    assert_eq!(
        decode_text(&encode_text(&m_legacy, &interner)?, &mut interner)?,
        m_legacy
    );

    // WorkSpan with super_constant = false + truncated work-span text & corrupt binary work-span
    let hint_const = CostHint::WorkSpan {
        work_lb: 4,
        work_ub: 8,
        depth_ub: 4,
        alloc_bytes_ub: 0,
        super_constant: false,
    };
    let mc = build_zir_with_cost(&mut interner, hint_const)?;
    let tc = encode_text(&mc, &interner)?;
    assert!(tc.contains("(work-span 4 8 4 0 0)"));
    assert_eq!(decode_text(&tc, &mut interner)?, mc);
    let bad_trunc = tc.replace("(work-span 4 8 4 0 0)", "(work-span 4 8)");
    assert!(decode_text(&bad_trunc, &mut interner).is_err());
    let bad_unknown = tc.replace("(work-span 4 8 4 0 0)", "(bogus-cost 1)");
    assert!(decode_text(&bad_unknown, &mut interner).is_err());

    // Corrupt binary WorkSpan (work_lb > work_ub and invalid super_constant bool tag)
    let mut bin_bad_ord = encode_binary(&mc, &interner)?;
    if let Some(pos) = bin_bad_ord.windows(4).position(|w| w == [5, 4, 8, 4]) {
        bin_bad_ord[pos + 1] = 20; // work_lb=20 > work_ub=8
        assert!(decode_binary(&bin_bad_ord, &mut interner).is_err());
    }
    let mut bin_bad_bool = encode_binary(&mc, &interner)?;
    if let Some(pos) = bin_bad_bool
        .windows(6)
        .position(|w| w == [5, 4, 8, 4, 0, 0])
    {
        bin_bad_bool[pos + 5] = 2; // invalid bool tag
        assert!(decode_binary(&bin_bad_bool, &mut interner).is_err());
    }
    Ok(())
}

#[test]
fn cost_cert_edge_cases_caps_and_codec_error_paths() -> TestRes {
    let n = CostExpr::var(sv_n());
    let m = CostExpr::var(sv_m());
    let lg_n = CostExpr::log_var(sv_n());
    let lg_m = CostExpr::log_var(sv_m());

    // Algebra edge cases: same-monomial add, Ordering::Greater in merge_factor_vecs/merge_exp_vecs,
    // exponent overflow -> Unbounded, max_join/min_join both sides, MAX_COST_TERMS overflow
    assert_eq!(n.add(&n), CostExpr::constant(2).mul(&n));
    let mn = m.mul(&n);
    assert_eq!(mn, n.mul(&m));
    let em = CostMonomial::exp_var(sv_m(), Int::from(2), 1).ok_or("em")?;
    let en = CostMonomial::exp_var(sv_n(), Int::from(2), 1).ok_or("en")?;
    assert_eq!(em.mul(&en), en.mul(&em));
    assert_eq!(
        em.exps[0].partial_cmp(&en.exps[0]),
        Some(std::cmp::Ordering::Greater)
    );
    let huge_base = CostMonomial::exp_var(sv_n(), Int::from(1u128 << 70), 1).ok_or("hb")?;
    assert!(huge_base.mul(&huge_base).is_none());
    let mut p_pow = CostMonomial::var(sv_n());
    for _ in 0..6 {
        p_pow = p_pow.mul(&p_pow).ok_or("pow")?;
    }
    assert!(p_pow.mul(&CostMonomial::var(sv_n())).is_none()); // > MAX_POLY_EXP
    let big_pow_expr = CostExpr::Sum(vec![term(1, p_pow)]);
    assert_eq!(big_pow_expr.mul(&n), CostExpr::Unbounded);

    // Duplicate merge in from_terms + validate factor/term caps
    let dup = CostExpr::from_terms(vec![
        term(2, CostMonomial::var(sv_n())),
        term(3, CostMonomial::var(sv_n())),
    ]);
    assert_eq!(dup, CostExpr::constant(5).mul(&n));
    let mut over_terms = Vec::new();
    for i in 0..=(MAX_COST_TERMS as u16) {
        over_terms.push(term(1, CostMonomial::var(SizeVar::Param(i))));
    }
    assert!(CostExpr::Sum(over_terms).validate_canonical().is_err());
    let over_factors = CostMonomial {
        poly: (0..=32).map(|i| (SizeVar::Param(i), 1)).collect(),
        logs: vec![],
        exps: vec![],
    };
    assert!(over_factors.validate().is_err());
    assert!(CostExpr::Unbounded.validate_canonical().is_ok());

    // Add & max_join exceeding MAX_COST_TERMS -> Unbounded
    let half_a = CostExpr::from_terms(
        (0..200u16)
            .map(|i| term(1, CostMonomial::var(SizeVar::Param(i))))
            .collect(),
    );
    let half_b = CostExpr::from_terms(
        (200..300u16)
            .map(|i| term(1, CostMonomial::var(SizeVar::Param(i))))
            .collect(),
    );
    assert_eq!(half_a.add(&half_b), CostExpr::Unbounded);
    assert_eq!(half_a.max_join(&half_b), CostExpr::Unbounded);
    let mj_hi = m.max_join(&CostExpr::constant(2));
    assert_eq!(
        mj_hi.min_join(&CostExpr::constant(1)),
        CostExpr::constant(1)
    );

    // Dominance edge cases: logs/exps Fail/Equal, exact_termwise_ge_zero_alloc Unbounded & Greater
    assert!(!cost_little_o_dominates(&lg_m, &lg_n));
    assert!(cost_little_o_dominates(&lg_n.mul(&lg_n), &lg_n));
    assert!(!cost_little_o_dominates(
        &n,
        &CostExpr::Sum(vec![term(1, en.clone())])
    ));
    assert!(!cost_little_o_dominates(
        &CostExpr::Sum(vec![term(1, en.clone())]),
        &CostExpr::Sum(vec![term(1, en.clone())])
    ));
    assert!(!cost_big_o_dominates(&CostExpr::zero(), &n));
    assert!(cost_big_o_dominates(&n, &CostExpr::zero()));
    assert!(cost_little_o_dominates(&n, &CostExpr::zero()));
    assert!(!cost_little_o_dominates(
        &CostExpr::zero(),
        &CostExpr::zero()
    ));
    assert!(check_claim_dominates_zero_alloc(
        &CostExpr::Unbounded,
        CostClaimKind::AtMost,
        &n
    ));
    assert!(!check_claim_dominates_zero_alloc(
        &CostExpr::constant(1),
        CostClaimKind::AtMost,
        &n
    ));

    // Verify edge cases: unit_cost_required with Unbounded work_ub, Unbounded depth_claim,
    // preallocated missing summary.preallocated_bytes, depth_within_work with Unbounded
    let mut unb_cert = sample_valid_cert();
    unb_cert.summary.work_ub = CostExpr::Unbounded;
    assert!(matches!(
        verify_cost_cert(&unb_cert),
        Err(CostCertError::UnitCostRequiredViolation { .. })
    ));
    let mut unb_depth = sample_valid_cert();
    unb_depth.depth_claim = Some(CostClaim {
        kind: CostClaimKind::BigO,
        bound: CostExpr::Unbounded,
    });
    assert!(matches!(
        verify_cost_cert(&unb_depth),
        Err(CostCertError::UnboundedClaim { axis: "depth" })
    ));
    let mut no_pre = sample_valid_cert();
    no_pre.summary.preallocated_bytes = None;
    assert!(matches!(
        verify_cost_cert(&no_pre),
        Err(CostCertError::MemoryContractViolated {
            contract: "preallocated",
            ..
        })
    ));

    // Codec round-trip with None claims, None reason, unit_cost_required=false, Unbounded work_ub
    let min_cert = CostCert {
        subject_digest: Digest::from_bytes([0x22; 32]),
        unit_cost_required: false,
        summary: CostBoundsSummary {
            work_lb: CostExpr::zero(),
            work_ub: CostExpr::Unbounded,
            depth_ub: CostExpr::constant(1),
            alloc_bytes_ub: CostExpr::zero(),
            stack_bytes_ub: 8,
            fused: false,
            preallocated_bytes: None,
        },
        work_claim: None,
        depth_claim: None,
        super_linearithmic_reason: None,
        memory_contract: MemoryContract::default(),
    };
    let min_wire = encode_cost_cert(&min_cert);
    let min_rt = decode_cost_cert(&min_wire)?;
    assert_eq!(min_rt, min_cert);
    assert_eq!(verify_cost_cert(&min_rt)?.grade, Grade::Proved);

    // Targeted invalid tags in CostCert binary wire (bool, option, claim kind, expr tag)
    let mut w_bad_expr = min_wire.clone();
    w_bad_expr[43] = 9; // work_lb CostExpr tag = 9 (invalid)
    assert!(decode_cost_cert(&w_bad_expr).is_err());

    let mut w_bad_bool = min_wire.clone();
    // Flip fused bool byte (located right after stack_bytes_ub varint 8)
    if let Some(pos) = w_bad_bool.windows(3).position(|w| w == [8, 0, 0]) {
        w_bad_bool[pos + 1] = 2; // invalid bool tag
        assert!(decode_cost_cert(&w_bad_bool).is_err());
    }
    let mut w_bad_opt = min_wire.clone();
    if let Some(pos) = w_bad_opt.windows(3).position(|w| w == [8, 0, 0]) {
        w_bad_opt[pos + 2] = 2; // invalid Option<u64> tag
        assert!(decode_cost_cert(&w_bad_opt).is_err());
    }
    // Invalid SizeVar tag, claim kind tag, reason option tag, over-cap reason, and non-coprime rat
    let s_wire = encode_cost_cert(&sample_valid_cert());
    assert!(decode_cost_cert(&s_wire).is_ok());

    // Crafted minimal header + invalid optional reason tag (2) & over-cap reason length (513)
    let mut bad_reason_tag = min_wire.clone();
    let last = bad_reason_tag.len() - 1;
    bad_reason_tag[last] = 2; // super_linearithmic_reason Option tag = 2 (invalid)
    assert!(decode_cost_cert(&bad_reason_tag).is_err());

    let mut bad_reason_len = min_wire.clone();
    bad_reason_len[last] = 1; // Some
    bad_reason_len.extend_from_slice(&[0x81, 0x04]); // LEB128(513) > MAX_REASON_BYTES (512)
    assert!(decode_cost_cert(&bad_reason_len).is_err());

    // Invalid claim Option tag (2) and invalid CostClaimKind tag (9)
    let mut bad_claim_opt = min_wire.clone();
    // In min_wire, layout at end: work_claim(0), depth_claim(0), mem(0,0,0,0), unit_req(0), reason(0)
    let claim_opt_pos = bad_claim_opt.len() - 8;
    bad_claim_opt[claim_opt_pos] = 2;
    assert!(decode_cost_cert(&bad_claim_opt).is_err());

    let mut bad_claim_kind = min_wire[..claim_opt_pos].to_vec();
    bad_claim_kind.push(1); // Some(work_claim)
    bad_claim_kind.push(9); // invalid CostClaimKind tag
    assert!(decode_cost_cert(&bad_claim_kind).is_err());

    // Over-cap term count (257) in work_lb
    let mut bad_term_cnt = min_wire[..43].to_vec();
    bad_term_cnt.extend_from_slice(&[0, 0x81, 0x02]); // Sum, count = 257 > MAX_COST_TERMS
    assert!(decode_cost_cert(&bad_term_cnt).is_err());

    // Non-coprime rational 2/4 in work_lb term 0
    let mut bad_rat = min_wire[..43].to_vec();
    // Sum(1 term): coeff num=2 (1 byte, 0x02), den=4 (1 byte, 0x04), empty monomial (0,0,0)
    bad_rat.extend_from_slice(&[0, 1, 1, 2, 1, 4, 0, 0, 0]);
    assert!(decode_cost_cert(&bad_rat).is_err());

    // Zero rational denominator 1/0 and zero numerator 0/1 in work_lb term 0
    let mut bad_zero_den = min_wire[..43].to_vec();
    bad_zero_den.extend_from_slice(&[0, 1, 1, 1, 0, 0, 0, 0]);
    assert!(decode_cost_cert(&bad_zero_den).is_err());

    let mut bad_zero_rat = min_wire[..43].to_vec();
    bad_zero_rat.extend_from_slice(&[0, 1, 0, 1, 1, 0, 0, 0]);
    assert!(decode_cost_cert(&bad_zero_rat).is_err());
    Ok(())
}
