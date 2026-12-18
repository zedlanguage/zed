use super::*;

#[test]
fn fail_closed_tampered_certificates_and_compaction_rejected() -> Res {
    let (cert, bytes) = build_mixed_verify_cert(8);
    let dec = decode_verify_cert(&bytes)?;
    assert_eq!(
        (&dec, verify_cert_digest(&dec)),
        (&cert, verify_cert_digest(&cert))
    );
    validate_verify_cert(&dec)?;
    assert_eq!(replay_linear_witnesses(&dec)?, 8);
    let mut trail = bytes.clone();
    trail.push(0);
    assert!(matches!(
        decode_verify_cert(&trail),
        Err(CE::TrailingBytes { .. })
    ));
    assert_eq!(decode_verify_cert(b"BADMAGIC"), Err(CE::BadMagic));
    let mut nc = bytes[..75].to_vec();
    nc.extend_from_slice(&[0x80, 0x00]);
    assert!(matches!(
        decode_verify_cert(&nc),
        Err(CE::NonCanonicalVarint { .. })
    ));
    let mut brk = cert.clone();
    brk.steps[2].before = mk_digest(999);
    assert!(matches!(
        validate_verify_cert(&brk),
        Err(CE::BrokenChain { index: 2 })
    ));
    let mut ov = cert.clone();
    ov.steps[2].justification = mk_fusion(vec![1, 2], vec![2, 4]);
    assert!(matches!(
        validate_verify_cert(&ov),
        Err(CE::OverlappingFusionSets { .. })
    ));
    let mut bm = cert;
    bm.steps[1].justification = SJ::LawMulti {
        law: Law::DeadPruning,
        sides: vec![valid_witness(9), valid_witness(4)],
    };
    assert!(matches!(
        validate_verify_cert(&bm),
        Err(CE::NonCanonicalLawSides { .. })
    ));
    let pr = LinearProblem {
        domains: vec![VarDomain::Rat],
        premises: vec![LinearIneq::from_pairs(&[(0, 2)], 1)],
        goal: None,
    };
    let s0 = FarkasStep::Premise(0);
    let rc = FarkasCert {
        steps: vec![s0.clone(), FarkasStep::gomory_cut(0, Int::from(4))],
    };
    let nw = FarkasCert {
        steps: vec![
            s0.clone(),
            FarkasStep::add_scaled(Int::from(-1), 0, Int::one(), 0),
        ],
    };
    assert!(matches!(
        verify_farkas(&pr, &rc),
        Err(FE::CutOnRationalVar { .. })
    ));
    assert!(matches!(
        verify_farkas(&pr, &nw),
        Err(FE::NonPositiveWeight { .. })
    ));
    assert_eq!(
        verify_farkas(&pr, &FarkasCert { steps: vec![s0] }),
        Err(FE::NotContradiction)
    );
    let (mut tc, tb) = build_bkn07_cycle_cert(4);
    assert_eq!(
        (
            decode_termination_cert(&tb)?,
            verify_termination_cert(&tc)?.grade
        ),
        (tc.clone(), Grade::Proved)
    );
    tc.digest = mk_digest(42);
    assert_eq!(verify_termination_cert(&tc), Err(TE::DigestMismatch));
    let (mut vac, _) = build_bkn07_cycle_cert(2);
    vac.scc.call_edges[0].numeric_witnesses[0].witness =
        build_linear_decrease_witness(&Int::zero(), &Int::one());
    assert!(matches!(
        verify_termination_cert(&TerminationCert::new(vac.scc)),
        Err(TE::VacuousLinearPremise { .. })
    ));
    let (zc, zm, zi) = build_deep_neq_zir_fixture(8)?;
    assert_eq!(
        verify_termination_cert_against_zir(&zc, &zm, &zi)?.grade,
        Grade::Proved
    );
    let mut bz = zc.scc;
    bz.call_edges.clear();
    assert!(verify_termination_cert_against_zir(&TerminationCert::new(bz), &zm, &zi).is_err());
    let (bef, aft, mut sc, si, sx) = build_six_table_fixture(4)?;
    assert_eq!(
        verify_combined_cert(&bef, &aft, &sc, &si, &sx)?.grade,
        Grade::Proved
    );
    sc.final_addr = mk_digest(12345);
    assert!(verify_combined_cert(&bef, &aft, &sc, &si, &sx).is_err());
    Ok(())
}

fn mk_r23_pair(n: usize) -> (DischargeRequest<'static>, DischargeConfig) {
    let mut si = StringInterner::new();
    let xs: Vec<SymId> = (0..n).map(|i| si.intern(&format!("x{i}"))).collect();
    let ys: Vec<SymId> = (0..n).map(|i| si.intern(&format!("y{i}"))).collect();
    let binders = xs
        .iter()
        .chain(ys.iter())
        .map(|&v| ObligationBinder::new(v, BinderDomain::Int))
        .collect();
    let premises = (0..n)
        .map(|i| {
            PE::eq(
                PE::var(xs[i]),
                PE::binary(BinOp::Add, PE::var(ys[i]), PE::int_lit(1)),
            )
        })
        .collect();
    let lhs = xs[1..].iter().fold(PE::var(xs[0]), |a, &v| {
        PE::binary(BinOp::Add, a, PE::var(v))
    });
    let rhs = PE::binary(
        BinOp::Add,
        ys[1..].iter().fold(PE::var(ys[0]), |a, &v| {
            PE::binary(BinOp::Add, a, PE::var(v))
        }),
        PE::int_lit(n as i64),
    );
    let mut req = DischargeRequest::soundness("r23", binders, PE::eq(lhs, rhs));
    req.premises = premises;
    (req, DischargeConfig::default())
}

fn mk_pres_input(n: usize) -> PresTuple {
    let mut si = StringInterner::new();
    let v0 = si.intern("v0");
    let sum = (0..n).fold(PE::var(v0), |a, _| {
        PE::binary(BinOp::Add, a, PE::int_lit(1))
    });
    let prem = PE::binary(BinOp::Ge, sum, PE::int_lit(n as i64 + 1));
    (
        LawContext::new(),
        vec![v0],
        vec![prem],
        PE::binary(BinOp::Ge, PE::var(v0), PE::int_lit(0)),
    )
}

fn mk_farkas_chain(n: usize) -> (LinearProblem, FarkasCert) {
    let mut premises: Vec<_> = (0..n)
        .map(|i| LinearIneq::from_pairs(&[(i as u32, 1), ((i + 1) as u32, -1)], -1))
        .collect();
    premises.push(LinearIneq::from_pairs(&[(n as u32, 1)], -1));
    let mut steps: Vec<FarkasStep> = (0..=n as u32).map(FarkasStep::Premise).collect();
    steps.push(FarkasStep::NegatedGoal);
    let mut cur = (n + 1) as u32;
    for i in 0..=n as u32 {
        steps.push(FarkasStep::add_scaled(Int::one(), cur, Int::one(), i));
        cur = (steps.len() - 1) as u32;
    }
    let goal = Some(LinearIneq::from_pairs(&[(0, 1)], -(n as i64) - 1));
    (
        LinearProblem {
            domains: vec![VarDomain::Int; n + 1],
            premises,
            goal,
        },
        FarkasCert { steps },
    )
}

fn scale_lin<I, R>(name: &str, n: usize, setup: fn(usize) -> I, run: fn(&I) -> R) -> Res {
    let r = check_scaling_allocating(name, n, 5, setup, run)?;
    r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    r.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        r.work_ratio < HARD_LIMIT_RATIO,
        "{} {:.2}x (pref {PREFERRED_RATIO}x)",
        r.name,
        r.work_ratio
    );
    eprintln!(
        "[{}] {:?} {:.2}x bytes={:?}",
        r.name, r.metric, r.work_ratio, r.bytes_ratio
    );
    Ok(())
}

#[test]
fn core0_pmu_verify_replay_scaling_and_negative_controls() -> Res {
    scale_lin(
        "verify_cert_64_to_512",
        64,
        |n| RawBytes(build_mixed_verify_cert(n).1),
        |r| {
            let Ok(c) = decode_verify_cert(&r.0) else {
                return 0;
            };
            let ok = validate_verify_cert(&c).is_ok();
            let rep = replay_linear_witnesses(&c).unwrap_or(0);
            assert!(ok && rep > 0);
            rep
        },
    )?;
    scale_lin(
        "six_table_16_to_128",
        16,
        |n| build_six_table_fixture(n).ok(),
        |fx| {
            let Some((b, a, c, i, x)) = fx else {
                return false;
            };
            let ok = verify_combined_cert(b, a, c, i, x).is_ok_and(|r| r.grade == Grade::Proved);
            assert!(ok);
            ok
        },
    )?;
    scale_lin("farkas_chain_64_to_512", 64, mk_farkas_chain, |(p, c)| {
        let ok = verify_farkas(p, c).is_ok();
        assert!(ok);
        ok
    })?;
    scale_lin(
        "presburger_linform_64_to_512",
        64,
        mk_pres_input,
        |(l, v, p, g)| {
            let ok = matches!(
                prove_presburger_with_kernel(l, v, p, g, OmegaWorkBudget::default()),
                Ok(KernelOmegaOutcome::Proved { .. })
            );
            assert!(ok);
            ok
        },
    )?;
    scale_lin("discharge_r23_32_to_256", 32, mk_r23_pair, |(q, g)| {
        let v = discharge_obligation(q, g);
        assert!(v.is_proved());
        v
    })?;
    let r_o1 = check_scaling(
        "tier_policy_o1",
        64,
        5,
        |n| n,
        |&n| {
            let mut rej = 0usize;
            for i in 0..256 {
                let cat = ObligationCategory::SoundnessOrSafety;
                rej += usize::from(
                    evaluate_tier_policy(BuildPolicy::STRICT, cat, ((i + n) & 1) == 0).is_reject(),
                );
            }
            rej
        },
    )?;
    r_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    r_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!(
        "[{}] {:?} {:.2}x bytes={:?}",
        r_o1.name, r_o1.metric, r_o1.work_ratio, r_o1.bytes_ratio
    );
    let r_log = check_scaling(
        "halving_log",
        16,
        5,
        |n| Int::from((n as i64) * 1_000_000),
        |h| shrink_int_halving(h, |v| !v.is_zero()).1,
    )?;
    r_log.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    r_log.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!(
        "[{}] {:?} {:.2}x bytes={:?}",
        r_log.name, r_log.metric, r_log.work_ratio, r_log.bytes_ratio
    );
    scale_lin(
        "bkn07_lex_16_to_128",
        16,
        |n| RawBytes(build_bkn07_cycle_cert(n).1),
        |r| {
            let ok = decode_termination_cert(&r.0)
                .ok()
                .and_then(|c| verify_termination_cert(&c).ok())
                .is_some_and(|v| v.grade == Grade::Proved);
            assert!(ok);
            ok
        },
    )?;
    scale_lin(
        "term_zir_neq_16_to_128",
        16,
        |n| build_deep_neq_zir_fixture(n).ok(),
        |fx| {
            let Some((c, m, i)) = fx else {
                return false;
            };
            let ok = verify_termination_cert_against_zir(c, m, i)
                .is_ok_and(|v| v.grade == Grade::Proved);
            assert!(ok);
            ok
        },
    )?;
    let q_err = check_scaling(
        "neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            acc
        },
    );
    assert!(matches!(q_err, Err(BenchError::WorkLimitExceeded { .. })));
    let ra = check_scaling("neg_alloc", 64, 3, |n| n, |&n| vec![1u8; n])?;
    assert!(matches!(
        ra.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let rz = check_scaling("neg_zero", 64, 3, |n| n, |&n| black_box(n ^ 7))?;
    assert!(matches!(
        rz.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    assert!(matches!(
        rz.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }),
        Err(BenchError::WorkBelowMinimum { .. })
    ));
    Ok(())
}
