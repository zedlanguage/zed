//! Hardware-PMU `1x`-vs-`8x` scaling benchmarks for `zed-verify`:
//! 1. Difference-constraint negative-cycle Farkas replay (`O(n)`).
//! 2. UTVPI Gomory–Chvátal parity-chain replay (`O(n)`).
//! 3. `VerifyCert` binary encode + decode + structural validate + BLAKE3 digest (`O(n)`).

use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling,
};
use zed_hash::{Domain, Hasher};
use zed_num::Int;
use zed_verify::{
    AlgebraLawId, BuilderKind, DomainFactKind, FarkasCert, FarkasConclusion, FarkasStep,
    FusionCert, LinearIneq, LinearProblem, LinearWitness, RewriteStep, StepJustification,
    VarDomain, VerifyCert, decode_verify_cert, encode_verify_cert, validate_verify_cert,
    verify_cert_digest, verify_farkas,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn build_diff_cycle(n: usize) -> (LinearProblem, FarkasCert) {
    let mut premises = Vec::with_capacity(n);
    for i in 0..n - 1 {
        premises.push(LinearIneq::from_pairs(
            &[(i as u32, 1), ((i + 1) as u32, -1)],
            0,
        ));
    }
    premises.push(LinearIneq::from_pairs(&[(0, -1), ((n - 1) as u32, 1)], -1));
    let mut steps = Vec::with_capacity(2 * n - 1);
    steps.push(FarkasStep::Premise(0));
    let mut acc = 0u32;
    for i in 1..n {
        let p_step = steps.len() as u32;
        steps.push(FarkasStep::Premise(i as u32));
        let sum_step = steps.len() as u32;
        steps.push(FarkasStep::add_scaled(Int::one(), acc, Int::one(), p_step));
        acc = sum_step;
    }
    let problem = LinearProblem {
        domains: vec![VarDomain::Int; n],
        premises,
        goal: None,
    };
    (problem, FarkasCert { steps })
}

fn build_utvpi_cut_chain(n: usize) -> (LinearProblem, FarkasCert) {
    // 2*x_0 <= 1 => x_0 <= 0;
    // 2*(x_i - x_{i-1}) <= 1 => x_i - x_{i-1} <= 0 (via Gomory cut);
    // -2*x_{n-1} <= -1 => -x_{n-1} <= -1; sum all => 0 <= -1.
    let mut premises = Vec::with_capacity(n + 1);
    premises.push(LinearIneq::from_pairs(&[(0, 2)], 1));
    for i in 1..n {
        premises.push(LinearIneq::from_pairs(
            &[((i - 1) as u32, -2), (i as u32, 2)],
            1,
        ));
    }
    premises.push(LinearIneq::from_pairs(&[((n - 1) as u32, -2)], -1));

    let mut steps = Vec::with_capacity(3 * n + 2);
    steps.push(FarkasStep::Premise(0));
    steps.push(FarkasStep::gomory_cut(0, Int::from(2)));
    let mut acc = 1u32;
    for i in 1..=n {
        let p_step = steps.len() as u32;
        steps.push(FarkasStep::Premise(i as u32));
        let cut_step = steps.len() as u32;
        steps.push(FarkasStep::gomory_cut(p_step, Int::from(2)));
        let sum_step = steps.len() as u32;
        steps.push(FarkasStep::add_scaled(
            Int::one(),
            acc,
            Int::one(),
            cut_step,
        ));
        acc = sum_step;
    }
    let problem = LinearProblem {
        domains: vec![VarDomain::Int; n],
        premises,
        goal: None,
    };
    (problem, FarkasCert { steps })
}

fn build_verify_cert(n: usize) -> VerifyCert {
    let initial = Hasher::hash_str(Domain::Zir, "init");
    let mut cur = initial;
    let mut steps = Vec::with_capacity(n);
    let tiny_linear = LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![
                LinearIneq::from_pairs(&[(0, 1)], 0),
                LinearIneq::from_pairs(&[(0, -1)], -1),
            ],
            goal: None,
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::Premise(1),
                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
            ],
        },
    };
    for i in 0..n {
        let next = Hasher::hash_bytes(Domain::Zir, &(i as u64).to_le_bytes());
        let justification = match i % 3 {
            0 => StepJustification::Law {
                law: AlgebraLawId::ALL[i % AlgebraLawId::ALL.len()],
                side: None,
            },
            1 => StepJustification::DomainFact {
                kind: DomainFactKind::BoundsCheck,
                witness: tiny_linear.clone(),
            },
            _ => StepJustification::Fusion(FusionCert {
                builder: BuilderKind::Appender,
                producers: vec![(2 * i) as u32],
                consumers: vec![(2 * i + 1) as u32],
                fused: (2 * i + 2) as u32,
            }),
        };
        steps.push(RewriteStep {
            before: cur,
            after: next,
            matched: vec![i as u32],
            justification,
        });
        cur = next;
    }
    VerifyCert {
        initial,
        final_addr: cur,
        steps,
    }
}

fn assert_scaling(report: &ScalingReport) {
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({:?} -> {:?}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    assert!(
        !report.above_preferred && report.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x exceeded {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
    );
    assert!(
        report.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} must observe heap allocations",
        report.name,
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes_ratio {:.2}x exceeded {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO,
        );
    }
}

#[test]
fn zed_verify_linear_scaling_suite() {
    let diff_rep = check_scaling(
        "farkas_replay_diff_cycle",
        400,
        3,
        build_diff_cycle,
        |(problem, cert)| {
            let res = verify_farkas(problem, cert);
            assert_eq!(res, Ok(FarkasConclusion::Infeasible));
            black_box(res)
        },
    )
    .expect("diff cycle benchmark");
    assert_scaling(&diff_rep);

    let utvpi_rep = check_scaling(
        "farkas_replay_utvpi_cuts",
        400,
        3,
        build_utvpi_cut_chain,
        |(problem, cert)| {
            let res = verify_farkas(problem, cert);
            assert_eq!(res, Ok(FarkasConclusion::Infeasible));
            black_box(res)
        },
    )
    .expect("utvpi cut benchmark");
    assert_scaling(&utvpi_rep);

    let codec_rep = check_scaling(
        "cert_encode_decode_validate_digest",
        250,
        3,
        build_verify_cert,
        |cert| {
            let bytes = encode_verify_cert(cert);
            let dec = decode_verify_cert(&bytes);
            assert!(dec.is_ok());
            let dig = dec.as_ref().ok().map(|decoded| {
                assert_eq!(validate_verify_cert(decoded), Ok(()));
                verify_cert_digest(decoded)
            });
            black_box((bytes, dec, dig))
        },
    )
    .expect("cert codec + validate benchmark");
    assert_scaling(&codec_rep);
}
