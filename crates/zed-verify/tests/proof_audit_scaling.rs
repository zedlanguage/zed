//! Hardware-PMU `1x -> 8x` scaling benchmarks for `R6-03/tactics-audit`
//! (`ZED_BENCH_REQUIRE_PMU=1`):
//! 1. Omega/Presburger linear chain certification + independent `verify_farkas`
//!    replay (`O(N log N)` work `<= 9.0x`, `MustAllocate`).
//! 2. `BilinearCert` conformance catalog batch verification (`O(N)` work
//!    `<= 9.0x`, `MustAllocate`).
//! 3. `ProofArtifactCache` `--replay-only` `O(1)` lookup (`<= 1.5x`,
//!    `ExpectZero` `0 -> 0 B` heap allocations).
//! 4. Quadratic `O(N^2)` and unexpected-allocation negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_hash::{Digest, Domain, Hasher};
use zed_num::Int;
use zed_verify::{
    BilinearCatalogKind, BilinearCert, BilinearReport, FarkasCert, LinearIneq, LinearProblem,
    LinearWitness, OmegaVerdict, OmegaWorkBudget, PROOF_KERNEL_VERSION, ProofArtifactCache,
    ProofCacheKey, ReplayContext, VarDomain, WitnessBlock, WitnessKind, ZedProofArtifact,
    bilinear_catalog_cert, encode_linear_witness, linear_witness_digest, prove_presburger_linear,
    verify_bilinear_cert,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_linear_alloc(report: &ScalingReport) -> Result<(), BenchError> {
    println!(
        "[scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.small_n,
        report.large_n,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.metric
    );
    Ok(())
}

fn assert_constant_zero_alloc(report: &ScalingReport) -> Result<(), BenchError> {
    println!(
        "[scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.small_n,
        report.large_n,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn build_chain_problem(n: usize) -> LinearProblem {
    let mut premises = Vec::with_capacity(n + 1);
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

fn build_bilinear_batch(n: usize) -> Vec<BilinearCert> {
    let all = BilinearCatalogKind::ALL;
    (0..n)
        .map(|i| bilinear_catalog_cert(all[i % all.len()]))
        .collect()
}

struct ReplayCacheFixture {
    cache: Option<ProofArtifactCache>,
    probe_keys: Vec<Digest>,
}

fn build_replay_cache_fixture(n: usize) -> ReplayCacheFixture {
    let mut entries = Vec::with_capacity(n);
    let mut probe_keys = Vec::with_capacity(64);
    for i in 0..n {
        let bound = (i as i64) + 1;
        let prob = LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![
                LinearIneq::from_pairs(&[(0, 1)], bound),
                LinearIneq::from_pairs(&[(0, -1)], -(bound + 1)),
            ],
            goal: None,
        };
        let witness = LinearWitness {
            problem: prob,
            cert: FarkasCert {
                steps: vec![
                    zed_verify::FarkasStep::Premise(0),
                    zed_verify::FarkasStep::Premise(1),
                    zed_verify::FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
                ],
            },
        };
        let subj = linear_witness_digest(&witness);
        let payload = encode_linear_witness(&witness);
        let block = WitnessBlock::new(WitnessKind::LinearCert, payload);
        let mut h = Hasher::new(Domain::Cert);
        h.write_str("r6.proof_audit_scaling.iface");
        h.write_u64(i as u64);
        let key = ProofCacheKey::new(subj, PROOF_KERNEL_VERSION, Vec::new(), vec![h.finish()]);
        if probe_keys.len() < 64 {
            probe_keys.push(key.key_digest());
        }
        entries.push((subj, key, block));
    }
    let cache = ZedProofArtifact::build(PROOF_KERNEL_VERSION, entries)
        .ok()
        .and_then(|art| ProofArtifactCache::from_verified(art, &ReplayContext::new()).ok())
        .map(|(c, _)| c);
    ReplayCacheFixture { cache, probe_keys }
}

#[test]
fn r6_proof_audit_pmu_scaling_suite() -> BenchRes {
    let budget = OmegaWorkBudget::DEFAULT;

    // 1. O(N log N) Omega/Presburger linear chain certification + verify_farkas (MustAllocate).
    //    Returns OmegaVerdict outside measured closure so Drop incurs zero teardown noise!
    let r_omega = check_scaling(
        "omega_presburger_chain_cert_64_to_512",
        64,
        8,
        build_chain_problem,
        |problem| {
            let verdict = prove_presburger_linear(problem, budget);
            assert!(matches!(verdict, OmegaVerdict::Proved { .. }));
            black_box(verdict)
        },
    )?;
    assert_linear_alloc(&r_omega)?;

    // 2. O(N) BilinearCert conformance catalog batch verification (MustAllocate).
    //    Returns Vec<BilinearReport> so Drop happens outside measured PMU window!
    let r_bilin = check_scaling(
        "bilinear_catalog_batch_verify_32_to_256",
        32,
        8,
        build_bilinear_batch,
        |batch| {
            let mut out: Vec<BilinearReport> = Vec::with_capacity(batch.len());
            for cert in batch {
                if let Ok(rep) = verify_bilinear_cert(cert) {
                    out.push(rep);
                }
            }
            assert_eq!(out.len(), batch.len());
            black_box(out)
        },
    )?;
    assert_linear_alloc(&r_bilin)?;

    // 3. O(1) ProofArtifactCache --replay-only lookup (<= 1.5x, ExpectZero 0 -> 0 B).
    let r_cache = check_scaling(
        "proof_artifact_replay_cache_o1_lookup_128_to_1024",
        128,
        8,
        build_replay_cache_fixture,
        |fix| {
            let mut hits = 0u64;
            if let Some(cache) = &fix.cache {
                for _ in 0..8 {
                    for &kd in &fix.probe_keys {
                        if let Some((b, w)) = cache.lookup_by_key_digest(kd) {
                            hits = hits
                                .wrapping_add(u64::from(b.subject_digest.as_bytes()[0]))
                                .wrapping_add(w.payload.len() as u64);
                        }
                    }
                }
            }
            assert!(hits > 0);
            black_box(hits)
        },
    )?;
    assert_constant_zero_alloc(&r_cache)?;

    // 4. Negative controls (quadratic & ExpectZero violation).
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_proof_audit",
        64,
        8,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 31) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "neg_ctrl_alloc_under_expect_zero_proof_audit",
        64,
        8,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
