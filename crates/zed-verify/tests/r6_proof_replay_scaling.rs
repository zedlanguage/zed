//! Hardware-PMU `1x -> 8x` scaling benchmarks for [`zed_verify::proof_replay`]
//! (`R6-03/proof-replay`):
//! 1. `O(|artifact|)` binary decode + `--replay-only` verification (`128 -> 1,024`
//!    subjects, `BytesExpectation::MustAllocate`, `<= 9.0x` preferred).
//! 2. `O(1)` steady-state zero-allocation interface-pinned [`ProofArtifactCache`]
//!    lookup (`1,024 -> 8,192` cached entries, fixed query count,
//!    `BytesExpectation::ExpectZero` `0 -> 0 B`, `<= 1.5x`).
//! 3. Quadratic `O(n^2)` and allocating `ExpectZero` negative controls proving
//!    every scaling and zero-allocation check can fail.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, WorkExpectation,
    check_scaling,
};
use zed_hash::{Digest, Domain, Hasher};
use zed_verify::{
    CostBoundsSummary, CostCert, CostClaim, CostClaimKind, CostExpr, Grade, MemoryContract,
    PROOF_KERNEL_VERSION, ProofArtifactCache, ProofCacheKey, ReplayContext, SizeVar, WitnessBlock,
    WitnessKind, ZedProofArtifact, decode_proof_artifact, encode_cost_cert, encode_proof_artifact,
    verify_proof_artifact_replay_only,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn digest_for(tag: &str, idx: u64) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(tag);
    h.write_u64(idx);
    h.finish()
}

fn build_artifact(n: usize) -> ZedProofArtifact {
    let n_var = CostExpr::var(SizeVar::Param(0));
    let iface = digest_for("interface::Map", 0);
    let dec = digest_for("decides::Eq", 0);
    let mut entries = Vec::with_capacity(n);
    for i in 0..n {
        let subj = digest_for("subject", i as u64);
        let cert = CostCert {
            subject_digest: subj,
            unit_cost_required: true,
            summary: CostBoundsSummary {
                work_lb: CostExpr::constant(1),
                work_ub: CostExpr::constant(2)
                    .mul(&n_var)
                    .add(&CostExpr::constant(1)),
                depth_ub: CostExpr::constant(1),
                alloc_bytes_ub: CostExpr::zero(),
                stack_bytes_ub: 64,
                fused: true,
                preallocated_bytes: None,
            },
            work_claim: Some(CostClaim {
                kind: CostClaimKind::BigO,
                bound: n_var.clone(),
            }),
            depth_claim: Some(CostClaim {
                kind: CostClaimKind::BigO,
                bound: CostExpr::constant(1),
            }),
            super_linearithmic_reason: None,
            memory_contract: MemoryContract {
                noalloc: true,
                preallocated_bytes: None,
                fused: true,
                stack_bytes_limit: Some(256),
            },
        };
        let key = ProofCacheKey::from_interface_provider(
            subj,
            vec![dec],
            vec![iface],
            digest_for("provider_impl", i as u64),
        );
        let block = WitnessBlock::new(WitnessKind::CostCert, encode_cost_cert(&cert));
        entries.push((subj, key, block));
    }
    match ZedProofArtifact::build(PROOF_KERNEL_VERSION, entries) {
        Ok(art) => art,
        Err(_) => ZedProofArtifact {
            kernel_version: PROOF_KERNEL_VERSION,
            subjects: Vec::new(),
            witnesses: Vec::new(),
        },
    }
}

struct LookupFixture {
    cache: Option<ProofArtifactCache>,
    queries: Vec<ProofCacheKey>,
}

fn build_lookup_fixture(n: usize) -> LookupFixture {
    let art = build_artifact(n);
    let queries: Vec<ProofCacheKey> = (0..512)
        .map(|q| {
            let idx = (q * 17) % n;
            art.subjects[idx].cache_key.clone()
        })
        .collect();
    let cache = ProofArtifactCache::from_verified(art, &ReplayContext::new())
        .ok()
        .map(|(c, _)| c);
    LookupFixture { cache, queries }
}

#[test]
fn proof_replay_pmu_scaling_and_negative_controls() -> BenchRes {
    // 1. O(|artifact|) binary decode + cold-cache `--replay-only` verification (`MustAllocate`, <= 9.0x)
    let decode_replay = check_scaling(
        "proof_replay_decode_and_verify",
        128,
        3,
        |n| {
            let art = build_artifact(n);
            (encode_proof_artifact(&art), n)
        },
        |(wire, expected_n)| {
            let decoded = decode_proof_artifact(wire);
            let mut verified = 0usize;
            if let Ok(art) = decoded
                && let Ok(rep) = verify_proof_artifact_replay_only(&art, &ReplayContext::new())
                && rep.grade == Grade::Proved
            {
                verified = rep.verified_subjects.len();
            }
            assert_eq!(verified, *expected_n);
            black_box(verified)
        },
    )?;
    eprintln!(
        "[proof_replay_decode_and_verify] work={:.2}x ({} -> {} {:?}), bytes={:?} ({} -> {} B)",
        decode_replay.work_ratio,
        decode_replay.work_small,
        decode_replay.work_large,
        decode_replay.metric,
        decode_replay.bytes_ratio,
        decode_replay.bytes_small,
        decode_replay.bytes_large,
    );
    decode_replay.assert_bytes(BytesExpectation::MustAllocate)?;
    decode_replay.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        decode_replay.work_ratio <= PREFERRED_RATIO,
        "work_ratio {:.2}x exceeded preferred {PREFERRED_RATIO:.1}x",
        decode_replay.work_ratio
    );
    if let Some(br) = decode_replay.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "bytes_ratio {br:.2}x exceeded preferred {PREFERRED_RATIO:.1}x"
        );
    }

    // 2. O(1) steady-state zero-alloc interface-pinned cache lookup (`ExpectZero`, <= 1.5x)
    let o1_lookup = check_scaling(
        "proof_cache_key_lookup_o1_zero_alloc",
        1_024,
        3,
        build_lookup_fixture,
        |fx| {
            let mut hits = 0usize;
            if let Some(cache) = &fx.cache {
                for key in &fx.queries {
                    if cache.lookup_key(key).is_some() {
                        hits += 1;
                    }
                }
            }
            assert_eq!(hits, fx.queries.len());
            black_box(hits)
        },
    )?;
    eprintln!(
        "[proof_cache_key_lookup_o1_zero_alloc] work={:.2}x ({} -> {} {:?}), bytes={} -> {} B",
        o1_lookup.work_ratio,
        o1_lookup.work_small,
        o1_lookup.work_large,
        o1_lookup.metric,
        o1_lookup.bytes_small,
        o1_lookup.bytes_large,
    );
    o1_lookup.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        o1_lookup.work_ratio <= 1.5,
        "O(1) cache lookup ratio {:.2}x exceeded 1.5x",
        o1_lookup.work_ratio
    );

    // 3. Negative control A: quadratic O(n^2) work must trip the linear hard cap.
    let quad_neg = check_scaling(
        "proof_replay_negative_control_quadratic",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    match quad_neg {
        Err(err) => {
            eprintln!("[proof_replay_negative_control_quadratic] rejected as expected: {err}")
        }
        Ok(rep) => {
            assert!(
                rep.work_ratio > HARD_LIMIT_RATIO,
                "quadratic negative control did not exceed {HARD_LIMIT_RATIO:.1}x: {:.2}x",
                rep.work_ratio
            );
            assert!(
                rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
                    .is_err()
            );
        }
    }

    // 4. Negative control B: heap allocation inside an ExpectZero check must fail.
    let alloc_neg = check_scaling(
        "proof_replay_negative_control_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        alloc_neg
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );
    Ok(())
}
