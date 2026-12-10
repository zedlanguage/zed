//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`WorkMetric::RetiredInstructions`
//! and `CountingAllocator`) + fail-closed negative controls for `R9-02c/ring2-crypto` and
//! `R9-02c/self-proofs`:
//! 1. Linear `1x -> 8x` encrypted TLS 1.3 (`TLS_CHACHA20_POLY1305_SHA256`) record seal + open
//!    throughput (`1024 -> 8192 B`, `<= 9.0x` work & bytes, `BytesExpectation::MustAllocate`);
//! 2. Linear `1x -> 8x` 3-cert X.509 CA-chain + `--replay-only` self-proof bundle audit batch
//!    (`4 -> 32`, `<= 9.0x` work & bytes, `BytesExpectation::MustAllocate`);
//! 3. `O(1)` zero-allocation RFC 6125 DNS/wildcard hostname-match fast path over `512 -> 4096`
//!    host tables (`<= 1.5x` work, `BytesExpectation::ExpectZero`, `0 -> 0 B`);
//! 4. Fail-closed negative controls: quadratic `WorkLimitExceeded` and `UnexpectedAllocation`.

#![forbid(unsafe_code)]

#[path = "support/r9_tls_pki.rs"]
mod pki;

use std::error::Error;

use pki::{NOW_UTC, TestPki, build_test_pki};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating, keep,
};
use zed_driver::{
    CompileConfig, CompiledUnit, SelfProofBundle, audit_self_proof_bundle, build_self_proof_bundle,
    compile_source,
};
use zed_rt::{TlsRecordState, X509SigAlg, match_dns_pattern, verify_certificate_chain};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct ChainAndOracleFixture {
    pki: TestPki,
    unit: CompiledUnit,
    bundle: SelfProofBundle,
}

fn build_chain_and_oracle_fixture() -> Result<ChainAndOracleFixture, Box<dyn Error>> {
    let pki = build_test_pki(X509SigAlg::RsaPssSha256)?;
    assert!(
        !pki.root_der.is_empty()
            && pki.root_key.public_key().modulus_len() == 256
            && pki.inter_key.public_key().modulus_len() == 256
            && pki.leaf_key.public_key().modulus_len() == 256
    );
    let unit = compile_source(
        "r9_scaling_self_proof.zed",
        "f(x: int) -> int = x * 3 + 1;\nmain() -> int = f(13);\n",
        CompileConfig::default(),
    )?;
    assert!(!unit.has_errors());
    let bundle = build_self_proof_bundle(&unit, "r9_scaling_self_proof")?;
    Ok(ChainAndOracleFixture { pki, unit, bundle })
}

fn assert_linear_report(rep: &ScalingReport) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_tls_self_proofs_wire_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.5 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "work ratio {:.2}x > {PREFERRED_RATIO:.1}x in `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "bytes ratio {:.2}x > {PREFERRED_RATIO:.1}x in `{}`",
            br,
            rep.name
        );
    }
    Ok(())
}

#[test]
fn tls13_record_throughput_linear_scaling() -> BenchRes {
    // 1x -> 8x encrypted TLS 1.3 record seal + open throughput (`1024 -> 8192 B`).
    let key = [0x42u8; 32];
    let iv = [0x11u8; 12];
    let rep = check_scaling_allocating(
        "r9_tls13_record_seal_open_1024_to_8192",
        1_024,
        5,
        |n| -> Vec<u8> { (0..n).map(|i| ((i * 29 + 5) & 0xff) as u8).collect() },
        |pt| {
            let mut tx = TlsRecordState::new(key, iv, key, iv);
            let mut rx = TlsRecordState::new(key, iv, key, iv);
            let mut acc = 0usize;
            for _ in 0..4 {
                let frame = tx
                    .seal_record(23, black_box(pt.as_slice()), 0)
                    .expect("seal");
                let (_, opened) = rx.open_record(black_box(frame.as_slice())).expect("open");
                keep(&opened);
                acc = acc.wrapping_add(opened.len());
            }
            black_box(acc)
        },
    )?;
    assert_linear_report(&rep)
}

#[test]
fn x509_chain_and_self_proof_replay_batch_linear_scaling() -> BenchRes {
    // 1x -> 8x batch (`4 -> 32`) of full 3-cert X.509 RSA-PSS chain + `--replay-only` self-proof audit.
    let fx = build_chain_and_oracle_fixture()?;
    let rep = check_scaling_allocating(
        "r9_x509_chain_and_self_proof_replay_4_to_32",
        4,
        3,
        |n| n,
        |&count| {
            let mut total_verified = 0usize;
            for _ in 0..count {
                let chain = verify_certificate_chain(
                    black_box(&[fx.pki.leaf_der.as_slice(), fx.pki.inter_der.as_slice()]),
                    &fx.pki.trust_store,
                    "api.service.example.com",
                    NOW_UTC,
                )
                .expect("valid chain");
                let (_, _, subjects) =
                    audit_self_proof_bundle(&fx.unit, &fx.bundle, true).expect("valid bundle");
                total_verified += chain.verified_links + subjects;
            }
            black_box(total_verified)
        },
    )?;
    assert_linear_report(&rep)
}

#[test]
fn hostname_match_o1_zero_alloc_fast_path() -> BenchRes {
    // O(1) <= 1.5x work, 0 -> 0 B (`ExpectZero`) RFC 6125 hostname matcher over `512 -> 4096` host table.
    let rep = check_scaling(
        "r9_tls_hostname_match_o1_zero_alloc_512_to_4096",
        512,
        5,
        |n| -> Vec<String> {
            (0..n)
                .map(|i| format!("node{i:05}.service.example.com"))
                .collect()
        },
        |hosts| {
            let sample = hosts[hosts.len() / 2].as_str();
            let mut hits = 0usize;
            for _ in 0..512 {
                let ok = match_dns_pattern(black_box("*.service.example.com"), black_box(sample));
                let bad = match_dns_pattern(black_box("*.*.example.com"), black_box(sample));
                let ip_rej = match_dns_pattern(black_box("*.0.0.1"), black_box("127.0.0.1"));
                hits += usize::from(ok && !bad && !ip_rej);
            }
            black_box(hits)
        },
    )?;
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_tls_self_proofs_wire_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={} -> {} B",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn scaling_negative_controls_fail_closed() -> BenchRes {
    // Negative control 1: quadratic O(n^2) loop MUST fail with WorkLimitExceeded.
    let quad = check_scaling(
        "r9_tls_self_proofs_neg_quadratic_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) as u64).wrapping_mul(17));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control did not fail closed: {quad:?}"
    );

    // Negative control 2: allocating closure MUST fail ExpectZero with UnexpectedAllocation.
    let alloc_rep = check_scaling(
        "r9_tls_self_proofs_neg_unexpected_alloc_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u8> = (0..n).map(|i| (i & 0xff) as u8).collect();
            keep(&buf);
            black_box(buf.len())
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "UnexpectedAllocation negative control did not fire"
    );
    Ok(())
}
