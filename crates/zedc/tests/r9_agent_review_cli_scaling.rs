//! Pinned hardware-PMU `1x -> 8x` scaling and negative-control suite for
//! `R9-04c/agent-review-surface` and `R9-02c/verification-hardening`:
//! - `O(1)` `ExpectZero` (`<= 1.5x`, `0 -> 0 B`) `explain` catalog lookup (`64 -> 512` entries)
//! - `O(N)` linear (`<= 9.0x`, `MustAllocate`) `ZEDRLOG3` Merkle chain build+verify (`64 -> 512` events)
//! - `O(N)` linear (`<= 9.0x`, `MustAllocate`) `spec` + `context` extraction (`16 -> 128` functions)
//! - Negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`, `SublinearLimitExceeded`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_diag::{RuleIndex, all_rules, lookup_rule};
use zed_driver::{CompileConfig, SyntaxMode, compile_source_with_mode};
use zed_rt::replay::{
    ReplayEvent, ReplayLog, ReplayMerkleChain, ReplayWaveStamp, verify_replay_merkle_chain,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_report(rep: &ScalingReport) {
    println!(
        "[r9_agent_review_cli_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn assert_linear(rep: &ScalingReport, min_work: f64, max_work: f64, max_bytes: f64) -> TestRes {
    log_report(rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear {
        min_ratio: min_work,
    })?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn build_catalog_fixture(n: usize) -> (RuleIndex, Vec<String>) {
    let rules = all_rules();
    let mut codes = Vec::with_capacity(n);
    for i in 0..n {
        if i < rules.len() {
            codes.push(rules[i].code.to_owned());
        } else {
            codes.push(format!("E_SYNTH_BENCH_{i:04}"));
        }
    }
    let queries: Vec<String> = (0..16)
        .map(|k| codes[(k * 13 + n / 2) % n].clone())
        .collect();
    let index = RuleIndex::from_codes(codes);
    (index, queries)
}

fn build_replay_log_fixture(n: usize) -> (ReplayLog, [u8; 32]) {
    let mut events = Vec::with_capacity(n);
    for i in 0..n {
        if i % 4 == 0 {
            events.push(ReplayEvent::WaveBoundary {
                stamp: ReplayWaveStamp::new((i / 4) as u64, i as u64),
                input_digest: i as u64 * 31,
            });
        } else {
            events.push(ReplayEvent::StdoutWrite {
                bytes: format!("event-{i:04}\n").into_bytes(),
            });
        }
    }
    let log = ReplayLog::from_events(events).with_initial_monotonic_ns(42_000);
    (log, [0x42u8; 32])
}

fn gen_chain_module(n: usize) -> String {
    let mut src = String::with_capacity(n * 64 + 64);
    for i in 0..n {
        if i + 1 < n {
            let _ = writeln!(src, "fn_{i}(x: int) -> int = fn_{}(x + 1);", i + 1);
        } else {
            let _ = writeln!(src, "fn_{i}(x: int) -> int = x + {i};");
        }
    }
    src.push_str("main() -> int = fn_0(1);\n");
    src
}

#[test]
fn explain_merkle_and_spec_context_scale_o1_and_linear_1x_to_8x() -> TestRes {
    // 1. O(1) ExpectZero (<= 1.5x, 0 -> 0 B): `explain` catalog lookup across 64 -> 512 entries.
    let explain_rep = check_scaling(
        "r9_explain_catalog_lookup_o1_64_to_512",
        64,
        5,
        build_catalog_fixture,
        |(index, queries)| {
            let mut hits = 0usize;
            for _ in 0..128 {
                for q in queries {
                    if let Some(pos) = index.get(black_box(q.as_str())) {
                        hits += pos + 1;
                    }
                    if let Some(rule) = lookup_rule(black_box("E_UNHANDLED_FAILURE")) {
                        hits += rule.code.len();
                    }
                }
            }
            black_box(hits);
        },
    )?;
    log_report(&explain_rep);
    explain_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    explain_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    // 2. O(N) linear (<= 9.0x, MustAllocate): ZEDRLOG3 BLAKE3 Merkle build + verify (64 -> 512 events).
    let merkle_rep = check_scaling(
        "r9_zedrlog3_merkle_build_verify_64_to_512",
        64,
        5,
        build_replay_log_fixture,
        |(log, key)| {
            let chain = ReplayMerkleChain::build(black_box(log), Some(black_box(key)));
            let verified = verify_replay_merkle_chain(log, &chain, Some(key)).is_ok();
            black_box((chain.merkle_root, verified));
        },
    )?;
    assert_linear(&merkle_rep, 4.0, PREFERRED_RATIO, PREFERRED_RATIO)?;

    // 3. O(N) linear (<= 9.0x, MustAllocate): `spec` + `context` extraction (16 -> 128 functions).
    // Uses `check_scaling_fresh` so `small` and `large` observe identical post-compile heap state
    // rather than `small` reusing glibc free-list chunks left behind by compiling `large`.
    let spec_ctx_rep = check_scaling_fresh(
        "r9_spec_and_context_extract_16_to_128",
        16,
        5,
        |n| {
            let src = gen_chain_module(n);
            let src_len = src.len();
            let unit = compile_source_with_mode(
                "chain.zed",
                &src,
                CompileConfig::default(),
                SyntaxMode::DotAssign,
            )
            .expect("chain module compiles");
            assert!(!unit.has_errors());
            (unit, src_len, n)
        },
        |(unit, src_len, n)| {
            let (fn_cnt, ctx_cnt, keep_alive) = zedc::bench_extract_spec_and_context_owned(
                black_box(&unit),
                black_box(src_len),
                black_box(n * 32),
            );
            black_box((fn_cnt, ctx_cnt, keep_alive, unit))
        },
    )?;
    assert_linear(&spec_ctx_rep, 4.0, PREFERRED_RATIO, PREFERRED_RATIO)?;
    Ok(())
}

#[test]
fn agent_review_scaling_negative_controls_fail_closed() -> Result<(), BenchError> {
    // Control 1: O(N^2) workload MUST fail `WorkLimitExceeded`.
    let quad = check_scaling(
        "r9_agent_review_neg_quadratic",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    // Control 2: Hidden allocation under `ExpectZero` MUST fail `UnexpectedAllocation`.
    let alloc_rep = check_scaling(
        "r9_agent_review_neg_unexpected_alloc",
        32,
        5,
        |n| n,
        |&n| {
            let buf = vec![7u8; n];
            black_box(buf.len());
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation"
    );

    // Control 3: Linear O(N) loop MUST fail `Sublinear { max_ratio: 1.5 }`.
    let lin_rep = check_scaling(
        "r9_agent_review_neg_sublinear",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 1u64;
            for i in 0..(n * 64) {
                acc = black_box(acc.wrapping_mul(6364136223846793005).wrapping_add(i as u64));
            }
            black_box(acc);
        },
    )?;
    assert!(
        matches!(
            lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "expected SublinearLimitExceeded"
    );
    Ok(())
}
