//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `R7-03b/user-grammar` staging bridge (`zed_stage::grammar_mix`).
//!
//! Compile in `zed-build` (`--profile bench-test --all-features --no-run`) and
//! run under `ZED_BENCH_REQUIRE_PMU=1 --test-threads=1` on isolated CPUs.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_stage::StageLimits;
use zed_stage::grammar_mix::{
    GrammarMixCache, compute_spec_digest, stage_user_grammar, stage_user_grammar_cached,
};
use zed_syntax::user_grammar::{GrammarMode, UserGrammarSpec, parse_user_grammar_spec};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const RUNS: usize = 5;

fn assert_linear_report(report: &ScalingReport) -> TestRes {
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = report
        .bytes_ratio
        .ok_or("expected measurable bytes ratio")?;
    assert!(
        br <= PREFERRED_RATIO,
        "{} bytes_ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        br,
        PREFERRED_RATIO,
    );
    Ok(())
}

fn build_n_rule_grammar(n: usize) -> Result<UserGrammarSpec, Box<dyn Error>> {
    let mut src = String::with_capacity(n * 80 + 64);
    src.push_str("type Tok = Utf8String matching grammar { alpha+ };\n");
    for i in 0..n {
        let _ = writeln!(
            src,
            r#"struct Rec{i:04} grammar {{ "r{i:04}" ":" a: Tok "," b: int }}"#
        );
    }
    Ok(parse_user_grammar_spec(&src)?)
}

#[test]
fn grammar_mix_stage_linear_scaling() -> TestRes {
    let small = build_n_rule_grammar(32)?;
    let large = build_n_rule_grammar(256)?;
    let limits = StageLimits::default();
    let _ = stage_user_grammar(&small, limits)?;
    let report = check_scaling(
        "grammar_mix_stage_rules",
        32,
        RUNS,
        |n| n,
        |&n| {
            let spec = if n == 32 { &small } else { &large };
            stage_user_grammar(black_box(spec), limits).ok()
        },
    )?;
    assert_linear_report(&report)
}

#[test]
fn grammar_mix_cache_lookup_o1_zero_alloc_scaling() -> TestRes {
    let mut small_cache = GrammarMixCache::new();
    let mut large_cache = GrammarMixCache::new();
    let mut small_keys = Vec::with_capacity(32);
    let mut large_keys = Vec::with_capacity(256);
    for i in 0..256usize {
        let src = format!(
            "type W = Utf8String matching grammar {{ alpha+ }};\n\
             struct S grammar {{ \"k{i}\" v: W }}"
        );
        let spec = parse_user_grammar_spec(&src)?;
        let digest = compute_spec_digest(&spec, GrammarMode::Text);
        let _ = stage_user_grammar_cached(&spec, StageLimits::default(), &mut large_cache)?;
        large_keys.push(digest);
        if i < 32 {
            let _ = stage_user_grammar_cached(&spec, StageLimits::default(), &mut small_cache)?;
            small_keys.push(digest);
        }
    }

    let report = check_scaling(
        "grammar_mix_cache_lookup_o1",
        32,
        RUNS,
        |n| n,
        |&n| {
            let (cache, keys) = if n == 32 {
                (&small_cache, &small_keys)
            } else {
                (&large_cache, &large_keys)
            };
            let mut acc = 0usize;
            for i in 0..512usize {
                let key = &keys[i % keys.len()];
                if let Some(hit) = cache.get(black_box(key)) {
                    acc = acc.wrapping_add(hit.rule_count);
                }
            }
            black_box(acc)
        },
    )?;
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn negative_controls_prove_grammar_mix_scaling_checks_can_fail() -> TestRes {
    let quad = check_scaling(
        "grammar_mix_neg_quad",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i.wrapping_mul(j)) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let linear = check_scaling(
        "grammar_mix_neg_linear",
        1_000,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc.wrapping_add(black_box(i as u64));
            }
            black_box(acc)
        },
    )?;
    assert!(
        linear
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    assert!(linear.assert_bytes(BytesExpectation::MustAllocate).is_err());

    let alloc = check_scaling(
        "grammar_mix_neg_alloc",
        64,
        RUNS,
        |n| n,
        |&n| (0..n).map(black_box).collect::<Vec<usize>>(),
    )?;
    assert!(alloc.assert_bytes(BytesExpectation::ExpectZero).is_err());
    Ok(())
}
