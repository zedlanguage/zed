#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for the pure-Zed
//! user-grammar port (`zed/selfhost/syntax/tests/bench_user_grammar.zed`).
//!
//! All grammar compilation, spec parsing, and input encoding happen in fixture setup OUTSIDE the
//! measured closure; every measured call is checked against the live Rust `zed_syntax::user_grammar`
//! oracle and enforces `live_objects() == 0` on fixture teardown.
//!
//! Run pinned: `taskset -c 12-15,28-31` with `ZED_BENCH_REQUIRE_PMU=1 --test-threads=1`.

#[path = "port_syntax_user_grammar/scaling_support.rs"]
mod support;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};

use support::{
    TestRes, build_deep_json, build_lr_sum, build_mixed_recovery, build_wide_json,
    call_bsearch_tags, call_words, make_bin_length_fixture, make_bin_tagged_fixture,
    make_bsearch_tags_fixture, make_text_fixture, make_verify_fixture, with_bench,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const RUNS: usize = 3;

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r8_selfhost_port_syntax_user_grammar_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn assert_linear(rep: &ScalingReport) -> TestRes {
    log_report(rep);
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio < HARD_LIMIT_RATIO,
        "{}: work {:.2}x",
        rep.name,
        rep.work_ratio
    );
    assert!(
        !rep.above_preferred && rep.work_ratio <= PREFERRED_RATIO,
        "{} exceeded preferred {PREFERRED_RATIO:.1}x: {:.2}x",
        rep.name,
        rep.work_ratio
    );
    assert!(
        rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
        "{} bytes ratio exceeded preferred {PREFERRED_RATIO:.1}x: {:?}",
        rep.name,
        rep.bytes_ratio
    );
    Ok(())
}

#[test]
fn scaling_ug_json_wide_roundtrip_linear() -> TestRes {
    let small_n = if cfg!(debug_assertions) { 8 } else { 16 };
    with_bench(move |bench| {
        let rep = check_scaling(
            "selfhost_ug_json_wide_roundtrip",
            small_n,
            RUNS,
            |n| make_text_fixture(bench, None, "Json", build_wide_json(n), n, false),
            |fx| {
                let v = call_words(bench, bench.text_roundtrip, fx);
                assert_eq!(v, fx.expected);
                black_box(v)
            },
        )?;
        assert_linear(&rep)
    })
}

#[test]
fn scaling_ug_json_deep_nesting_linear() -> TestRes {
    let small_n = if cfg!(debug_assertions) { 64 } else { 128 };
    with_bench(move |bench| {
        let rep = check_scaling(
            "selfhost_ug_json_deep_nesting",
            small_n,
            RUNS,
            |n| make_text_fixture(bench, None, "Json", build_deep_json(n), n, false),
            |fx| {
                let v = call_words(bench, bench.text_roundtrip, fx);
                assert_eq!(v, fx.expected);
                black_box(v)
            },
        )?;
        assert_linear(&rep)
    })
}

#[test]
fn scaling_ug_squirrel_lr_roundtrip_linear() -> TestRes {
    let small_n = if cfg!(debug_assertions) { 16 } else { 32 };
    let lr_src = "type Num = Utf8String matching grammar { digit+ };\n\
        struct AddExpr grammar { lhs: Expr \"+\" rhs: Atom }\n\
        struct SubExpr grammar { lhs: Expr \"-\" rhs: Atom }\n\
        struct Atom grammar { n: Num }\n\
        type Expr = AddExpr | SubExpr | Atom;";
    with_bench(move |bench| {
        let rep = check_scaling(
            "selfhost_ug_squirrel_lr_roundtrip",
            small_n,
            RUNS,
            |n| make_text_fixture(bench, Some(lr_src), "Expr", build_lr_sum(n), n, false),
            |fx| {
                let v = call_words(bench, bench.text_roundtrip, fx);
                assert_eq!(v, fx.expected);
                black_box(v)
            },
        )?;
        assert_linear(&rep)
    })
}

#[test]
fn scaling_ug_recovery_stream_linear() -> TestRes {
    let small_n = if cfg!(debug_assertions) { 8 } else { 16 };
    with_bench(move |bench| {
        let rep = check_scaling(
            "selfhost_ug_recovery_stream",
            small_n,
            RUNS,
            |n| make_text_fixture(bench, None, "Json", build_mixed_recovery(n), n, true),
            |fx| {
                let v = call_words(bench, bench.text_recover, fx);
                assert_eq!(v, fx.expected);
                black_box(v)
            },
        )?;
        assert_linear(&rep)
    })
}

#[test]
fn scaling_ug_verify_rule_chain_linear() -> TestRes {
    let small_n = if cfg!(debug_assertions) { 16 } else { 32 };
    with_bench(move |bench| {
        let rep = check_scaling(
            "selfhost_ug_verify_rule_chain",
            small_n,
            RUNS,
            |n| make_verify_fixture(bench, n),
            |fx| {
                let v = call_words(bench, bench.verify_spec, fx);
                assert_eq!(v, fx.expected);
                black_box(v)
            },
        )?;
        assert_linear(&rep)
    })
}

#[test]
fn scaling_ug_binary_length_o1() -> TestRes {
    let reps = if cfg!(debug_assertions) { 128 } else { 256 };
    let src = "struct Elem grammar { v: u32 with endian(#little) }\n\
        struct Frame grammar { count: u32 with endian(#big) items: Elem* with length(count) }";
    with_bench(move |bench| {
        let rep = check_scaling(
            "selfhost_ug_binary_length_o1",
            1_024,
            RUNS,
            |n| make_bin_length_fixture(bench, src, n, reps),
            |fx| {
                let v = call_words(bench, bench.validate_bytes, fx);
                assert_eq!(v, fx.expected);
                black_box(v)
            },
        )?;
        log_report(&rep);
        rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
        rep.assert_bytes(BytesExpectation::MustAllocate)?;
        assert!(
            rep.bytes_ratio.is_some_and(|r| r <= 1.5),
            "{} O(1) bytes ratio exceeded 1.5x: {:?}",
            rep.name,
            rep.bytes_ratio
        );
        Ok(())
    })
}

#[test]
fn scaling_ug_binary_tagged_ologk() -> TestRes {
    let reps = if cfg!(debug_assertions) { 256 } else { 512 };
    with_bench(move |bench| {
        let rep = check_scaling(
            "selfhost_ug_binary_tagged_ologk",
            16,
            RUNS,
            |n| make_bin_tagged_fixture(bench, n, reps),
            |fx| {
                let v = call_words(bench, bench.lookup_tagged, fx);
                assert_eq!(v, fx.expected);
                black_box(v)
            },
        )?;
        log_report(&rep);
        rep.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
        rep.assert_bytes(BytesExpectation::MustAllocate)?;
        assert!(
            rep.bytes_ratio.is_some_and(|r| r <= 2.0),
            "{} O(log k) bytes ratio exceeded 2.0x: {:?}",
            rep.name,
            rep.bytes_ratio
        );
        Ok(())
    })
}

#[test]
fn scaling_ug_bsearch_tags_ologk_zero_alloc() -> TestRes {
    let reps = if cfg!(debug_assertions) { 512 } else { 2_048 };
    with_bench(move |bench| {
        let rep = check_scaling(
            "selfhost_ug_bsearch_tags_ologk_zero_alloc",
            16,
            RUNS,
            |n| make_bsearch_tags_fixture(n, reps),
            |fx| {
                let v = call_bsearch_tags(bench, fx, reps);
                assert_eq!(v, fx.expected);
                black_box(v)
            },
        )?;
        log_report(&rep);
        rep.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
        rep.assert_bytes(BytesExpectation::ExpectZero)?;
        Ok(())
    })
}

#[test]
fn scaling_ug_negative_controls_fail_closed() -> TestRes {
    let q_n = if cfg!(debug_assertions) { 4 } else { 8 };
    let z_reps = if cfg!(debug_assertions) { 512 } else { 2_048 };
    with_bench(move |bench| {
        let quad = check_scaling(
            "neg_ctrl_ug_quadratic",
            q_n,
            RUNS,
            |n| make_text_fixture(bench, None, "Json", build_wide_json(n), n, false),
            |fx| {
                let mut acc = 0i64;
                for _ in 0..fx.n {
                    acc = acc.wrapping_add(call_words(bench, bench.text_roundtrip, fx));
                }
                black_box(acc)
            },
        );
        assert!(
            matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
            "quadratic control did not fail: {quad:?}"
        );
        let lin = check_scaling(
            "neg_ctrl_ug_linear_alloc",
            q_n,
            RUNS,
            |n| make_text_fixture(bench, None, "Json", build_wide_json(n), n, false),
            |fx| black_box(call_words(bench, bench.text_roundtrip, fx)),
        )?;
        assert!(matches!(
            lin.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ));
        assert!(matches!(
            lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ));
        let o1_src = "struct Elem grammar { v: u32 with endian(#little) }\n\
            struct Frame grammar { count: u32 with endian(#big) items: Elem* with length(count) }";
        let const_rep = check_scaling(
            "neg_ctrl_ug_o1_as_linear",
            1_024,
            RUNS,
            |n| make_bin_length_fixture(bench, o1_src, n, 128),
            |fx| black_box(call_words(bench, bench.validate_bytes, fx)),
        )?;
        assert!(
            const_rep
                .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
                .is_err(),
            "O(1) control must fail Linear expectation"
        );
        let z_rep = check_scaling(
            "neg_ctrl_ug_zero_alloc_as_must_alloc",
            16,
            RUNS,
            |n| make_bsearch_tags_fixture(n, z_reps),
            |fx| black_box(call_bsearch_tags(bench, fx, z_reps)),
        )?;
        assert!(
            z_rep.assert_bytes(BytesExpectation::MustAllocate).is_err(),
            "zero-alloc control must fail MustAllocate expectation"
        );
        Ok(())
    })
}
