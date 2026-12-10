//! Unit tests for `bench_cmd` and `bench_eval` (`R9-05/pmu-bench-cli`).

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use anyhow::Result;
use zed_rt::{PmuReading, ScriptedPmuPlan, ScriptedPmuStep};

use crate::bench_cmd::{BenchArgs, TestBenchOptions, cmd_bench, run_bench_file};
use crate::bench_eval::{
    BenchBytesPolicy, BenchCaseReport, BenchFailReason, BenchMetric, BenchSuiteReport,
    BenchVerdictStatus, ScalingClass, check_zero_live_objects, classify_bench_name,
    evaluate_bench_scaling, parse_require_pmu_flag, render_bench_report,
};
use crate::info_and_test::{CacheOptions, PropertyOptions, TestArgs, test_with_bench_options};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempZedFile(PathBuf);

impl TempZedFile {
    fn new(tag: &str, content: &str) -> Result<Self> {
        let dir = std::env::temp_dir().join(format!(
            "zedc_bench_unit_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        let path = dir.join(format!("{tag}.zed"));
        fs::write(&path, content)?;
        Ok(Self(path))
    }
}

impl Drop for TempZedFile {
    fn drop(&mut self) {
        if let Some(parent) = self.0.parent() {
            let _ = fs::remove_dir_all(parent);
        }
    }
}

fn default_args(file: PathBuf) -> BenchArgs {
    BenchArgs {
        file,
        require_pmu: true,
        size: 64,
        runs: 3,
        stack_limit: 4096,
        only: None,
        skip: None,
        json: false,
        dot_assign: false,
    }
}

#[test]
fn classify_and_evaluate_cover_all_classes_and_fail_closed_boundaries() {
    assert_eq!(
        classify_bench_name("bench_o1_fast"),
        (ScalingClass::O1, BenchBytesPolicy::ExpectZero)
    );
    assert_eq!(
        classify_bench_name("bench_o1"),
        (ScalingClass::O1, BenchBytesPolicy::ExpectZero)
    );
    assert_eq!(
        classify_bench_name("bench_ologn_zero_search"),
        (ScalingClass::OLogN, BenchBytesPolicy::ExpectZero)
    );
    assert_eq!(
        classify_bench_name("bench_log_halve"),
        (ScalingClass::OLogN, BenchBytesPolicy::Any)
    );
    assert_eq!(
        classify_bench_name("bench_zero_loop"),
        (ScalingClass::Linear, BenchBytesPolicy::ExpectZero)
    );
    assert_eq!(
        classify_bench_name("bench_alloc_vec"),
        (ScalingClass::Linear, BenchBytesPolicy::MustAllocate)
    );
    assert_eq!(
        classify_bench_name("bench_sum"),
        (ScalingClass::Linear, BenchBytesPolicy::Any)
    );
    assert_eq!(ScalingClass::O1.label(), "O(1)");
    assert_eq!(ScalingClass::OLogN.label(), "O(log n)");
    assert_eq!(ScalingClass::Linear.label(), "O(n)");
    assert_eq!(BenchMetric::RetiredInstructions.label(), "pmu_instructions");
    assert_eq!(BenchMetric::WallNanos.label(), "wall_ns");
    assert!(!parse_require_pmu_flag(None));
    assert!(!parse_require_pmu_flag(Some(std::ffi::OsStr::new("0"))));
    assert!(parse_require_pmu_flag(Some(std::ffi::OsStr::new("1"))));
    assert!(parse_require_pmu_flag(Some(std::ffi::OsStr::new("TRUE"))));
    let _ = crate::bench_eval::env_require_pmu();
    assert_eq!(check_zero_live_objects(0), Ok(()));
    assert_eq!(
        check_zero_live_objects(3),
        Err(BenchFailReason::HeapLeak { live_objects: 3 })
    );
    let def_opts = TestBenchOptions::default();
    assert!(!def_opts.bench && !def_opts.require_pmu);
    assert!(format!("{def_opts:?}").contains("TestBenchOptions"));

    // Pass preferred & pass hard-cap boundaries.
    let (_, _, st) = evaluate_bench_scaling(
        (1000, 0),
        (1100, 0),
        ScalingClass::O1,
        BenchBytesPolicy::ExpectZero,
    );
    assert_eq!(st, BenchVerdictStatus::PassPreferred);
    let (_, _, st) = evaluate_bench_scaling(
        (1000, 0),
        (1900, 0),
        ScalingClass::OLogN,
        BenchBytesPolicy::ExpectZero,
    );
    assert_eq!(st, BenchVerdictStatus::PassPreferred);
    let (_, br, st) = evaluate_bench_scaling(
        (1000, 128),
        (8200, 1024),
        ScalingClass::Linear,
        BenchBytesPolicy::MustAllocate,
    );
    assert_eq!(br, Some(8.0));
    assert_eq!(st, BenchVerdictStatus::PassPreferred);
    let (_, _, st) = evaluate_bench_scaling(
        (1000, 100),
        (9500, 800),
        ScalingClass::Linear,
        BenchBytesPolicy::Any,
    );
    assert_eq!(st, BenchVerdictStatus::PassHardCap);

    // Every fail-closed rejection path.
    assert!(matches!(
        evaluate_bench_scaling(
            (0, 0),
            (100, 0),
            ScalingClass::Linear,
            BenchBytesPolicy::Any
        )
        .2,
        BenchVerdictStatus::Fail(BenchFailReason::ZeroWork { .. })
    ));
    assert!(matches!(
        evaluate_bench_scaling(
            (1000, 0),
            (1000, 1),
            ScalingClass::O1,
            BenchBytesPolicy::ExpectZero
        )
        .2,
        BenchVerdictStatus::Fail(BenchFailReason::UnexpectedAllocation {
            bytes_small: 0,
            bytes_large: 1
        })
    ));
    assert!(matches!(
        evaluate_bench_scaling(
            (1000, 0),
            (8000, 0),
            ScalingClass::Linear,
            BenchBytesPolicy::MustAllocate
        )
        .2,
        BenchVerdictStatus::Fail(BenchFailReason::UnexpectedZeroBytes { .. })
    ));
    assert!(matches!(
        evaluate_bench_scaling(
            (1000, 0),
            (8000, 64),
            ScalingClass::Linear,
            BenchBytesPolicy::Any
        )
        .2,
        BenchVerdictStatus::Fail(BenchFailReason::BytesRegression { .. })
    ));
    assert!(matches!(
        evaluate_bench_scaling(
            (1000, 100),
            (8000, 1200),
            ScalingClass::Linear,
            BenchBytesPolicy::MustAllocate
        )
        .2,
        BenchVerdictStatus::Fail(BenchFailReason::BytesRegression { .. })
    ));
    assert!(matches!(
        evaluate_bench_scaling(
            (1000, 0),
            (2000, 0),
            ScalingClass::O1,
            BenchBytesPolicy::ExpectZero
        )
        .2,
        BenchVerdictStatus::Fail(BenchFailReason::WorkRegression { .. })
    ));
    assert!(matches!(
        evaluate_bench_scaling(
            (1000, 0),
            (2500, 0),
            ScalingClass::OLogN,
            BenchBytesPolicy::Any
        )
        .2,
        BenchVerdictStatus::Fail(BenchFailReason::WorkRegression { .. })
    ));
    assert!(matches!(
        evaluate_bench_scaling(
            (1000, 0),
            (64_000, 0),
            ScalingClass::Linear,
            BenchBytesPolicy::Any
        )
        .2,
        BenchVerdictStatus::Fail(BenchFailReason::WorkRegression { .. })
    ));
}

#[test]
fn render_covers_all_statuses_and_fail_reasons_in_plain_and_json() -> Result<()> {
    let mk = |name: &str, status: BenchVerdictStatus, bytes_ratio: Option<f64>| BenchCaseReport {
        name: name.to_owned(),
        class: ScalingClass::Linear,
        metric: BenchMetric::RetiredInstructions,
        small_n: 64,
        large_n: 512,
        work_small: 1000,
        work_large: 8000,
        work_ratio: 8.0,
        bytes_small: if bytes_ratio.is_some() { 64 } else { 0 },
        bytes_large: if bytes_ratio.is_some() { 512 } else { 0 },
        bytes_ratio,
        status,
    };
    let pass_rep = BenchSuiteReport {
        passed: 2,
        failed: 0,
        cases: vec![
            mk("a", BenchVerdictStatus::PassPreferred, None),
            mk("b", BenchVerdictStatus::PassHardCap, Some(8.0)),
        ],
    };
    let plain = render_bench_report(&pass_rep, false)?;
    assert!(plain.contains("PASS a") && plain.contains("PASS(hard-cap) b"));
    let json = render_bench_report(&pass_rep, true)?;
    assert!(json.contains("\"schema\":\"zedc.bench.v1\"") && json.contains("\"hard_cap\""));

    let reasons = [
        BenchFailReason::PmuUnavailable,
        BenchFailReason::PmuMultiplexed,
        BenchFailReason::ZeroWork {
            work_small: 0,
            work_large: 1,
        },
        BenchFailReason::WorkRegression {
            ratio: 64.0,
            limit: 10.5,
        },
        BenchFailReason::BytesRegression {
            bytes_small: 8,
            bytes_large: 800,
            ratio: 100.0,
        },
        BenchFailReason::UnexpectedAllocation {
            bytes_small: 0,
            bytes_large: 1,
        },
        BenchFailReason::UnexpectedZeroBytes {
            bytes_small: 0,
            bytes_large: 0,
        },
        BenchFailReason::HeapLeak { live_objects: 2 },
        BenchFailReason::RuntimeFailure {
            atom: "#divByZero".to_owned(),
        },
    ];
    let fail_rep = BenchSuiteReport {
        passed: 0,
        failed: reasons.len(),
        cases: reasons
            .into_iter()
            .enumerate()
            .map(|(i, r)| mk(&format!("f{i}"), BenchVerdictStatus::Fail(r), None))
            .collect(),
    };
    let err_plain = render_bench_report(&fail_rep, false).expect_err("expected fail");
    assert!(
        err_plain.to_string().contains("FAIL f0") && err_plain.to_string().contains("heap leak")
    );
    let err_json = render_bench_report(&fail_rep, true).expect_err("expected fail");
    assert!(err_json.to_string().contains("\"failed\":9"));
    Ok(())
}

const GOOD_BENCH_SRC: &str = r#"
local halve_rec(cur: int, steps: int) -> int = if cur <= 1 {
    steps
} else {
    halve_rec(cur div 2, steps + 1)
};

local sum_rec(i: int, lim: int, acc: int) -> int = if i >= lim {
    acc
} else {
    sum_rec(i + 1, lim, acc + i)
};

bench_o1_const(n: int) -> int = n * 3 + 7;

bench_ologn_zero_halve(n: int) -> int = halve_rec(n, 0);

bench_zero_linear(n: int) -> int = sum_rec(0, n * 20, 0);

bench_alloc_array(n: int) -> int = {
    local xs = for i in 0..<n { i * 2 };
    xs.len
};

add_one(x: int) -> int = x + 1 test { 1 -> 2 }
main() -> int = 0;
"#;

#[test]
fn run_bench_executes_native_pmu_real_hardware() -> Result<()> {
    let good = TempZedFile::new("good_suite_hw", GOOD_BENCH_SRC)?;
    let out = cmd_bench(default_args(good.0.clone()))?;
    assert!(out.contains("bench result: 4 passed, 0 failed"), "{out}");
    assert!(out.contains("pmu_instructions"), "{out}");
    let mut only_args = default_args(good.0.clone());
    only_args.only = Some("bench_o1".to_owned());
    only_args.skip = Some("never_matches".to_owned());
    only_args.json = true;
    let jout = cmd_bench(only_args)?;
    assert!(jout.contains("\"passed\":1") && jout.contains("bench_o1_const"));
    Ok(())
}

#[test]
fn run_bench_executes_scripted_and_wall_fallback_cases() -> Result<()> {
    let good = TempZedFile::new("good_suite", GOOD_BENCH_SRC)?;
    let mut wall_cli = default_args(good.0.clone());
    wall_cli.require_pmu = false;
    wall_cli.only = Some("bench_o1".to_owned());
    wall_cli.skip = Some("never_matches".to_owned());
    wall_cli.json = true;
    let jout = cmd_bench(wall_cli)?;
    assert!(jout.contains("\"passed\":1") && jout.contains("bench_o1_const"));

    // Scripted PMU unavailable with require_pmu = true fails closed; false falls back to WallNanos.
    let deny_plan = ScriptedPmuPlan::deny_all_opens();
    let rep_denied = run_bench_file(&default_args(good.0.clone()), Some(&deny_plan))?;
    assert_eq!(rep_denied.failed, 4);
    assert!(matches!(
        rep_denied.cases[0].status,
        BenchVerdictStatus::Fail(BenchFailReason::PmuUnavailable)
    ));

    let mut wall_args = default_args(good.0.clone());
    wall_args.require_pmu = false;
    wall_args.only = Some("bench_o1".to_owned());
    let rep_wall = run_bench_file(&wall_args, Some(&deny_plan))?;
    assert_eq!(rep_wall.cases[0].metric, BenchMetric::WallNanos);

    // Scripted multiplexing on small AND on large (after small succeeds) both fail closed.
    let mux_plan = ScriptedPmuPlan::with_steps([ScriptedPmuStep::Reading(PmuReading {
        count: 1000,
        time_enabled: 500,
        time_running: 250,
    })]);
    let mut one_args = default_args(good.0.clone());
    one_args.only = Some("bench_o1".to_owned());
    one_args.runs = 1;
    assert!(format!("{one_args:?}").contains("BenchArgs"));
    let rep_mux = run_bench_file(&one_args, Some(&mux_plan))?;
    assert!(matches!(
        rep_mux.cases[0].status,
        BenchVerdictStatus::Fail(BenchFailReason::PmuMultiplexed)
    ));
    let mux_large_plan = ScriptedPmuPlan::with_steps([
        ScriptedPmuStep::Reading(PmuReading {
            count: 1000,
            time_enabled: 500,
            time_running: 500,
        }),
        ScriptedPmuStep::Reading(PmuReading {
            count: 1000,
            time_enabled: 500,
            time_running: 100,
        }),
    ]);
    let rep_mux_large = run_bench_file(&one_args, Some(&mux_large_plan))?;
    assert!(matches!(
        rep_mux_large.cases[0].status,
        BenchVerdictStatus::Fail(BenchFailReason::PmuMultiplexed)
    ));

    // Scripted StartFailed & ReadFailed fail closed.
    let start_fail = ScriptedPmuPlan::with_steps([ScriptedPmuStep::StartFailed]);
    assert!(matches!(
        run_bench_file(&one_args, Some(&start_fail))?.cases[0].status,
        BenchVerdictStatus::Fail(BenchFailReason::PmuUnavailable)
    ));
    let read_fail = ScriptedPmuPlan::with_steps([ScriptedPmuStep::ReadFailed]);
    assert!(matches!(
        run_bench_file(&one_args, Some(&read_fail))?.cases[0].status,
        BenchVerdictStatus::Fail(BenchFailReason::PmuUnavailable)
    ));

    // `zedc test --bench` (plain & json; non-PMU mode runs everywhere including containers).
    let t_plain = test_with_bench_options(
        TestArgs {
            file: good.0.clone(),
            stack_limit: 4096,
            only: Some("bench_o1".to_owned()),
            skip: None,
            replay_only: false,
            mutate: false,
            json: false,
            dot_assign: false,
        },
        CacheOptions::default(),
        PropertyOptions::default(),
        TestBenchOptions {
            bench: true,
            require_pmu: false,
            bench_size: 64,
            bench_runs: 2,
        },
    )?;
    assert!(t_plain.contains("1 passed, 0 failed"));

    let t_json = test_with_bench_options(
        TestArgs {
            file: good.0.clone(),
            stack_limit: 4096,
            only: Some("bench_o1".to_owned()),
            skip: None,
            replay_only: false,
            mutate: false,
            json: true,
            dot_assign: false,
        },
        CacheOptions::default(),
        PropertyOptions::default(),
        TestBenchOptions {
            bench: true,
            require_pmu: false,
            bench_size: 64,
            bench_runs: 2,
        },
    )?;
    assert!(t_json.contains("\"schema\":\"zedc.test_bench.v1\""));

    // Negative controls: O(n^2) regression, ExpectZero alloc, MustAllocate zero, runtime atom,
    // fallback `bench`, DotAssign mode, empty file, invalid --size.
    let bad = TempZedFile::new(
        "bad_suite",
        r#"
local inner_sum(j: int, n: int, acc: int) -> int = if j >= n {
    acc
} else {
    inner_sum(j + 1, n, acc + j)
};

local outer_sum(i: int, n: int, acc: int) -> int = if i >= n {
    acc
} else {
    outer_sum(i + 1, n, acc + inner_sum(0, n, 0))
};

bench_quad(n: int) -> int = outer_sum(0, n, 0);

bench_zero_leaks_alloc(n: int) -> int = {
    local xs = for i in 0..<n { i };
    xs.len
};

bench_alloc_none(n: int) -> int = n + 1;
bench_div_zero(n: int) -> int | #divByZero = n div 0;
main() -> int = 0;
"#,
    )?;
    let mut bad_args = default_args(bad.0.clone());
    bad_args.require_pmu = false;
    let bad_rep = run_bench_file(&bad_args, None)?;
    assert_eq!(bad_rep.passed, 0);
    assert_eq!(bad_rep.failed, 4);
    assert!(cmd_bench(bad_args).is_err());

    let dot = TempZedFile::new(
        "dot_fallback",
        "bench(n: int) -> int {\n  acc = loop i {\n    initial s = 0;\n    while i < n * 16;\n    s' = s + i;\n    s\n  };\n  acc\n}\nmain() -> int = 0;\n",
    )?;
    let mut dot_args = default_args(dot.0.clone());
    dot_args.dot_assign = true;
    dot_args.require_pmu = false;
    dot_args.runs = 1;
    let dot_plan = ScriptedPmuPlan::with_steps([
        ScriptedPmuStep::Reading(PmuReading {
            count: 1000,
            time_enabled: 500,
            time_running: 500,
        }),
        ScriptedPmuStep::Reading(PmuReading {
            count: 8000,
            time_enabled: 4000,
            time_running: 4000,
        }),
    ]);
    assert_eq!(run_bench_file(&dot_args, Some(&dot_plan))?.passed, 1);
    assert!(cmd_bench(dot_args)?.contains("PASS bench"));

    let empty = TempZedFile::new("no_benches", "main() -> int = 1;\n")?;
    assert!(cmd_bench(default_args(empty.0.clone())).is_err());
    let mut zero_sz = default_args(good.0.clone());
    zero_sz.size = 0;
    assert!(cmd_bench(zero_sz).is_err());
    let mut ovf_sz = default_args(good.0.clone());
    ovf_sz.size = usize::MAX;
    assert!(cmd_bench(ovf_sz).is_err());
    Ok(())
}
