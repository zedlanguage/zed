//! Subprocess CLI integration tests for `zedc bench [--require-pmu]` and
//! `zedc test --bench [--require-pmu]` (`R9-05/pmu-bench-cli`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zedc_r9_pmu_cli_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn zedc_bin() -> &'static str {
    env!("CARGO_BIN_EXE_zedc")
}

#[test]
fn zedc_bench_and_test_bench_pass_on_valid_workloads_and_dot_assign() -> TestRes {
    let tmp = TempDir::new("pass")?;
    let legacy = tmp.0.join("good_legacy.zed");
    fs::write(
        &legacy,
        r#"
local halve_rec(cur: int, c: int) -> int = if cur <= 1 {
    c
} else {
    halve_rec(cur div 2, c + 1)
};

local sum_rec(i: int, lim: int, acc: int) -> int = if i >= lim {
    acc
} else {
    sum_rec(i + 1, lim, acc + i)
};

bench_o1_const(n: int) -> int = n + 42;

bench_ologn_zero_halve(n: int) -> int = halve_rec(n, 0);

bench_zero_linear(n: int) -> int = sum_rec(0, n * 24, 0);

bench_alloc_arr(n: int) -> int = {
    local xs = for i in 0..<n { i + 1 };
    xs.len
};

double(x: int) -> int = x * 2 test { 3 -> 6, 7 -> 14 }
main() -> int = 0;
"#,
    )?;

    // 1. `zedc bench --require-pmu` (plain text).
    let out = Command::new(zedc_bin())
        .args(["bench", "--require-pmu"])
        .arg(&legacy)
        .output()?;
    let stdout = String::from_utf8(out.stdout)?;
    let stderr = String::from_utf8(out.stderr)?;
    assert!(
        out.status.success(),
        "zedc bench failed:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    assert!(stdout.contains("PASS bench_o1_const"), "{stdout}");
    assert!(stdout.contains("PASS bench_ologn_zero_halve"), "{stdout}");
    assert!(stdout.contains("PASS bench_zero_linear"), "{stdout}");
    assert!(stdout.contains("PASS bench_alloc_arr"), "{stdout}");
    assert!(stdout.contains("pmu_instructions"), "{stdout}");

    // 2. `zedc bench --require-pmu --json`.
    let out_j = Command::new(zedc_bin())
        .args(["bench", "--require-pmu", "--json"])
        .arg(&legacy)
        .output()?;
    let jstdout = String::from_utf8(out_j.stdout)?;
    assert!(out_j.status.success(), "{jstdout}");
    assert!(
        jstdout.contains("\"schema\":\"zedc.bench.v1\""),
        "{jstdout}"
    );
    assert!(jstdout.contains("\"passed\":4,\"failed\":0"), "{jstdout}");

    // 3. `zedc test --bench --require-pmu` (plain text & JSON).
    let out_tb = Command::new(zedc_bin())
        .args(["test", "--bench", "--require-pmu"])
        .arg(&legacy)
        .output()?;
    let tb_stdout = String::from_utf8(out_tb.stdout)?;
    let tb_stderr = String::from_utf8(out_tb.stderr)?;
    assert!(
        out_tb.status.success(),
        "zedc test --bench failed:\nstdout:\n{tb_stdout}\nstderr:\n{tb_stderr}"
    );
    assert!(tb_stdout.contains("test result: 2 passed, 0 failed"));
    assert!(tb_stdout.contains("bench result: 4 passed, 0 failed"));

    let out_tbj = Command::new(zedc_bin())
        .args(["test", "--bench", "--require-pmu", "--json"])
        .arg(&legacy)
        .output()?;
    let tbj_stdout = String::from_utf8(out_tbj.stdout)?;
    assert!(out_tbj.status.success(), "{tbj_stdout}");
    assert!(tbj_stdout.contains("\"schema\":\"zedc.test_bench.v1\""));

    // 4. `zedc bench --require-pmu --dot-assign` on `SyntaxMode::DotAssign` source.
    let dot = tmp.0.join("good_dot.zed");
    fs::write(
        &dot,
        r#"
local dot_sum(i: int, lim: int, acc: int) -> int = if i >= lim then acc else dot_sum(i + 1, lim, acc + i);

bench_zero_dot(n: int) -> int {
  total = dot_sum(0, n * 24, 0);
  total
}

main() -> int = 0;
"#,
    )?;
    let out_dot = Command::new(zedc_bin())
        .args(["bench", "--require-pmu", "--dot-assign"])
        .arg(&dot)
        .output()?;
    let dot_stdout = String::from_utf8(out_dot.stdout)?;
    assert!(out_dot.status.success(), "{dot_stdout}");
    assert!(dot_stdout.contains("PASS bench_zero_dot"), "{dot_stdout}");
    Ok(())
}

#[test]
fn zedc_bench_fails_closed_on_quadratic_regression_and_unexpected_allocation() -> TestRes {
    let tmp = TempDir::new("neg")?;

    // Negative control 1: quadratic O(n^2) loop must fail closed with non-zero exit status.
    let quad = tmp.0.join("quad.zed");
    fs::write(
        &quad,
        r#"
local inner_q(j: int, n: int, acc: int) -> int = if j >= n {
    acc
} else {
    inner_q(j + 1, n, acc + j)
};

local outer_q(i: int, n: int, acc: int) -> int = if i >= n {
    acc
} else {
    outer_q(i + 1, n, acc + inner_q(0, n, 0))
};

bench_quad_bad(n: int) -> int = outer_q(0, n, 0);
main() -> int = 0;
"#,
    )?;
    let out_q = Command::new(zedc_bin())
        .args(["bench", "--require-pmu"])
        .arg(&quad)
        .output()?;
    assert!(
        !out_q.status.success(),
        "quadratic workload must exit non-zero"
    );
    let q_err = String::from_utf8(out_q.stderr)?;
    assert!(
        q_err.contains("FAIL bench_quad_bad") && q_err.contains("exceeded limit"),
        "{q_err}"
    );

    // Negative control 2: ExpectZero (`bench_o1_*`) allocating heap memory must fail closed.
    let alloc = tmp.0.join("alloc_in_zero.zed");
    fs::write(
        &alloc,
        r#"
bench_o1_alloc_bug(n: int) -> int = {
    local xs = [n, n + 1];
    xs.len
};
main() -> int = 0;
"#,
    )?;
    let out_a = Command::new(zedc_bin())
        .args(["bench", "--require-pmu"])
        .arg(&alloc)
        .output()?;
    assert!(
        !out_a.status.success(),
        "ExpectZero allocation must exit non-zero"
    );
    let a_err = String::from_utf8(out_a.stderr)?;
    assert!(
        a_err.contains("FAIL bench_o1_alloc_bug") && a_err.contains("ExpectZero"),
        "{a_err}"
    );

    // Negative control 3: `zedc test --bench --require-pmu` propagates benchmark failure.
    let out_tb_fail = Command::new(zedc_bin())
        .args(["test", "--bench", "--require-pmu"])
        .arg(&quad)
        .output()?;
    assert!(
        !out_tb_fail.status.success(),
        "zedc test --bench must exit non-zero on scaling regression"
    );
    Ok(())
}
