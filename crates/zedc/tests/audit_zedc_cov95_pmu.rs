//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks, fail-closed negative controls,
//! and 4-way differential parity (`< 1 MB` stripped ELF, 0 compiler symbols, 0 RPATHs,
//! `ZED_RT_ASSERT_UNIQUE=1`) for the `crates/zedc` pre-`v0.0.1` audit.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, WorkMetric,
    black_box, check_scaling, check_scaling_allocating,
};
use zed_driver::{CompileConfig, SyntaxMode, compile_source};
use zedc::{LspServer, bench_verdict_index};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const RUNS: usize = 5;
static SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
            .join(format!("zedc-cov95-pmu-{tag}-{}-{seq}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn zedc_bin() -> &'static str {
    env!("CARGO_BIN_EXE_zedc")
}

fn synth_module_source(n: usize) -> String {
    let mut src = String::with_capacity(n * 36);
    for i in 0..n {
        src.push_str(&format!("fn_{i}(x: int) -> int = x + {i};\n"));
    }
    src.push_str("main() -> int = fn_0(1);\n");
    src
}

#[test]
fn pmu_scaling_lsp_confined_definition_is_linear() -> TestRes {
    let guard = TempDirGuard::new("lsp_def")?;
    let root = guard.0.join("ws");
    fs::create_dir_all(&root)?;
    fs::write(
        root.join("mod_a.zed"),
        "pub helper(x: int) -> int = x + 1;\n",
    )?;
    let outside = guard.0.join("secret.zed");
    fs::write(&outside, "secret() -> int = 999;\n")?;

    let init_msg = format!(
        r#"{{"jsonrpc":"2.0","id":1,"method":"initialize","params":{{"rootUri":"file://{}"}}}}"#,
        root.display()
    );
    let open_msg = format!(
        r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"file://{}","text":"import mod_a;\nmain() -> int = mod_a.helper(1);\n"}}}}}}"#,
        root.join("main.zed").display()
    );
    let def_outside = format!(
        r#"{{"jsonrpc":"2.0","id":2,"method":"textDocument/definition","params":{{"textDocument":{{"uri":"file://{}"}},"position":{{"line":0,"character":1}}}}}}"#,
        outside.display()
    );

    let report = check_scaling_allocating(
        "lsp_confined_definition_1x_to_8x",
        32,
        RUNS,
        |n| {
            let mut srv = LspServer::new(100, SyntaxMode::DotAssign);
            assert!(srv.handle_message(&init_msg).is_some());
            assert!(srv.handle_message(&open_msg).is_none());
            (RefCell::new(srv), vec![def_outside.clone(); n])
        },
        |(srv, reqs)| {
            let mut srv = srv.borrow_mut();
            let mut acc = 0usize;
            for req in reqs {
                if let Some(resp) = srv.handle_message(black_box(req)) {
                    acc += resp.len();
                }
            }
            black_box(acc)
        },
    )?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "work_ratio {:.2}x exceeded preferred {:.1}x",
        report.work_ratio,
        PREFERRED_RATIO
    );
    println!("{report:?}");
    Ok(())
}

#[test]
fn pmu_scaling_verdict_index_build_is_linear() -> TestRes {
    let report = check_scaling_allocating(
        "verdict_index_build_1x_to_8x",
        16,
        RUNS,
        |n| {
            let src = synth_module_source(n);
            let unit = compile_source("bench.zed", &src, CompileConfig::default()).ok();
            assert!(unit.is_some(), "compile synthetic module failed");
            unit
        },
        |unit| {
            if let Some(u) = unit {
                let res = bench_verdict_index(black_box(u));
                assert!(res.is_ok(), "bench_verdict_index failed");
                black_box(res.is_ok())
            } else {
                false
            }
        },
    )?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.5 })?;
    assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "work_ratio {:.2}x exceeded preferred {:.1}x",
        report.work_ratio,
        PREFERRED_RATIO
    );
    println!("{report:?}");
    Ok(())
}

#[test]
fn pmu_scaling_lsp_session_probe_is_zero_alloc_linear() -> TestRes {
    let report = check_scaling(
        "lsp_session_probe_zero_alloc_1x_to_8x",
        512,
        RUNS,
        |n| (RefCell::new(LspServer::new(100, SyntaxMode::DotAssign)), n),
        |(srv, n)| {
            let mut srv = srv.borrow_mut();
            let mut acc = 0usize;
            for _ in 0..black_box(*n) {
                acc = acc.wrapping_add(black_box(srv.session_mut()).open_unit_count() + 1);
            }
            black_box(acc)
        },
    )?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "work_ratio {:.2}x exceeded preferred {:.1}x",
        report.work_ratio,
        PREFERRED_RATIO
    );
    println!("{report:?}");
    Ok(())
}

#[test]
fn pmu_negative_control_rejects_quadratic_regression() {
    let res = check_scaling(
        "neg_ctrl_quadratic_must_fail",
        128,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..black_box(n) {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(res, Err(BenchError::WorkLimitExceeded { .. })),
        "deliberate O(n^2) regression must be rejected fail-closed, got: {res:?}"
    );
}

#[test]
fn pmu_negative_control_rejects_unexpected_allocation() -> TestRes {
    let report = check_scaling(
        "neg_ctrl_unexpected_alloc_must_fail",
        64,
        RUNS,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..black_box(n) as u64).collect();
            black_box(v.len())
        },
    )?;
    let res = report.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(res, Err(BenchError::UnexpectedAllocation { .. })),
        "deliberate heap allocation under ExpectZero must fail closed, got: {res:?}"
    );
    Ok(())
}

#[test]
fn differential_four_way_parity_and_stripped_elf_under_1mb() -> TestRes {
    let guard = TempDirGuard::new("four_way")?;
    let src_path = guard.0.join("parity.zed");
    let exe_path = guard.0.join("parity_bin");
    fs::write(
        &src_path,
        concat!(
            "fib(n: int) -> int = if n <= 1 { n } else { fib(n - 1) + fib(n - 2) };\n",
            "sum_sq(n: int) -> int = if n <= 0 { 0 } else { n * n + sum_sq(n - 1) };\n",
            "main() -> int = fib(12) + sum_sq(8);\n",
        ),
    )?;
    let src_s = src_path.to_str().ok_or("utf8 src")?;
    let exe_s = exe_path.to_str().ok_or("utf8 exe")?;

    // 1. zed-kernel interpreter
    let out_interp = Command::new(zedc_bin())
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .args(["run", "--interp", src_s])
        .output()?;
    assert!(
        out_interp.status.success(),
        "interp failed: {}",
        String::from_utf8_lossy(&out_interp.stderr)
    );
    let val_interp = String::from_utf8(out_interp.stdout)?.trim().to_owned();
    assert_eq!(val_interp, "348", "fib(12)=144 + sum_sq(8)=204 == 348");

    // 2. Pre-PE JIT (--opt off --diff-interp)
    let out_pre = Command::new(zedc_bin())
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .args(["run", "--opt", "off", "--diff-interp", src_s])
        .output()?;
    assert!(
        out_pre.status.success(),
        "pre-PE JIT diff-interp failed: {}",
        String::from_utf8_lossy(&out_pre.stderr)
    );
    let pre_s = String::from_utf8(out_pre.stdout)?;
    assert!(
        pre_s.contains("diff-interp OK: int:348") && pre_s.contains("4-way parity verified"),
        "unexpected pre-PE output: {pre_s}"
    );

    // 3. Post-PE JIT (--opt release --diff-interp)
    let out_post = Command::new(zedc_bin())
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .args(["run", "--opt", "release", "--diff-interp", src_s])
        .output()?;
    assert!(
        out_post.status.success(),
        "post-PE JIT diff-interp failed: {}",
        String::from_utf8_lossy(&out_post.stderr)
    );
    let post_s = String::from_utf8(out_post.stdout)?;
    assert!(
        post_s.contains("diff-interp OK: int:348") && post_s.contains("4-way parity verified"),
        "unexpected post-PE output: {post_s}"
    );

    // 4. Stripped AOT ELF (< 1 MB, 0 compiler symbols, 0 RPATHs, live_objects == 0)
    let out_build = Command::new(zedc_bin())
        .args(["build", "--opt", "release", "--strip", src_s, "-o", exe_s])
        .output()?;
    assert!(
        out_build.status.success(),
        "AOT build failed: {}",
        String::from_utf8_lossy(&out_build.stderr)
    );
    let elf_size = fs::metadata(&exe_path)?.len();
    assert!(
        elf_size < 1_000_000,
        "stripped AOT ELF must be < 1 MB, got {elf_size} bytes"
    );

    let out_aot = Command::new(&exe_path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(
        out_aot.status.success(),
        "AOT execution failed: {}",
        String::from_utf8_lossy(&out_aot.stderr)
    );
    assert_eq!(
        String::from_utf8(out_aot.stdout)?.trim(),
        format!("int:{val_interp}")
    );

    let out_chk = Command::new(zedc_bin())
        .args(["check-exe", "--json", exe_s, src_s])
        .output()?;
    assert!(
        out_chk.status.success(),
        "check-exe failed: {}",
        String::from_utf8_lossy(&out_chk.stderr)
    );
    let chk_json = String::from_utf8(out_chk.stdout)?;
    println!("4-way parity OK (value={val_interp}, elf_bytes={elf_size}): {chk_json}");
    Ok(())
}
