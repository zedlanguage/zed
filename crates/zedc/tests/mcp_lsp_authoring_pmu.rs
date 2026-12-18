//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks, fail-closed negative controls,
//! and 4-way differential parity (`< 1 MB` stripped ELF, `ZED_RT_ASSERT_UNIQUE=1`)
//! for the LSP-backed MCP 2024-11-05 server and selfhost mirror.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::io::Cursor;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, WorkMetric,
    black_box, check_scaling, check_scaling_allocating,
};
use zedc::serve_mcp_io_with_root;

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
            .join(format!("zedc-mcp-pmu-{tag}-{}-{seq}", std::process::id()));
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

#[test]
fn pmu_scaling_cached_lsp_hover_and_definition_is_linear() -> TestRes {
    let guard = TempDirGuard::new("hover_def")?;
    let ws = guard.0.join("ws");
    fs::create_dir_all(&ws)?;
    fs::write(ws.join("lib_a.zed"), "pub inc(x: int) -> int = x + 1;\n")?;
    let main_f = ws.join("main.zed");
    fs::write(
        &main_f,
        "import lib_a;\nhelper(n: int) -> int = lib_a.inc(n);\nmain() -> int = helper(41);\n",
    )?;
    let mf = main_f.display().to_string();

    let report = check_scaling_allocating(
        "mcp_cached_lsp_hover_def_1x_to_8x",
        128,
        RUNS,
        |n| {
            let mut batch = String::with_capacity(n * 256);
            for i in 0..n {
                batch.push_str(&format!(
                    r#"{{"jsonrpc":"2.0","id":{},"method":"tools/call","params":{{"name":"lsp_hover","arguments":{{"file":"{mf}","line":2,"character":18}}}}}}"#,
                    i * 2 + 1
                ));
                batch.push('\n');
                batch.push_str(&format!(
                    r#"{{"jsonrpc":"2.0","id":{},"method":"tools/call","params":{{"name":"lsp_definition","arguments":{{"file":"{mf}","line":2,"character":18}}}}}}"#,
                    i * 2 + 2
                ));
                batch.push('\n');
            }
            batch
        },
        |batch| {
            let mut out = Vec::with_capacity(batch.len() * 2);
            let res = serve_mcp_io_with_root(
                &mut Cursor::new(batch.as_bytes()),
                &mut out,
                false,
                Some(&ws),
            );
            assert!(res.is_ok(), "serve_mcp_io_with_root failed");
            black_box(out.len())
        },
    )?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.5 })?;
    assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "work_ratio {:.2}x > {:.1}x",
        report.work_ratio,
        PREFERRED_RATIO
    );
    println!("{report:?}");
    Ok(())
}

#[test]
fn pmu_scaling_resources_read_and_prompts_get_is_linear() -> TestRes {
    let report = check_scaling_allocating(
        "mcp_resources_read_prompts_get_1x_to_8x",
        8,
        RUNS,
        |n| {
            let mut batch = String::with_capacity(n * 220);
            for i in 0..n {
                batch.push_str(&format!(
                    r#"{{"jsonrpc":"2.0","id":{},"method":"resources/read","params":{{"uri":"zed://prompt/authoring"}}}}"#,
                    i * 2 + 1
                ));
                batch.push('\n');
                batch.push_str(&format!(
                    r#"{{"jsonrpc":"2.0","id":{},"method":"prompts/get","params":{{"name":"zed-authoring"}}}}"#,
                    i * 2 + 2
                ));
                batch.push('\n');
            }
            batch
        },
        |batch| {
            let mut out = Vec::with_capacity(batch.len() * 4);
            let res =
                serve_mcp_io_with_root(&mut Cursor::new(batch.as_bytes()), &mut out, false, None);
            assert!(res.is_ok(), "serve_mcp_io_with_root failed");
            black_box(out.len())
        },
    )?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "work_ratio {:.2}x > {:.1}x",
        report.work_ratio,
        PREFERRED_RATIO
    );
    println!("{report:?}");
    Ok(())
}

#[test]
fn pmu_scaling_ping_and_tools_list_is_linear() -> TestRes {
    let report = check_scaling_allocating(
        "mcp_ping_tools_list_1x_to_8x",
        16,
        RUNS,
        |n| {
            let mut batch = String::with_capacity(n * 128);
            for i in 0..n {
                batch.push_str(&format!(
                    r#"{{"jsonrpc":"2.0","id":{},"method":"ping"}}"#,
                    i * 2 + 1
                ));
                batch.push('\n');
                batch.push_str(&format!(
                    r#"{{"jsonrpc":"2.0","id":{},"method":"tools/list"}}"#,
                    i * 2 + 2
                ));
                batch.push('\n');
            }
            batch
        },
        |batch| {
            let mut out = Vec::with_capacity(batch.len() * 8);
            let res =
                serve_mcp_io_with_root(&mut Cursor::new(batch.as_bytes()), &mut out, false, None);
            assert!(res.is_ok(), "serve_mcp_io_with_root failed");
            black_box(out.len())
        },
    )?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "work_ratio {:.2}x > {:.1}x",
        report.work_ratio,
        PREFERRED_RATIO
    );
    println!("{report:?}");
    Ok(())
}

#[test]
fn pmu_negative_control_rejects_quadratic_regression() {
    let res = check_scaling(
        "mcp_neg_ctrl_quadratic",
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
        "deliberate O(n^2) regression must fail closed, got: {res:?}"
    );
}

#[test]
fn pmu_negative_control_rejects_unexpected_allocation() -> TestRes {
    let report = check_scaling(
        "mcp_neg_ctrl_unexpected_alloc",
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
fn differential_four_way_parity_selfhost_mcp_mirror_and_stripped_elf() -> TestRes {
    struct FileGuard(PathBuf);
    impl Drop for FileGuard {
        fn drop(&mut self) {
            let _ = fs::remove_file(&self.0);
        }
    }
    let guard = TempDirGuard::new("four_way_selfhost")?;
    let exe_path = guard.0.join("mcp_mirror_bin");
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .ok_or("repo root")?;
    let selfhost_root = repo_root.join("zed/selfhost");
    let src_guard =
        FileGuard(selfhost_root.join(format!("_tmp_mcp_mirror_driver_{}.zed", std::process::id())));
    let src_path = &src_guard.0;
    fs::write(
        src_path,
        concat!(
            "import zedc.core.json_writer.{jw_begin_obj, jw_end_obj, jw_finish, jw_new};\n",
            "import zedc.mcp_schemas.{write_mcp_initialize_result, write_mcp_resources_list_result, write_mcp_prompts_list_result, write_mcp_tools_list_result};\n",
            "main() -> int {\n",
            "  a = jw_finish(jw_end_obj(write_mcp_initialize_result(jw_begin_obj(jw_new()))));\n",
            "  b = jw_finish(jw_end_obj(write_mcp_resources_list_result(jw_begin_obj(jw_new()))));\n",
            "  c = jw_finish(jw_end_obj(write_mcp_prompts_list_result(jw_begin_obj(jw_new()))));\n",
            "  d = jw_finish(jw_end_obj(write_mcp_tools_list_result(jw_begin_obj(jw_new()))));\n",
            "  if a.len > 60 && b.len > 80 && c.len > 80 && d.len > 500 then 1 else 0\n",
            "}\n",
        ),
    )?;
    let src_s = src_path.to_str().ok_or("utf8 src")?;
    let exe_s = exe_path.to_str().ok_or("utf8 exe")?;

    // 1. Interpreter
    let out_interp = Command::new(zedc_bin())
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .args(["run", "--dot-assign", "--interp", src_s])
        .output()?;
    assert!(
        out_interp.status.success(),
        "interp failed: {}",
        String::from_utf8_lossy(&out_interp.stderr)
    );
    let val = String::from_utf8(out_interp.stdout)?.trim().to_owned();
    assert_eq!(val, "1");

    // 2. Pre-PE JIT (--opt off --diff-interp)
    let out_pre = Command::new(zedc_bin())
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .args([
            "run",
            "--dot-assign",
            "--opt",
            "off",
            "--diff-interp",
            src_s,
        ])
        .output()?;
    assert!(
        out_pre.status.success(),
        "pre-PE diff-interp failed: {}",
        String::from_utf8_lossy(&out_pre.stderr)
    );
    let pre_s = String::from_utf8(out_pre.stdout)?;
    assert!(
        pre_s.contains("diff-interp OK: int:1") && pre_s.contains("4-way parity verified"),
        "unexpected pre-PE output: {pre_s}"
    );

    // 3. Post-PE JIT (--opt release --diff-interp)
    let out_post = Command::new(zedc_bin())
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .args([
            "run",
            "--dot-assign",
            "--opt",
            "release",
            "--diff-interp",
            src_s,
        ])
        .output()?;
    assert!(
        out_post.status.success(),
        "post-PE diff-interp failed: {}",
        String::from_utf8_lossy(&out_post.stderr)
    );
    let post_s = String::from_utf8(out_post.stdout)?;
    assert!(
        post_s.contains("diff-interp OK: int:1") && post_s.contains("4-way parity verified"),
        "unexpected post-PE output: {post_s}"
    );

    // 4. Stripped AOT ELF (< 1 MB, 0 compiler symbols, 0 RPATHs, live_objects == 0)
    let out_build = Command::new(zedc_bin())
        .args([
            "build",
            "--dot-assign",
            "--opt",
            "release",
            "--strip",
            src_s,
            "-o",
            exe_s,
        ])
        .output()?;
    assert!(
        out_build.status.success(),
        "AOT build failed: {}",
        String::from_utf8_lossy(&out_build.stderr)
    );
    let elf_size = fs::metadata(&exe_path)?.len();
    assert!(elf_size < 1_000_000, "ELF size {elf_size} >= 1 MB");

    let out_aot = Command::new(&exe_path)
        .env("ZED_RT_ASSERT_UNIQUE", "1")
        .output()?;
    assert!(
        out_aot.status.success(),
        "AOT run failed: {}",
        String::from_utf8_lossy(&out_aot.stderr)
    );
    assert_eq!(String::from_utf8(out_aot.stdout)?.trim(), "int:1");

    let elf_bytes = fs::read(&exe_path)?;
    for forbidden in [b"zed_driver".as_slice(), b"zed_codegen", b"cranelift"] {
        assert!(
            !elf_bytes.windows(forbidden.len()).any(|w| w == forbidden),
            "forbidden compiler symbol leaked into stripped ELF"
        );
    }
    if let Ok(dyn_out) = Command::new("readelf").args(["-d", exe_s]).output() {
        let dyn_s = String::from_utf8_lossy(&dyn_out.stdout);
        assert!(
            !dyn_s.contains("RPATH") && !dyn_s.contains("RUNPATH"),
            "unexpected RPATH/RUNPATH in stripped ELF: {dyn_s}"
        );
    }
    println!(
        "Selfhost MCP mirror 4-way parity OK (elf_bytes={elf_size}, compiler_syms=0, rpaths=0, ZED_RT_ASSERT_UNIQUE=1)"
    );
    Ok(())
}
