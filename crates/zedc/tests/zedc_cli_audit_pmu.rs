//! Deep pre-`v0.0.1` security, 4-way differential parity (`< 1 MB` stripped ELF),
//! and hardware-PMU `1x -> 8x` scaling audit suite for `crates/zedc`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_driver::{PackageConfig, RunConfig, SyntaxMode, run_workspace_jit};
use zedc::mcp_patch_rpc::{McpPatchSession, handle_mcp_patch_apply};
use zedc::{LspServer, bench_emit_abi_bindings};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type AuditRes = Result<(), Box<dyn Error>>;

const RUNS: usize = 5;
static SEQ: AtomicU64 = AtomicU64::new(0);

fn fresh_tmp_dir(tag: &str) -> PathBuf {
    let seq = SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR"))
        .join(format!("zedc-audit-pmu-{tag}-{}-{seq}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    let _ = fs::create_dir_all(&dir);
    dir
}

struct TempDirGuard(PathBuf);

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn zedc_bin() -> &'static str {
    env!("CARGO_BIN_EXE_zedc")
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

#[test]
fn security_abi_codegen_rejects_c11_and_python_injection() -> AuditRes {
    let valid_src = "@export(\"c\")\nadd(a: i64, b: i64) -> i64 = a + b;\n";
    let bad_prefixes = [
        "",
        "1leading_digit",
        "bad;system(0)",
        "bad\nimport os",
        "bad\"quote",
        "a_prefix_that_is_far_too_long_for_any_reasonable_c11_or_python_identifier_limit_exceeding_one_hundred_and_twenty_eight_bytes_total",
    ];
    for pfx in bad_prefixes {
        for lang in ["c", "python"] {
            let err = bench_emit_abi_bindings(valid_src, pfx, lang)
                .expect_err("malicious ABI prefix must fail closed");
            assert!(
                err.to_string().contains("invalid"),
                "expected invalid identifier diagnostic for prefix `{pfx}` ({lang}), got: {err}"
            );
        }
    }

    let injected_name_src =
        "@export(\"c\", name: \"ok(); system(0); //\")\nadd(a: i64, b: i64) -> i64 = a + b;\n";
    for lang in ["c", "python"] {
        let err = bench_emit_abi_bindings(injected_name_src, "safe_pfx", lang)
            .expect_err("malicious @export name must fail closed");
        assert!(
            err.to_string().contains("invalid"),
            "expected invalid identifier diagnostic for @export name ({lang}), got: {err}"
        );
    }

    let c_ok = bench_emit_abi_bindings(valid_src, "safe_pfx", "c")?;
    let py_ok = bench_emit_abi_bindings(valid_src, "safe_pfx", "python")?;
    assert!(c_ok.contains("safe_pfx_add_call"));
    assert!(py_ok.contains("class SafePfxBindings:"));
    Ok(())
}

#[test]
fn security_lsp_rejects_remote_file_uri_authority() {
    let mut srv = LspServer::new(100, SyntaxMode::DotAssign);
    let init = r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"rootUri":"file://evil.example/etc","workspaceFolders":[{"uri":"file://attacker.invalid/root","name":"bad"}]}}"#;
    let resp = srv.handle_message(init).expect("initialize response");
    assert!(resp.contains("\"capabilities\""));

    let hover = r#"{"jsonrpc":"2.0","id":2,"method":"textDocument/hover","params":{"textDocument":{"uri":"file://evil.example/etc/passwd"},"position":{"line":0,"character":0}}}"#;
    let hresp = srv.handle_message(hover).expect("hover response");
    assert!(
        hresp.contains("\"result\":null") || hresp.contains("\"error\""),
        "remote file:// authority must not load arbitrary files: {hresp}"
    );
}

#[test]
fn security_mcp_patch_apply_rejects_inverted_overflow_and_non_regular_files() -> AuditRes {
    let dir = TempDirGuard(fresh_tmp_dir("mcp_sec"));
    let src_path = dir.0.join("ok.zed");
    fs::write(&src_path, "main() -> int = 1;\n")?;
    let sub_dir = dir.0.join("subdir");
    fs::create_dir_all(&sub_dir)?;

    let mut session = McpPatchSession::with_root(&dir.0)?;

    // 1. Inverted edit range (start > end) must fail closed.
    let req_inv = format!(
        r#"{{"jsonrpc":"2.0","id":1,"method":"tools/call","params":{{"name":"patch_apply","arguments":{{"file":{},"edits":[{{"start":10,"end":2,"replacement":"42"}}],"dry_run":true}}}}}}"#,
        json_escape(&src_path.to_string_lossy())
    );
    let err_inv = handle_mcp_patch_apply(&req_inv, &mut session)
        .expect_err("inverted start > end edit must fail closed");
    assert!(
        err_inv.to_string().contains("start (10) > end (2)"),
        "unexpected error: {err_inv}"
    );

    // 2. Overflowing byte offset (> u32::MAX) must fail closed (no silent u32::MAX saturation).
    let huge: u64 = u64::from(u32::MAX) + 77;
    let req_ovf = format!(
        r#"{{"jsonrpc":"2.0","id":2,"method":"tools/call","params":{{"name":"patch_apply","arguments":{{"file":{},"edits":[{{"start":{huge},"end":{huge},"replacement":"42"}}],"dry_run":true}}}}}}"#,
        json_escape(&src_path.to_string_lossy())
    );
    let err_ovf = handle_mcp_patch_apply(&req_ovf, &mut session)
        .expect_err("offset > u32::MAX must fail closed");
    assert!(
        err_ovf.to_string().contains("u32::MAX"),
        "unexpected error: {err_ovf}"
    );

    // 3. Directory (non-regular file) must fail closed via bounded regular-file reader.
    let req_dir = format!(
        r#"{{"jsonrpc":"2.0","id":3,"method":"tools/call","params":{{"name":"patch_apply","arguments":{{"file":{},"dry_run":true}}}}}}"#,
        json_escape(&sub_dir.to_string_lossy())
    );
    let err_dir = handle_mcp_patch_apply(&req_dir, &mut session)
        .expect_err("directory path must fail closed");
    assert!(
        err_dir.to_string().contains("not a regular file")
            || err_dir.to_string().contains("failed to read"),
        "unexpected error: {err_dir}"
    );
    Ok(())
}

#[test]
fn four_way_differential_parity_and_sub_1mb_stripped_elf() -> AuditRes {
    let dir = TempDirGuard(fresh_tmp_dir("parity_elf"));
    let src_path = dir.0.join("parity.zed");
    let elf_path = dir.0.join("parity_bin");
    let source = concat!(
        "fib(n: int) -> int = if n <= 1 { n } else { fib(n - 1) + fib(n - 2) };\n",
        "main() -> int = fib(12) + 100;\n",
    );
    fs::write(&src_path, source)?;

    // 1. zed-kernel interpreter via `zedc run --interp`
    let out_kernel = Command::new(zedc_bin())
        .args(["run", "--interp", "--dot-assign"])
        .arg(&src_path)
        .output()?;
    assert!(
        out_kernel.status.success(),
        "kernel failed: {}",
        String::from_utf8_lossy(&out_kernel.stderr)
    );
    let s_kernel = String::from_utf8_lossy(&out_kernel.stdout)
        .trim()
        .to_owned();

    // 2. Pre-PE JIT (`--opt fast`)
    let out_fast = Command::new(zedc_bin())
        .args(["run", "--opt", "fast", "--dot-assign"])
        .arg(&src_path)
        .output()?;
    assert!(
        out_fast.status.success(),
        "fast JIT failed: {}",
        String::from_utf8_lossy(&out_fast.stderr)
    );
    let s_fast = String::from_utf8_lossy(&out_fast.stdout).trim().to_owned();

    // 3. Post-PE JIT (`--opt release`)
    let out_rel = Command::new(zedc_bin())
        .args(["run", "--opt", "release", "--dot-assign"])
        .arg(&src_path)
        .output()?;
    assert!(
        out_rel.status.success(),
        "release JIT failed: {}",
        String::from_utf8_lossy(&out_rel.stderr)
    );
    let s_rel = String::from_utf8_lossy(&out_rel.stdout).trim().to_owned();

    // 4. Stripped AOT ELF (`zedc build --opt release`)
    let build_out = Command::new(zedc_bin())
        .args(["build", "--opt", "release", "--strip", "--dot-assign", "-o"])
        .arg(&elf_path)
        .arg(&src_path)
        .output()?;
    assert!(
        build_out.status.success(),
        "AOT build failed: {}",
        String::from_utf8_lossy(&build_out.stderr)
    );

    let elf_bytes = fs::read(&elf_path)?;
    assert!(
        elf_bytes.starts_with(b"\x7fELF"),
        "expected ELF magic header"
    );
    assert!(
        elf_bytes.len() < 1_048_576,
        "stripped AOT ELF must be < 1 MB, got {} bytes",
        elf_bytes.len()
    );
    for forbidden in [
        b".debug_info".as_slice(),
        b".debug_line".as_slice(),
        b".debug_abbrev".as_slice(),
    ] {
        assert!(
            !elf_bytes.windows(forbidden.len()).any(|w| w == forbidden),
            "stripped AOT ELF must not contain DWARF `{}`",
            String::from_utf8_lossy(forbidden)
        );
    }
    let symbols = zed_codegen::ffi_call::extract_elf_symbol_records(&elf_bytes)?;
    for sym in symbols {
        assert!(
            !zed_codegen::COMPILER_SYMBOL_DENYLIST
                .iter()
                .any(|bad| sym.name.to_ascii_lowercase().contains(bad)),
            "forbidden compiler symbol in stripped ELF: {}",
            sym.name
        );
    }

    let out_aot = Command::new(&elf_path).output()?;
    assert!(
        out_aot.status.success(),
        "AOT ELF execution failed: {}",
        String::from_utf8_lossy(&out_aot.stderr)
    );
    let s_aot = String::from_utf8_lossy(&out_aot.stdout).trim().to_owned();

    // 5. In-process JIT run confirming `live_objects == 0`.
    let pkg_cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let inproc = run_workspace_jit(&src_path, pkg_cfg, &RunConfig::default(), None)?;
    assert_eq!(inproc.live_objects, 0, "RC leak in in-process JIT run");
    assert_eq!(inproc.surface, "244");

    let norm = |s: &str| s.strip_prefix("int:").unwrap_or(s).to_owned();
    assert_eq!(norm(&s_kernel), "244");
    assert_eq!(norm(&s_fast), "244");
    assert_eq!(norm(&s_rel), "244");
    assert_eq!(norm(&s_aot), "244");
    eprintln!(
        "[zedc_cli_audit_pmu] 4-way parity PASS (result={s_aot}, stripped ELF={} bytes, live_objects=0)",
        elf_bytes.len()
    );
    Ok(())
}

fn build_multi_diag_source(n: usize) -> String {
    let mut src = String::with_capacity(n * 36);
    for i in 0..n {
        let _ = writeln!(src, "f_{i}() -> int = missing_ident_{i} + 1;");
    }
    src
}

fn build_abi_export_source(n: usize) -> String {
    let mut src = String::with_capacity(n * 64);
    for i in 0..n {
        let _ = writeln!(
            src,
            "@export(\"c\")\nfn_{i}(a: i64, b: i64) -> i64 = a + b + {i};"
        );
    }
    src
}

#[test]
fn pmu_scaling_lsp_diagnostics_and_abi_bindings_with_negative_controls() -> AuditRes {
    // 1. LSP pull diagnostics (`build_pull_diagnostics_response` -> `LineIndex` O(N + D log L)).
    let uri = "file:///tmp/pmu_diag_audit.zed";
    let pull_req = format!(
        r#"{{"jsonrpc":"2.0","id":7,"method":"textDocument/diagnostic","params":{{"textDocument":{{"uri":"{uri}"}}}}}}"#
    );
    let rep_diag = check_scaling(
        "lsp_pull_diagnostics_linear_64_to_512",
        64,
        RUNS,
        |n| {
            let src = build_multi_diag_source(n);
            let mut srv = LspServer::new(100, SyntaxMode::DotAssign);
            let open = format!(
                r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{uri}","languageId":"zed","version":1,"text":{}}}}}}}"#,
                json_escape(&src)
            );
            let _ = srv.handle_message(&open);
            let _ = srv.drain_notifications();
            std::cell::RefCell::new(srv)
        },
        |srv| {
            let resp = srv
                .borrow_mut()
                .handle_message(&pull_req)
                .expect("pull diagnostics response");
            black_box(resp.len())
        },
    )?;
    eprintln!(
        "[zedc_cli_audit_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep_diag.name,
        rep_diag.metric,
        rep_diag.work_ratio,
        rep_diag.work_small,
        rep_diag.work_large,
        rep_diag.bytes_ratio,
        rep_diag.bytes_small,
        rep_diag.bytes_large
    );
    rep_diag.assert_bytes(BytesExpectation::MustAllocate)?;
    rep_diag.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(
        rep_diag.work_ratio <= PREFERRED_RATIO,
        "diagnostics work {:.2}x > {PREFERRED_RATIO:.2}x",
        rep_diag.work_ratio
    );

    // 2. ABI C11 & Python bindings emission with identifier validation (`O(N)`).
    let rep_abi = check_scaling(
        "abi_bindings_emit_c_and_py_linear_16_to_128",
        16,
        RUNS,
        build_abi_export_source,
        |src| {
            let c = bench_emit_abi_bindings(src, "bench_abi", "c").expect("c bindings");
            let py = bench_emit_abi_bindings(src, "bench_abi", "python").expect("py bindings");
            black_box(c.len() + py.len())
        },
    )?;
    eprintln!(
        "[zedc_cli_audit_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep_abi.name,
        rep_abi.metric,
        rep_abi.work_ratio,
        rep_abi.work_small,
        rep_abi.work_large,
        rep_abi.bytes_ratio,
        rep_abi.bytes_small,
        rep_abi.bytes_large
    );
    rep_abi.assert_bytes(BytesExpectation::MustAllocate)?;
    rep_abi.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(
        rep_abi.work_ratio <= PREFERRED_RATIO,
        "ABI bindings work {:.2}x > {PREFERRED_RATIO:.2}x",
        rep_abi.work_ratio
    );

    // 3. O(1) strictly zero-allocation (`ExpectZero`) check on open unit count inspection.
    let rep_o1 = check_scaling(
        "lsp_open_unit_count_o1_zero_alloc_64_to_512",
        64,
        RUNS,
        |n| {
            let src = build_multi_diag_source(n);
            let mut srv = LspServer::new(100, SyntaxMode::DotAssign);
            let open = format!(
                r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{uri}","languageId":"zed","version":1,"text":{}}}}}}}"#,
                json_escape(&src)
            );
            let _ = srv.handle_message(&open);
            srv
        },
        |srv| {
            let mut acc = 0usize;
            for _ in 0..256 {
                acc += srv.session().open_unit_count();
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[zedc_cli_audit_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep_o1.name,
        rep_o1.metric,
        rep_o1.work_ratio,
        rep_o1.work_small,
        rep_o1.work_large,
        rep_o1.bytes_ratio,
        rep_o1.bytes_small,
        rep_o1.bytes_large
    );
    rep_o1.assert_bytes(BytesExpectation::ExpectZero)?;
    rep_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    // 4. Negative control A: quadratic O(N^2) loop MUST be rejected by `check_scaling`.
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_rejected",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i.wrapping_mul(j)));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got: {neg_quad:?}"
    );

    // 5. Negative control B: hidden heap allocation MUST be rejected by `BytesExpectation::ExpectZero`.
    let rep_alloc = check_scaling(
        "neg_ctrl_hidden_alloc_rejected",
        64,
        RUNS,
        |n| n,
        |&n| {
            let v: Vec<u8> = vec![1u8; n * 64];
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocation negative control must fail with UnexpectedAllocation"
    );
    Ok(())
}
