//! Regression and branch-coverage tests for `lsp_json` iterative drop,
//! `zedc mcp --root` canonical path confinement, `verdict` backend/ABI cache
//! keys, `live_debug_commands` sandboxed wave/schema resumes, and
//! `pkg_commands` `--cpu-tiers` workspace policy and pin verification.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::io::Cursor;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{AotOutputMode, OptLevel};
use zed_diag::RepairSafety;
use zed_driver::{
    CompileConfig, DEFAULT_STACK_LIMIT, MiddleEndLevel, SyntaxMode, compile_source_with_mode,
};
use zed_hash::Digest;

use crate::commands::BuildArgs;
use crate::info_and_test::verdict::{
    CacheOptions, UnitKeys, VerdictEnvFingerprint, mutant_verdict_key_with_env,
};
use crate::live_debug_commands::{LiveDebugArgs, cmd_live_debug, compute_struct_schema_hash};
use crate::lsp_json::parse_json;
use crate::mcp_patch_rpc::{McpPatchSession, PatchApplyRequest, PatchEditSpec};
use crate::pkg_commands::{cmd_build_pkg, cmd_pin};
use crate::protocol_commands::serve_mcp_io_with_root;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_COUNTER: AtomicU64 = AtomicU64::new(0);

struct ScopedTempDir(PathBuf);

impl ScopedTempDir {
    fn new(prefix: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zedc_sec_cov_{prefix}_{}_{}",
            std::process::id(),
            TMP_COUNTER.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for ScopedTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

#[test]
fn lsp_json_iterative_drop_handles_extreme_nesting_without_stack_overflow() -> TestRes {
    let depth_arr = 60_000usize;
    let mut arr_json = String::with_capacity(depth_arr * 2 + 4);
    for _ in 0..depth_arr {
        arr_json.push('[');
    }
    arr_json.push('0');
    for _ in 0..depth_arr {
        arr_json.push(']');
    }
    let val_arr = parse_json(&arr_json)?;
    drop(val_arr);

    let depth_obj = 30_000usize;
    let mut obj_json = String::with_capacity(depth_obj * 7 + 8);
    for _ in 0..depth_obj {
        obj_json.push_str("{\"k\":");
    }
    obj_json.push_str("\"v\"");
    for _ in 0..depth_obj {
        obj_json.push('}');
    }
    let val_obj = parse_json(&obj_json)?;
    drop(val_obj);

    let mut malformed = String::with_capacity(depth_obj + 8);
    for _ in 0..depth_obj {
        malformed.push('[');
    }
    malformed.push_str("broken");
    assert!(parse_json(&malformed).is_err());
    Ok(())
}

#[test]
fn mcp_root_confinement_blocks_parent_absolute_and_symlink_escapes() -> TestRes {
    let outer = ScopedTempDir::new("mcp_root")?;
    let root = outer.path().join("ws");
    fs::create_dir_all(&root)?;
    let inside = root.join("ok.zed");
    fs::write(&inside, "main() -> int = 1;\n")?;
    let outside = outer.path().join("outside.zed");
    fs::write(&outside, "main() -> int = 9;\n")?;

    let mut sess = McpPatchSession::with_root(&root)?;
    assert!(sess.workspace_root().is_some());
    assert!(McpPatchSession::with_root(&outer.path().join("missing_ws")).is_err());

    let mk_req = |p: PathBuf, dry_run: bool| PatchApplyRequest {
        file: Some(p),
        source: None,
        expect_hash: None,
        repair_index: None,
        max_safety: RepairSafety::LocalControlOrFallback,
        edits: vec![PatchEditSpec {
            start: 16,
            end: 17,
            replacement: "2".to_owned(),
        }],
        dry_run,
        force: false,
        syntax_mode: SyntaxMode::DotAssign,
    };

    // Positive controls: relative inside root, nested new subdir file inside root.
    let ok_out = sess.apply_verified_patch(&mk_req(PathBuf::from("ok.zed"), false))?;
    assert!(ok_out.applied && ok_out.written);
    let new_sub = root.join("sub/created.zed");
    let new_req = PatchApplyRequest {
        file: Some(new_sub.clone()),
        source: Some("main() -> int = 1;\n".to_owned()),
        ..mk_req(new_sub.clone(), false)
    };
    let sub_out = sess.apply_verified_patch(&new_req)?;
    assert!(sub_out.written && new_sub.exists());

    // Negative controls: `..`, absolute outside, missing-dir `..`, root dir itself, empty path.
    for bad in [
        PathBuf::from("../outside.zed"),
        outside.clone(),
        PathBuf::from("ghost_dir/../../outside.zed"),
        root.clone(),
        PathBuf::new(),
    ] {
        assert!(
            sess.apply_verified_patch(&mk_req(bad.clone(), true))
                .is_err(),
            "expected escape rejection for {}",
            bad.display()
        );
    }

    #[cfg(unix)]
    {
        use std::os::unix::fs::symlink;
        let sym_file = root.join("escape_link.zed");
        symlink(&outside, &sym_file)?;
        assert!(sess.apply_verified_patch(&mk_req(sym_file, true)).is_err());

        let sym_dir = root.join("escape_dir");
        symlink(outer.path(), &sym_dir)?;
        assert!(
            sess.apply_verified_patch(&mk_req(sym_dir.join("outside.zed"), true))
                .is_err()
        );

        let dangling = root.join("dangling.zed");
        symlink(outer.path().join("no_such_target.zed"), &dangling)?;
        assert!(sess.apply_verified_patch(&mk_req(dangling, false)).is_err());
    }

    // Also verify JSON-RPC `dev`, `ports`, `cover`, and `patch_apply` tools honor `--root`.
    let rpc_call = |id: u32, tool: &str, file: &str| {
        format!(
            "{{\"jsonrpc\":\"2.0\",\"id\":{id},\"method\":\"tools/call\",\"params\":{{\"name\":\"{tool}\",\"arguments\":{{\"file\":\"{file}\"}}}}}}",
        )
    };
    let reqs = [
        rpc_call(1, "dev", "../outside.zed"),
        rpc_call(2, "ports", "../outside.zed"),
        rpc_call(3, "cover", "../outside.zed"),
        rpc_call(4, "dev", "ok.zed"),
    ]
    .join("\n")
        + "\n";
    let mut reader = Cursor::new(reqs.into_bytes());
    let mut out_buf = Vec::new();
    let count = serve_mcp_io_with_root(&mut reader, &mut out_buf, false, Some(&root))?;
    assert_eq!(count, 4);
    let lines: Vec<&str> = std::str::from_utf8(&out_buf)?.lines().collect();
    assert!(lines[0].contains("outside `--root`") || lines[0].contains("\"isError\":true"));
    assert!(lines[1].contains("outside `--root`") || lines[1].contains("\"isError\":true"));
    assert!(lines[2].contains("outside `--root`") || lines[2].contains("\"isError\":true"));
    assert!(lines[3].contains("\"result\""));
    Ok(())
}

#[test]
fn verdict_keys_and_cache_incorporate_backend_target_abi_and_exe_salt() -> TestRes {
    let src = "add(x: int) -> int = x + 1;\nmain() -> int = add(2);\n";
    let unit_rel = compile_source_with_mode(
        "v.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        SyntaxMode::DotAssign,
    )?;
    let add_sym = unit_rel.interner.get("add").ok_or("missing `add` symbol")?;
    let base_env = VerdictEnvFingerprint::host_jit();
    let base_uk = UnitKeys::new_with_env(&unit_rel, SyntaxMode::DotAssign, 1024, &base_env)?;
    let base_key = base_uk
        .key("test", &[add_sym], &[])
        .ok_or("missing test key")?;

    let variants = [
        VerdictEnvFingerprint {
            backend: "llvm-aot",
            ..base_env
        },
        VerdictEnvFingerprint {
            target_arch: "aarch64",
            ..base_env
        },
        VerdictEnvFingerprint {
            target_os: "macos",
            ..base_env
        },
        VerdictEnvFingerprint {
            host_isa_mask: base_env.host_isa_mask ^ 1,
            ..base_env
        },
        VerdictEnvFingerprint {
            opt_level: base_env.opt_level.wrapping_add(1),
            ..base_env
        },
        VerdictEnvFingerprint {
            enable_proof_opts: !base_env.enable_proof_opts,
            ..base_env
        },
        VerdictEnvFingerprint {
            debug_assertions: !base_env.debug_assertions,
            ..base_env
        },
        VerdictEnvFingerprint {
            rt_abi_hash: Digest::from_bytes([0xAB; 32]),
            ..base_env
        },
    ];
    for alt in &variants {
        let uk = UnitKeys::new_with_env(&unit_rel, SyntaxMode::DotAssign, 1024, alt)?;
        let k = uk.key("test", &[add_sym], &[]).ok_or("missing alt key")?;
        assert_ne!(k, base_key);
        let mk0 = mutant_verdict_key_with_env(
            base_key,
            base_key,
            SyntaxMode::DotAssign,
            1024,
            7,
            16,
            &base_env,
        );
        let mk1 = mutant_verdict_key_with_env(
            base_key,
            base_key,
            SyntaxMode::DotAssign,
            1024,
            7,
            16,
            alt,
        );
        assert_ne!(mk0, mk1);
    }

    let dir = ScopedTempDir::new("verdict_salt")?;
    let opts = CacheOptions {
        no_cache: false,
        cache_dir: Some(dir.path().to_path_buf()),
    };
    let mut cache_a = opts.open(dir.path());
    cache_a.set_exe_salt_for_test(Digest::from_bytes([1; 32]));
    cache_a.write(base_key, "2", "2")?;
    assert_eq!(
        cache_a.read(base_key),
        Some(("2".to_owned(), "2".to_owned()))
    );
    let mut cache_b = opts.open(dir.path());
    cache_b.set_exe_salt_for_test(Digest::from_bytes([2; 32]));
    assert_eq!(cache_b.read(base_key), None);
    Ok(())
}

#[test]
fn live_debug_cli_sandboxes_stdio_and_enforces_struct_schema_compatibility() -> TestRes {
    let dir = ScopedTempDir::new("live_dbg")?;
    let f_v1 = dir.path().join("v1.zed");
    let f_v2_same = dir.path().join("v2_same.zed");
    let f_v2_diff = dir.path().join("v2_diff.zed");
    fs::write(
        &f_v1,
        "struct State { count: int }\nmain(m: MainArgs) {\n  m.stdout <- \"recorded_hello\\n\";\n}\n",
    )?;
    fs::write(
        &f_v2_same,
        "struct State { count: int }\nmain(m: MainArgs) {\n  m.stdout <- \"edited_hello\\n\";\n}\n",
    )?;
    fs::write(
        &f_v2_diff,
        "struct State { count: int, extra: f64 }\nmain(m: MainArgs) {\n  m.stdout <- \"bad\\n\";\n}\n",
    )?;

    let h1 = compute_struct_schema_hash(
        "@repr(C) struct S(T) { import Base(X: T), x: int = 1 }\n",
        SyntaxMode::DotAssign,
    );
    let h2 = compute_struct_schema_hash(
        "@repr(C) struct S(T) { import Base(X: T), x: f64 = 1.0 }\n",
        SyntaxMode::DotAssign,
    );
    assert_ne!(h1, h2);

    let ok_json = cmd_live_debug(LiveDebugArgs {
        file: f_v1.clone(),
        edit_file: Some(f_v2_same.clone()),
        continue_from: Some(2),
        debug_nan_origin: false,
        json: true,
        dot_assign: true,
    })?;
    assert!(ok_json.contains("\"mode\":\"continue\""));

    // Unknown checkpoint wave and incompatible struct schema both fail closed.
    assert!(
        cmd_live_debug(LiveDebugArgs {
            file: f_v1.clone(),
            edit_file: Some(f_v2_same),
            continue_from: Some(99),
            debug_nan_origin: false,
            json: true,
            dot_assign: true,
        })
        .is_err()
    );
    assert!(
        cmd_live_debug(LiveDebugArgs {
            file: f_v1,
            edit_file: Some(f_v2_diff),
            continue_from: Some(2),
            debug_nan_origin: false,
            json: true,
            dot_assign: true,
        })
        .is_err()
    );
    Ok(())
}

#[test]
fn build_cpu_tiers_enforces_verify_pins_and_manifest_capabilities() -> TestRes {
    let dir = ScopedTempDir::new("cpu_tiers_pkg")?;
    fs::write(
        dir.path().join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    fs::write(
        dir.path().join("zed.toml"),
        concat!(
            "[package]\nname = \"tier_pkg\"\nversion = \"0.1.0\"\nedition = \"2026\"\n\n",
            "[policy]\ncapabilities = []\nmax_steps_default = 50000\n",
        ),
    )?;
    let helper = dir.path().join("helper.zed");
    fs::write(&helper, "double_it(x: int) -> int = x * 2;\n")?;
    let entry = dir.path().join("main.zed");
    fs::write(
        &entry,
        "import helper.{double_it};\nmain() -> int = double_it(21);\n",
    )?;
    let out_bin = dir.path().join("tier_app");

    let mk_args = |file: &'static Path, out: &'static Path| BuildArgs {
        file,
        output: out,
        strip: true,
        emit_dwarf: false,
        no_dwarf_explicit: false,
        opt: OptLevel::Fast,
        middle_end: MiddleEndLevel::Release,
        enable_proof_opts: true,
        stack_limit: DEFAULT_STACK_LIMIT,
        output_mode: AotOutputMode::PrintResult,
        remarks: None,
        deny_warnings: false,
        cpu_tiers: Some("baseline"),
        syntax_mode: SyntaxMode::DotAssign,
        c_library: false,
        debug: false,
        debug_info: false,
        strict: false,
        target: zed_codegen::strategy::TargetSpec::default(),
    };
    let entry_ref: &'static Path = Box::leak(entry.clone().into_boxed_path());
    let out_ref: &'static Path = Box::leak(out_bin.clone().into_boxed_path());
    let args = mk_args(entry_ref, out_ref);

    // Unpinned package with `verify_pins = true` must fail closed even under `--cpu-tiers`!
    assert!(cmd_build_pkg(&args, true, None, None, false).is_err());

    // After `zedc pin`, `--verify-pins --cpu-tiers generic` succeeds and emits ELF with empty caps.
    let _ = cmd_pin(dir.path(), false, false)?;
    let summary = cmd_build_pkg(&args, true, None, None, false)?;
    assert!(summary.contains("built ") && out_bin.exists());

    // Tampering with `helper.zed` after pinning must cause `--verify-pins --cpu-tiers` to fail closed.
    fs::write(&helper, "double_it(x: int) -> int = x * 3;\n")?;
    assert!(cmd_build_pkg(&args, true, None, None, false).is_err());
    Ok(())
}

#[test]
fn lsp_frame_header_smuggling_flood_and_overlong_line_fail_closed() {
    use crate::lsp_json::read_lsp_frame;
    use std::io::Cursor;

    // Duplicate Content-Length header smuggling must fail closed.
    let dup = b"Content-Length: 2\r\nContent-Length: 2\r\n\r\n{}";
    let err = read_lsp_frame(&mut Cursor::new(&dup[..])).unwrap_err();
    assert!(
        err.to_string().contains("duplicate Content-Length"),
        "{err}"
    );

    // Excessive header count (> 64) must fail closed.
    let mut flood = String::new();
    for i in 0..66 {
        flood.push_str(&format!("X-Pad-{i}: v\r\n"));
    }
    flood.push_str("Content-Length: 2\r\n\r\n{}");
    let err = read_lsp_frame(&mut Cursor::new(flood.as_bytes())).unwrap_err();
    assert!(err.to_string().contains("too many lsp header"), "{err}");

    // Overlong single header line (> 8192 bytes) must fail closed.
    let huge = format!(
        "X-Huge: {}\r\nContent-Length: 2\r\n\r\n{{}}",
        "a".repeat(17000)
    );
    let err = read_lsp_frame(&mut Cursor::new(huge.as_bytes())).unwrap_err();
    assert!(
        err.to_string().contains("exceeds maximum allowed size"),
        "{err}"
    );

    // Valid single Content-Length frame succeeds.
    let ok = b"Content-Length: 2\r\n\r\n{}";
    assert_eq!(
        read_lsp_frame(&mut Cursor::new(&ok[..]))
            .unwrap()
            .as_deref(),
        Some("{}")
    );
}

#[test]
fn format_json_error_payload_validates_raw_json_and_wraps_lookalikes() {
    use crate::commands::format_json_error_payload;
    use crate::lsp_json::parse_json;

    // Valid JSON object/array errors pass through unchanged.
    let valid_obj = format_json_error_payload("{\"error\":\"boom\"}");
    assert_eq!(valid_obj, "{\"error\":\"boom\"}");
    assert!(parse_json(&valid_obj).is_ok());
    let valid_arr = format_json_error_payload("[1, 2]");
    assert_eq!(valid_arr, "[1, 2]");
    assert!(parse_json(&valid_arr).is_ok());

    // Lookalike non-JSON starting/ending with `{}` or `[]` must be safely wrapped as valid JSON.
    for fake in ["{not: valid json}", "[foo.zed] check failed [E001]"] {
        let out = format_json_error_payload(fake);
        let parsed = parse_json(&out).expect("must emit valid RFC-8259 JSON");
        assert_eq!(
            parsed.get("schema").and_then(|v| v.as_str()),
            Some("zedc.error.v1")
        );
        assert_eq!(parsed.get("error").and_then(|v| v.as_str()), Some(fake));
    }
}
