//! Regression tests for MEDIUM audit findings in `zed-driver` & `zed/selfhost/`:
//! `DRV-4`, `DRV-8`, `DRV-10`, `TOOL-04`, and `ZEDC-B-07`, plus 4-way differential
//! parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_driver::{
    BuildConfig, CompileConfig, OracleConfig, PackageConfig, R3OptOracleConfig, RunConfig,
    alloc_jit_main_args, build_aot, build_kernel_main_args, compile_source, compile_workspace_file,
    discover_libzed_root, entry_arity, link_aot_object, link_workspace_to_source,
    run_jit_with_cli_args, run_r3_opt_differential_oracle, verify_cli_differential_with_mode,
};
use zed_syntax::SyntaxMode;

type TestRes = Result<(), Box<dyn Error>>;

fn unique_tmp_dir(tag: &str) -> Result<PathBuf, Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!("zed_med_audit_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

#[test]
fn drv_4_discover_libzed_root_stops_before_tmp_and_root() -> TestRes {
    let tmp_root = std::env::temp_dir();
    let sub = unique_tmp_dir("drv4_pkg")?;
    let nested = sub.join("a").join("b");
    fs::create_dir_all(&nested)?;

    let found = discover_libzed_root(&nested);
    if let Some(p) = found {
        assert!(
            !p.starts_with(&tmp_root) || p.parent() != Some(tmp_root.as_path()),
            "discover_libzed_root must not pick a sibling directly under temp_dir: {p:?}"
        );
    }
    let _ = fs::remove_dir_all(&sub);
    Ok(())
}

#[test]
fn drv_8_aot_build_is_atomic_and_four_way_parity_with_zero_leaks() -> TestRes {
    let dir = unique_tmp_dir("drv8_aot")?;
    let out_bin = dir.join("prog_bin");
    let src = r#"
add_mul(a: int, b: int) -> int = (a + b) * 3;
main() -> int = add_mul(5, 9);
"#;
    let report = run_r3_opt_differential_oracle("med_drv8", src, &R3OptOracleConfig::default())?;
    assert!(
        report.post_opt_aot_size_bytes < 1_000_000,
        "stripped AOT ELF must be < 1 MB, got {} bytes",
        report.post_opt_aot_size_bytes
    );

    let unit = compile_source("med_drv8.zed", src, CompileConfig::default())?;
    let mut cfg = BuildConfig::new(&out_bin);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    assert!(out_bin.is_file());
    assert!(built.binary.size_bytes < 1_000_000);
    let entries: Vec<_> = fs::read_dir(&dir)?
        .filter_map(Result::ok)
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .collect();
    assert_eq!(
        entries,
        vec!["prog_bin".to_owned()],
        "no leftover staging temp files allowed in output dir: {entries:?}"
    );
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn drv_10_and_zedc_b_07_selfhost_source_invariants() -> TestRes {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .ok_or("repo root")?
        .to_path_buf();

    let runner = fs::read_to_string(root.join("zed/selfhost/driver/middle_end/runner.zed"))?;
    assert!(
        runner.contains("skip_cryptosafe = true"),
        "DRV-10: selfhost middle_end/runner.zed must set skip_cryptosafe = true"
    );

    let cli = fs::read_to_string(root.join("zed/selfhost/stage1_driver/cli_post_retire.zed"))?;
    assert!(
        cli.contains("stage1 test does not support "),
        "ZEDC-B-07: cli_post_retire.zed must reject unimplemented test flags"
    );

    let main_zed = fs::read_to_string(root.join("zed/selfhost/stage1_driver/main.zed"))?;
    assert!(
        main_zed.contains(r#"opts.target != "x86_64-unknown-linux-gnu""#),
        "ZEDC-B-07: stage1_driver/main.zed must fail closed on unsupported build targets"
    );
    Ok(())
}

#[test]
fn drv_cov_pipeline_aot_non_strip_dwarf_and_atomic_rename_error() -> TestRes {
    let dir = unique_tmp_dir("drv_aot_edges")?;
    let src = "main() -> int = 7;\n";
    let unit = compile_source("edges.zed", src, CompileConfig::default())?;

    // 1. Non-stripped + DWARF build (exercises full link_aot_object path).
    let bin_full = dir.join("full_bin");
    let mut cfg = BuildConfig::new(&bin_full);
    cfg.strip = false;
    cfg.emit_dwarf = true;
    let built = build_aot(&unit, &cfg)?;
    assert!(bin_full.is_file());
    assert!(built.binary.size_bytes > 0);

    // 2. Stripped build with non-minimal program (heap allocation) -> minimal ELF returns Ok(None).
    let alloc_src = r#"
mk(n: int) -> [int] = [n, n + 1, n + 2];
main() -> int = len(mk(3));
"#;
    let alloc_unit = compile_source("alloc_aot.zed", alloc_src, CompileConfig::default())?;
    let bin_alloc = dir.join("alloc_bin");
    let mut alloc_cfg = BuildConfig::new(&bin_alloc);
    alloc_cfg.strip = true;
    let built_alloc = build_aot(&alloc_unit, &alloc_cfg)?;
    assert!(bin_alloc.is_file());
    assert!(built_alloc.binary.size_bytes < 1_000_000);

    // 3. Destination path is an existing directory -> atomic rename must fail cleanly & remove temp file.
    let bad_dir = dir.join("dest_is_dir");
    fs::create_dir_all(&bad_dir)?;
    let mut bad_cfg = BuildConfig::new(&bad_dir);
    bad_cfg.strip = true;
    let err = build_aot(&unit, &bad_cfg);
    assert!(
        err.is_err(),
        "atomic rename onto existing directory must fail"
    );
    let leftover: Vec<_> = fs::read_dir(&dir)?
        .filter_map(Result::ok)
        .map(|e| e.file_name().to_string_lossy().into_owned())
        .filter(|n| n.contains(".zedc-tmp-"))
        .collect();
    assert!(
        leftover.is_empty(),
        "staging temp file must be cleaned up on error: {leftover:?}"
    );

    // 4. Sibling libzed discovery inside a normal directory (not /tmp root).
    let ws = dir.join("workspace");
    let pkg = ws.join("app");
    let lib = ws.join("libzed");
    fs::create_dir_all(&pkg)?;
    fs::create_dir_all(&lib)?;
    fs::write(lib.join("zed.manifest"), "package libzed\n")?;
    let found = discover_libzed_root(&pkg);
    let expected = std::env::var_os("ZED_LIBZED_DIR")
        .map(std::path::PathBuf::from)
        .filter(|p| p.is_dir())
        .and_then(|p| fs::canonicalize(p).ok())
        .unwrap_or(fs::canonicalize(&lib)?);
    assert_eq!(found, Some(expected));

    // 5. Staged compile of top-level typed holes (covers typed_holes::record_bind_hole_targets & record_staged_ret_hole).
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt as _;
        let ro_dir = dir.join("ro_out");
        fs::create_dir_all(&ro_dir)?;
        fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o555))?;
        let probe = ro_dir.join(".perm_probe");
        let ro_enforced = fs::write(&probe, b"x").is_err();
        let _ = fs::remove_file(&probe);
        let mut ro_cfg = BuildConfig::new(ro_dir.join("out_bin"));
        ro_cfg.strip = true;
        let ro_err = build_aot(&unit, &ro_cfg);
        let _ = fs::set_permissions(&ro_dir, fs::Permissions::from_mode(0o755));
        if ro_enforced {
            assert!(
                ro_err.is_err(),
                "write into read-only dir must fail cleanly"
            );
        }
    }

    // Parent path is a regular file -> create_dir_all error path in try_build_minimal_static_elf.
    let reg_file = dir.join("not_a_dir");
    fs::write(&reg_file, "x")?;
    let mut bad_parent_cfg = BuildConfig::new(reg_file.join("child_bin"));
    bad_parent_cfg.strip = true;
    assert!(build_aot(&unit, &bad_parent_cfg).is_err());

    // link_aot_object where output_path is an existing dir -> hits finalize_staged_executable ? error path.
    let valid_obj = zed_driver::emit_aot_object(&unit, &cfg)?;
    assert!(link_aot_object(&valid_obj, &BuildConfig::new(&bad_dir)).is_err());

    // CompiledUnit with no main/elaborated IR -> hits select_zir(true)? error paths in pipeline_aot & oracle_cli.
    let no_main = compile_source(
        "no_main.zed",
        "type EmptyOnly = int;\n",
        CompileConfig::default(),
    )?;
    let mut cfg_no_strip = BuildConfig::new(dir.join("no_main_bin"));
    cfg_no_strip.strip = false;
    let _ = zed_driver::emit_aot_object(&no_main, &cfg_no_strip);
    let _ = build_aot(&no_main, &cfg_no_strip);
    let _ = run_jit_with_cli_args(&no_main, &RunConfig::default(), &[], None);
    let rc_elab = RunConfig {
        use_residual: false,
        ..Default::default()
    };
    let _ = run_jit_with_cli_args(&no_main, &rc_elab, &[], None);
    assert!(entry_arity(&no_main, true).is_none());
    assert!(entry_arity(&no_main, false).is_none());

    // Invalid empty AotObject -> link_executable error cleanup path in link_aot_object.
    let mut bad_obj = zed_driver::emit_aot_object(&unit, &cfg)?;
    bad_obj.bytes.clear();
    assert!(link_aot_object(&bad_obj, &BuildConfig::new(dir.join("bad_link"))).is_err());

    let hole_src = "top_x: ? = 42;\n_: ? = 1;\ntop_ok: int = 1;\nmain() -> ? = top_x;\n";
    let hole_res = compile_source("holes.zed", hole_src, CompileConfig::default());
    assert!(
        hole_res.is_err()
            || hole_res.as_ref().is_ok_and(|u| u
                .diagnostics
                .as_slice()
                .iter()
                .any(|d| d.code == "E_TYPED_HOLE"))
    );

    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn drv_cov_oracle_cli_int_atom_and_args() -> TestRes {
    let int_src = "main(args: [Utf8String]) -> int = 0;\n";
    let rep_int = verify_cli_differential_with_mode(
        "cli_int",
        int_src,
        &["myprog", "--flag"],
        &OracleConfig::default(),
        SyntaxMode::default(),
    )?;
    assert_eq!(rep_int.exit_code, 0);

    let atom_src = "main(args: [Utf8String]) -> #fail = #fail;\n";
    let rep_atom = verify_cli_differential_with_mode(
        "cli_atom",
        atom_src,
        &["myprog"],
        &OracleConfig::default(),
        SyntaxMode::default(),
    )?;
    assert_eq!(rep_atom.exit_code, 1);

    let mut interner = zed_intern::Interner::new();
    let _kargs = build_kernel_main_args(&mut interner, &["a", "b"]);
    let unit_cli = compile_source("cli_jit.zed", int_src, CompileConfig::default())?;
    let jit_out = run_jit_with_cli_args(&unit_cli, &RunConfig::default(), &["prog", "arg1"], None)?;
    assert_eq!(jit_out.exit_code, 0);

    // 0-arg main via run_jit_with_cli_args (hits else branch) + runtime trap in 1-arg main (hits res?).
    let zero_unit = compile_source(
        "cli_zero.zed",
        "main() -> int = 3;\n",
        CompileConfig::default(),
    )?;
    let zero_out = run_jit_with_cli_args(&zero_unit, &RunConfig::default(), &[], None)?;
    assert_eq!(zero_out.exit_code, 0);

    let mut empty_rt = zed_rt::RtContext::new(64);
    let empty_interner = zed_intern::Interner::new();
    let empty_args = alloc_jit_main_args(&mut empty_rt, &empty_interner, &["prog"])?;
    let _ = empty_rt.heap.release(empty_args);

    let unit_src = "main(args: [Utf8String]) -> bool = true;\n";
    let _ = verify_cli_differential_with_mode(
        "cli_unit",
        unit_src,
        &[],
        &OracleConfig::default(),
        SyntaxMode::default(),
    );
    Ok(())
}

#[test]
fn drv_cov_workspace_ext_annotated_decl_and_record_pun_pruning() -> TestRes {
    let dir = unique_tmp_dir("drv_ws_ext")?;
    let app = dir.join("app");
    let lib = dir.join("libzed");
    let lib_core = lib.join("src").join("core");
    fs::create_dir_all(&app)?;
    fs::create_dir_all(&lib_core)?;
    fs::write(app.join("zed.manifest"), "")?;
    fs::write(lib.join("zed.manifest"), "")?;
    fs::write(
        lib_core.join("helper.zed"),
        r#"
struct R { x: int }
@doc("helper fn")
make_rec(x: int) -> R = R(x: x);
@doc("pun fn")
make_pun(x: int) -> { x: int } = { x };
unused_fn() -> int = 99;
"#,
    )?;
    fs::write(
        app.join("main.zed"),
        r#"
import libzed.core.helper;
main() -> int = helper.make_rec(7).x + helper.make_pun(3).x;
"#,
    )?;
    let pkg_cfg = PackageConfig {
        ignore_env_libzed: true,
        ..PackageConfig::default()
    };
    let ws = compile_workspace_file(&app.join("main.zed"), pkg_cfg)?;
    let linked = link_workspace_to_source(ws.workspace.as_ref().ok_or("missing ws")?);
    assert!(!linked.is_empty());
    assert!(ws.compiled.is_some(), "ws diags: {:?}", ws.diagnostics);

    // Also test external libzed grant check (hits expected_dep_display + find_import_span_for_target).
    fs::write(lib.join("zed.manifest"), "grant port fs;\n")?;
    let ws_denied = compile_workspace_file(&app.join("main.zed"), pkg_cfg)?;
    assert!(ws_denied.diagnostics.has_errors());
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}
