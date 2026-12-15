//! Pre-`v0.0.1` adversarial regression & fail-closed negative-control audit for:
//! 1. Pure-Zed `zedc` CLI (`zed/selfhost/zedc/{zedc_lib,zedc_lib_parse}.zed`): `--flag=value`,
//!    post-subcommand global flags (`build`/`run`), `parse_simple_cmd` fail-closed guards, and
//!    `validate_cli_target_routing` for `build`.
//! 2. Real compiled Pure-Zed `stage1` binary (`zed/selfhost/stage1_driver/{main,cli_post_retire}.zed`):
//!    `--flag=value`, `run --opt/--target`, `build --backend`, and `build --wasi/--standalone` target gating.
//! 3. Pure-Zed `wasm32_wasi_link.zed`: empty WASI import symbol fail-closed `#invalidImport` rejection.
//! 4. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`).

#![forbid(unsafe_code)]

#[expect(
    dead_code,
    reason = "shared stage1 harness exposes helpers for sibling suites"
)]
#[path = "common/real_stage1.rs"]
mod real_stage1;

#[expect(
    dead_code,
    reason = "shared zedc selfhost JIT harness exposes helpers for sibling suites"
)]
#[path = "r8_selfhost_port_zedc/helpers.rs"]
mod zedc_helpers;

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use real_stage1::{Stage1Config, TempDirGuard, ensure_native_stage1_exe};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    compile_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

type TestRes = Result<(), Box<dyn Error>>;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .map(Path::to_path_buf)
        .unwrap_or_else(|| PathBuf::from("."))
}

fn eval_linked_zed_main(tag: &str, src: &str) -> Result<i64, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Fast,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    let val = out.as_int().ok_or("expected int return")?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] heap leak detected");
    Ok(val)
}

fn run_linked_workspace_with_main(
    tag: &str,
    entry: &Path,
    extra_main: &str,
) -> Result<i64, Box<dyn Error>> {
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(entry, &cfg)?;
    assert!(
        !ws.has_errors(),
        "[{tag}] {}",
        render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain)
    );
    let linked = link_workspace_to_source(&ws);
    let full = format!("{linked}\n\n{extra_main}\n");
    eval_linked_zed_main(tag, &full)
}

/// Verifies `zed/selfhost/zedc/{zedc_lib,zedc_lib_parse}.zed` `--flag=value`, global flag propagation,
/// `parse_simple_cmd` fail-closed guards, and `validate_cli_target_routing` for `build`.
#[test]
fn t01_selfhost_zedc_cli_flag_eq_global_routing_and_simple_cmd_negatives() -> TestRes {
    let glue = zedc_helpers::wrap_glue(
        "import zedc.zedc_lib.{validate_cli_target_routing};
         import zedc.zedc_lib_parse.{parse_cli_args};
",
        r#"
cli_ok(argv: [Utf8String]) -> bool = match parse_cli_args(argv) {
  #err(_) -> false,
  #ok(cli) -> match validate_cli_target_routing(cli) {
    #ok -> true,
    #err(_) -> false,
  },
};
probe_all() -> int {
  p1 = cli_ok(["zedc", "build", "--target=x86_64-linux", "--backend=pure-zed", "app.zed"]);
  p2 = cli_ok(["zedc", "build", "--target=wasm32-wasip1", "--wasi", "app.zed"]);
  p3 = cli_ok(["zedc", "run", "--target=wasm32-wasip1", "--wasi", "app.zed", "--", "--target", "x"]);
  p4 = cli_ok(["zedc", "targets", "--check", "cpu", "--backend", "cranelift"]);
  p5 = cli_ok(["zedc", "fmt", "--check", "--dot-assign", "app.zed"]);
  p6 = cli_ok(["zedc", "pin", "--repin", "zed.pins"]);
  p7 = cli_ok(["zedc", "replay", "--stack-limit=4096", "app.zed", "run.log"]);

  n1 = !cli_ok(["zedc", "fmt", "--bogus", "app.zed"]);
  n2 = !cli_ok(["zedc", "pin", "--bogus", "app.zed"]);
  n3 = !cli_ok(["zedc", "replay", "--bogus", "app.zed", "run.log"]);
  n4 = !cli_ok(["zedc", "fmt", "--repin", "app.zed"]);
  n5 = !cli_ok(["zedc", "fmt", "a.zed", "b.zed"]);
  n6 = !cli_ok(["zedc", "pin", "a.zed", "b.zed"]);
  n7 = !cli_ok(["zedc", "replay", "a.zed", "b.zed", "c.zed"]);
  n8 = !cli_ok(["zedc", "build", "--target", "x86_64-linux", "--wasi", "app.zed"]);
  n9 = !cli_ok(["zedc", "build", "--target", "bogus-triple", "app.zed"]);
  n10 = !cli_ok(["zedc", "build", "--target=x86_64-linux", "--backend=bogus", "app.zed"]);

  if p1 && p2 && p3 && p4 && p5 && p6 && p7
    && n1 && n2 && n3 && n4 && n5 && n6 && n7 && n8 && n9 && n10 then 1 else 0
}
"#,
    );
    let jit = zedc_helpers::Oracle::compile("zedc_cli_audit", &glue, &["probe_all"])?;
    assert_eq!(jit.call_int("probe_all", &[])?, 1);
    Ok(())
}

/// Verifies the real compiled native Pure-Zed `stage1` binary on `--flag=value`, `run --opt/--target`,
/// `build --backend`, and `build --wasi/--standalone` target gating.
#[test]
fn t02_real_stage1_binary_flag_eq_and_fail_closed_validation() -> TestRes {
    let stage1 = ensure_native_stage1_exe(Stage1Config::ReleaseLld)?;
    let tmp = TempDirGuard::new("stage1_cli_audit")?;
    let app = tmp.path().join("app.zed");
    fs::write(&app, "main() -> int = 42;\n")?;
    let app_s = app.to_str().ok_or("utf8")?;
    let out_o = tmp.path().join("app.o");
    let out_o_s = out_o.to_str().ok_or("utf8")?;

    let b_ok = Command::new(&stage1.path)
        .args([
            "build",
            "--backend=pure-zed",
            "--target=x86_64-linux",
            "--opt=release",
            "--dot-assign",
            app_s,
            "-o",
            out_o_s,
        ])
        .output()?;
    assert!(
        b_ok.status.success(),
        "stage1 build --backend=pure-zed failed: {}",
        String::from_utf8_lossy(&b_ok.stderr)
    );

    let c_ok = Command::new(&stage1.path)
        .args(["check", "--format=json", "--dot-assign", app_s])
        .output()?;
    assert!(
        c_ok.status.success() && String::from_utf8_lossy(&c_ok.stdout).contains("\"ok\":true"),
        "stage1 check --format=json failed: {}",
        String::from_utf8_lossy(&c_ok.stderr)
    );

    let r_ok = Command::new(&stage1.path)
        .args(["run", "--opt=release", "--target=x86_64-linux", app_s])
        .output()?;
    assert!(
        r_ok.status.success() && String::from_utf8_lossy(&r_ok.stdout).contains("42"),
        "stage1 run --opt=release failed: {}",
        String::from_utf8_lossy(&r_ok.stderr)
    );

    let bad_cases: &[(&[&str], &str)] = &[
        (
            &["run", "--opt", "bogus", app_s],
            "invalid optimization tier",
        ),
        (
            &["run", "--target", "bogus-triple", app_s],
            "unsupported target triple",
        ),
        (&["build", "--backend", "bogus", app_s], "unknown backend"),
        (&["build", "--backend=bogus", app_s], "unknown backend"),
        (&["build", "--wasi", app_s], "Wasm host options"),
        (
            &["build", "--target", "x86_64-linux", "--wasi", app_s],
            "Wasm host options",
        ),
        (
            &["build", "--target", "x86_64-linux", "--standalone", app_s],
            "Wasm host options",
        ),
    ];
    for (args, expected) in bad_cases {
        let out = Command::new(&stage1.path).args(*args).output()?;
        let err = String::from_utf8_lossy(&out.stderr);
        assert_eq!(
            out.status.code(),
            Some(2),
            "expected exit 2 for {args:?}, got {:?} (stderr={err:?})",
            out.status.code()
        );
        assert!(
            err.contains(expected),
            "expected stderr containing {expected:?} for {args:?}, got {err:?}"
        );
    }
    Ok(())
}

/// Verifies `zed/backend/link/wasm32_wasi_link.zed` rejects empty WASI import names with `#linkError`
/// while accepting valid non-empty WASI imports.
#[test]
fn t03_wasm32_wasi_linker_rejects_empty_import_name() -> TestRes {
    let link_dir = repo_root().join("zed/backend/link");
    let tmp = TempDirGuard::new("wasi_imp_neg")?;
    for entry in fs::read_dir(&link_dir)? {
        let p = entry?.path();
        if p.is_file()
            && let Some(name) = p.file_name()
        {
            fs::copy(&p, tmp.path().join(name))?;
        }
    }
    let drv = tmp.path().join("wasi_audit_drv.zed");
    fs::write(
        &drv,
        r#"import unit_image.{
  LIB_WASI, R_WASM_FUNC_IDX, SEC_TEXT, TGT_IMPORT, UnitImage, ui_add_atom, ui_add_import,
  ui_add_reloc, ui_set_entry, unit_image_new,
};
import wasm32_wasi_link.{wasm32_wasi_link};

mk_wasi_img(imp_nm: Utf8String) -> UnitImage {
  u0 = ui_add_atom(unit_image_new(#wasm32), "_start", SEC_TEXT, [16, 0, 0, 0, 0, 11], 4, 0);
  u1 = ui_add_import(u0, LIB_WASI, imp_nm, 0);
  ui_set_entry(ui_add_reloc(u1, 0, 1, R_WASM_FUNC_IDX, 0, TGT_IMPORT, 0), 0)
}

main() -> int {
  ok_res = match wasm32_wasi_link(mk_wasi_img("proc_exit")) {
    #linkError -> false,
    bs -> bs.len > 8,
  };
  bad_res = match wasm32_wasi_link(mk_wasi_img("")) {
    #linkError -> true,
    _ -> false,
  };
  if ok_res && bad_res then 1 else 0
}
"#,
    )?;
    assert_eq!(run_linked_workspace_with_main("wasi_imp_neg", &drv, "")?, 1);
    Ok(())
}

/// 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`).
#[test]
fn t04_four_way_differential_parity_and_sub1mb_stripped_aot() -> TestRes {
    let src = "is_eq_flag(tok: Utf8String) -> bool {\n\
      bs = tok.bytes();\n\
      if bs.len < 4 { false } else {\n\
        b0 = bs[0] else #outOfBounds -> 0;\n\
        b1 = bs[1] else #outOfBounds -> 0;\n\
        b0 == 45 && b1 == 45 && loop i {\n\
          initial .found = false;\n\
          while i < bs.len && !found;\n\
          if i >= 3 && (bs[i] else #outOfBounds -> 0) == 61 { found' = true; };\n\
        }.found\n\
      }\n\
    }\n\
    main() -> int {\n\
      a = if is_eq_flag(\"--backend=pure-zed\") then 10 else 0;\n\
      b = if is_eq_flag(\"--target=wasm32-wasip1\") then 20 else 0;\n\
      c = if !is_eq_flag(\"--strip\") then 12 else 0;\n\
      a + b + c\n\
    }\n";
    let cfg = OracleConfig {
        strip_aot: true,
        ..OracleConfig::default()
    };
    let rep = verify_differential_with_mode("stage1_cli_4way", src, &cfg, DotAssign)?;
    assert_eq!(rep.kernel_canonical, "int:42");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF exceeded 1 MB: {} bytes",
        rep.aot_size_bytes
    );
    Ok(())
}
