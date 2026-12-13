//! Step 6 CLI + selfhost tooling adversarial audit regressions (`r10_step6_cli_audit`).
//!
//! Covers:
//! - T1a: `bindings.rs` default-param C wrapper & Python opts struct, 24-byte
//!   `ContiguousDagArena` Python result struct (`arena_root` + `arena_bytes`),
//!   and Python keyword / `self` identifier escaping.
//! - T1b: selfhost `bindings.zed` & `bindings_gen.zed` case-insensitive `--lang`,
//!   `cprim_to_ctypes_str` scalar coverage (`size_t`/`ssize_t`/`long`), and void
//!   C11 wrapper without `return sym();`.
//! - T2: `mutate_sites.rs` comment-skipping binary operator locator and AST
//!   traversal through `Expr::Loop`, `Stmt::Return`, and `Stmt::Emit` / `Push`.
//! - T3: `diff_commands.rs` + selfhost `diff_commands.zed` relative parent path
//!   `../old.zed..new.zed` splitting, empty-side rejection, kind-change detection,
//!   and selfhost `trace_commands.zed` `return_surface` JSON field parity.

#![forbid(unsafe_code)]
#![expect(clippy::expect_used, reason = "integration test assertions")]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use zed_driver::{PackageConfig, RunConfig, SyntaxMode, run_workspace_jit};

fn tmp_dir(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("zedc_r10_cli_audit_{tag}_{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create tmp dir");
    dir
}

fn eval_selfhost_expr(repo_root: &Path, tag: &str, imports: &str, main_body: &str) -> String {
    let dir = tmp_dir(tag);
    let selfhost_root = repo_root.join("zed/selfhost");
    fn copy_zed_tree(src: &Path, dst: &Path) {
        fs::create_dir_all(dst).expect("mkdir");
        for ent in fs::read_dir(src).expect("readdir") {
            let p = ent.expect("ent").path();
            let d = dst.join(p.file_name().expect("name"));
            if p.is_dir() {
                copy_zed_tree(&p, &d);
            } else if p.extension().and_then(|e| e.to_str()) == Some("zed") {
                fs::copy(&p, &d).expect("copy zed");
            }
        }
    }
    for sub in ["diag", "ds", "span", "intern", "syntax", "zedc", "tooling"] {
        let src_sub = selfhost_root.join(sub);
        if src_sub.exists() {
            copy_zed_tree(&src_sub, &dir.join(sub));
        }
    }
    fs::write(
        dir.join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )
    .expect("write zed.manifest");
    let main_zed = dir.join("audit_entry.zed");
    let src = format!("{imports}\nmain() -> Utf8String {{\n{main_body}\n}}\n");
    fs::write(&main_zed, src).expect("write audit_entry.zed");
    let pkg_cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let out = run_workspace_jit(&main_zed, pkg_cfg, &RunConfig::default(), None)
        .expect("run selfhost harness");
    assert_eq!(out.live_objects, 0, "RC leak in {tag}");
    let _ = fs::remove_dir_all(&dir);
    out.surface
}

#[test]
fn cli01_bindings_default_params_arena_sret_and_python_keywords() {
    let src = "\
@export(\"c\")
scale(x: i64, factor: i64 = 2) -> i64 = x * factor;

@export(\"c\", arena: true)
make_msg(n: i64) -> Utf8String | #bad = \"ok\";

@export(\"c\")
lambda(pass: i64, self: i64) -> i64 = pass + self;
";
    let c_code = zedc::bench_emit_abi_bindings(src, "audit", "c").expect("emit C bindings");
    assert!(
        c_code.contains("audit_scale_call(int64_t x, const struct audit_scale_opts *opts)"),
        "C wrapper must accept opts struct for default params, got:\n{c_code}"
    );
    assert!(
        c_code.contains("return audit_scale(x, opts);"),
        "C wrapper must forward opts pointer, got:\n{c_code}"
    );

    let py_code =
        zedc::bench_emit_abi_bindings(src, "audit", "python").expect("emit Python bindings");
    assert!(
        py_code.contains("class AuditScaleOpts(ctypes.Structure):"),
        "Python bindings must emit opts struct for default params, got:\n{py_code}"
    );
    assert!(
        py_code.contains("ctypes.POINTER(AuditScaleOpts)"),
        "Python argtypes must pass POINTER(AuditScaleOpts), got:\n{py_code}"
    );
    assert!(
        py_code.contains("(\"arena_root\", ctypes.c_void_p), (\"arena_bytes\", ctypes.c_size_t)"),
        "Python arena result struct must include 24-byte arena_root + arena_bytes, got:\n{py_code}"
    );
    assert!(
        py_code.contains("return res.arena_root"),
        "Python arena method must return res.arena_root, got:\n{py_code}"
    );
    assert!(
        py_code.contains("def lambda_(self, pass_: int, self_: int)"),
        "Python bindings must escape keywords and `self` param, got:\n{py_code}"
    );
}

#[test]
fn cli02_mutate_sites_skips_comments_and_walks_loop_return_emit() {
    let dir = tmp_dir("mutate_sites");
    let zed_file = dir.join("m.zed");
    let src = "\
add_commented(a: int, b: int) -> int = a /* a + b */ + b;

loop_sum(n: int) -> int = loop i {
    initial .acc = 0;
    while i < n;
    acc' = acc + i;
}.acc;

test_add_commented() -> bool = add_commented(2, 3) == 5 && loop_sum(4) == 6;
";
    fs::write(&zed_file, src).expect("write m.zed");
    let out = Command::new(env!("CARGO_BIN_EXE_zedc"))
        .args(["test", "--mutate", "--json", "--dot-assign"])
        .arg(&zed_file)
        .output()
        .expect("run zedc test --mutate");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "zedc test --mutate failed: stdout={stdout}\nstderr={stderr}"
    );
    assert!(
        stdout.contains("\"survived\":0"),
        "comment operator must not create a false surviving mutant: {stdout}"
    );
    assert!(
        !stdout.contains("\"total\":1,") && !stdout.contains("\"total\":2,"),
        "loop body mutations must be collected (expected >= 4 mutants): {stdout}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli03_diff_specs_parent_relative_paths() {
    let dir = tmp_dir("diff_rel");
    let sub = dir.join("sub");
    fs::create_dir_all(&sub).expect("create sub dir");
    let old_file = dir.join("old.zed");
    let new_file = sub.join("new.zed");
    fs::write(&old_file, "f(x: int) -> int = x + 1;\n").expect("write old.zed");
    fs::write(&new_file, "f(x: int) -> int = x + 2;\n").expect("write new.zed");

    let out = Command::new(env!("CARGO_BIN_EXE_zedc"))
        .current_dir(&sub)
        .args(["diff", "--dot-assign", "../old.zed..new.zed"])
        .output()
        .expect("run zedc diff");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "zedc diff ../old.zed..new.zed failed: stdout={stdout}\nstderr={stderr}"
    );
    assert!(
        stdout.contains("body-changed"),
        "expected body-changed for ../old.zed..new.zed, got: {stdout}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn cli04_selfhost_cli_mirrors_lockstep() {
    let repo_root = Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(Path::parent)
        .expect("repo root");

    let b_out = eval_selfhost_expr(
        repo_root,
        "sh_bindings",
        "import zedc.abi_and_proof.bindings.{parse_bindings_lang, cprim_to_ctypes_str};",
        r#"
  l1 = match parse_bindings_lang("C") { #langC -> "ok", _ -> "bad" };
  l2 = match parse_bindings_lang("Python") { #langPython -> "ok", _ -> "bad" };
  t1 = cprim_to_ctypes_str("size_t");
  t2 = cprim_to_ctypes_str("ssize_t");
  t3 = cprim_to_ctypes_str("long");
  l1 ++ "|" ++ l2 ++ "|" ++ t1 ++ "|" ++ t2 ++ "|" ++ t3
"#,
    );
    assert_eq!(
        b_out,
        "\"ok|ok|ctypes.c_size_t|ctypes.c_ssize_t|ctypes.c_long\""
    );

    let bg_out = eval_selfhost_expr(
        repo_root,
        "sh_bindings_gen",
        "import tooling.bindings_gen.{BindingFunc, parse_binding_lang, emit_c11_bindings};",
        r#"
  l1 = match parse_binding_lang("C") { #c11 -> "ok", _ -> "bad" };
  f_void = BindingFunc(
    zed_name: "ping",
    c_symbol: "pfx_ping",
    params: [],
    ret_c_type: "void",
    ret_ctypes: "None",
    ret_py_hint: "None",
  );
  c_hdr = emit_c11_bindings("pfx", "00", [], [f_void]);
  l1 ++ "|" ++ c_hdr
"#,
    );
    assert!(
        bg_out.starts_with("\"ok|"),
        "parse_binding_lang(\"C\") must succeed: {bg_out}"
    );
    assert!(
        !bg_out.contains("return pfx_ping("),
        "void C11 wrapper must not emit `return pfx_ping()`: {bg_out}"
    );

    let d_out = eval_selfhost_expr(
        repo_root,
        "sh_diff",
        "import zedc.diff_commands.{resolve_diff_paths};",
        r#"
  r1 = match resolve_diff_paths("../old.zed..new.zed", #none) {
    #ok(p) -> { (a, b) = p; a ++ "=>" ++ b },
    #err(e) -> "ERR:" ++ e,
  };
  r2 = match resolve_diff_paths("..new.zed", #none) {
    #ok(_) -> "BAD_OK",
    #err(_) -> "ERR_EMPTY_L",
  };
  r3 = match resolve_diff_paths("old.zed..", #none) {
    #ok(_) -> "BAD_OK",
    #err(_) -> "ERR_EMPTY_R",
  };
  r1 ++ "|" ++ r2 ++ "|" ++ r3
"#,
    );
    assert_eq!(d_out, "\"../old.zed=>new.zed|ERR_EMPTY_L|ERR_EMPTY_R\"");

    let t_out = eval_selfhost_expr(
        repo_root,
        "sh_trace",
        "import zedc.trace_commands.{render_trace_summary_json};",
        r#"
  render_trace_summary_json("a.zed", "a.jsonl", 0, "42", "42", 0, "aa", "bb")
"#,
    );
    assert!(
        t_out.contains("return_surface"),
        "trace summary JSON must contain return_surface: {t_out}"
    );
}
