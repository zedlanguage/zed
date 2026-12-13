//! End-to-end subprocess CLI integration tests for all six Gardel Tier-A
//! developer and agent tooling commands (`diff --compat`, `test --mutate
//! --max-mutants`, `trace` & `replay --check`, `abi bindings --lang c|python`,
//! `query`/`inspect --relevant-laws`, `doc` Trust-Boundary Box, and
//! `test --black-box`).

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::atomic::{AtomicU64, Ordering};

use anyhow::{Result, ensure};
use serde_json::Value;

static SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self> {
        let dir = std::env::temp_dir().join(format!(
            "zedc-r10-gardel-cli-{tag}-{}-{}",
            std::process::id(),
            SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }

    fn write(&self, name: &str, body: &str) -> Result<PathBuf> {
        let p = self.0.join(name);
        if let Some(par) = p.parent() {
            fs::create_dir_all(par)?;
        }
        fs::write(&p, body)?;
        Ok(p)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn run_raw(dir: &Path, args: &[&str]) -> Result<Output> {
    Ok(Command::new(env!("CARGO_BIN_EXE_zedc"))
        .current_dir(dir)
        .args(args)
        .output()?)
}

fn run_ok(dir: &Path, args: &[&str]) -> Result<String> {
    let out = run_raw(dir, args)?;
    let stdout = String::from_utf8(out.stdout)?;
    let stderr = String::from_utf8(out.stderr)?;
    ensure!(
        out.status.success(),
        "zedc {args:?} failed ({}):\nstdout: {stdout}\nstderr: {stderr}",
        out.status
    );
    Ok(stdout)
}

#[test]
fn cli_diff_compat_json_and_nonzero_exit_on_breaking() -> Result<()> {
    let dir = TempDir::new("diff_compat")?;
    dir.write(
        "old.zed",
        "api(x: int[0..=10]) -> int[0..=100] | #err = x;\n",
    )?;
    dir.write(
        "compat.zed",
        "api(x: int[0..=50]) -> int[0..=50] = x;\nextra(y: int) -> int = y;\n",
    )?;
    dir.write(
        "breaking.zed",
        "api(x: int[0..=5]) -> int[0..=200] | #err | #boom = x;\n",
    )?;

    let ok_json: Value = serde_json::from_str(&run_ok(
        &dir.0,
        &["diff", "--compat", "--json", "old.zed", "compat.zed"],
    )?)?;
    assert_eq!(ok_json["schema"], "zedc.diff.compat.v1");
    assert_eq!(ok_json["compatible"], true);
    assert_eq!(ok_json["breaking_count"], 0);

    let brk = run_raw(
        &dir.0,
        &["diff", "--compat", "--json", "old.zed", "breaking.zed"],
    )?;
    assert!(
        !brk.status.success(),
        "breaking compat diff must exit non-zero"
    );
    let brk_json: Value = serde_json::from_str(&String::from_utf8(brk.stderr)?)?;
    assert_eq!(brk_json["schema"], "zedc.diff.compat.v1");
    assert_eq!(brk_json["compatible"], false);
    assert!(brk_json["breaking_count"].as_u64().unwrap_or(0) >= 3);
    Ok(())
}

#[test]
fn cli_test_mutate_operators_compile_rejected_and_max_mutants() -> Result<()> {
    let dir = TempDir::new("mutate")?;
    let src = r#"
calc(a: int[1..=10], flag: bool) -> int {
  base = a * 2 + 1;
  if !flag then base else 0
} test {
  (3, false) -> 7,
  (3, true) -> 0
}
nonneg(x: int[0..=5]) -> int[0..] = x + 1 test { 0 -> 1 }
"#;
    dir.write("mut.zed", src)?;

    let full: Value = serde_json::from_str(&run_ok(
        &dir.0,
        &["test", "mut.zed", "--mutate", "--json", "--no-cache"],
    )?)?;
    assert_eq!(full["schema"], "zedc.mutate.v1");
    assert!(full["total"].as_u64().unwrap_or(0) >= 6, "{full}");
    assert!(full["killed"].as_u64().unwrap_or(0) >= 4, "{full}");
    assert!(
        full["compile_rejected"].as_u64().unwrap_or(0) >= 1,
        "{full}"
    );
    assert!(full["mutation_score"].as_f64().is_some());
    assert!(full["effective_catch_rate"].as_f64().is_some());

    let capped: Value = serde_json::from_str(&run_ok(
        &dir.0,
        &[
            "test",
            "mut.zed",
            "--mutate",
            "--max-mutants",
            "2",
            "--json",
            "--no-cache",
        ],
    )?)?;
    assert_eq!(capped["total"], 2);
    assert_eq!(capped["truncated"], true);
    assert!(capped["discovered_total"].as_u64().unwrap_or(0) > 2);
    Ok(())
}

#[test]
fn cli_trace_and_replay_check_positive_and_divergence() -> Result<()> {
    let dir = TempDir::new("trace_replay")?;
    dir.write(
        "prog.zed",
        "main(m: MainArgs) -> int { m.stdout <- \"hello-trace\"; 42 }\n",
    )?;
    let trace_sum: Value = serde_json::from_str(&run_ok(
        &dir.0,
        &[
            "trace",
            "prog.zed",
            "--mock-ports",
            "--out",
            "run.jsonl",
            "--json",
        ],
    )?)?;
    assert_eq!(trace_sum["schema"], "zedc.trace_summary.v1");
    assert_eq!(trace_sum["live_objects"], 0);
    assert_eq!(trace_sum["event_count"], 1);

    let chk_ok: Value = serde_json::from_str(&run_ok(
        &dir.0,
        &["replay", "--check", "run.jsonl", "prog.zed", "--json"],
    )?)?;
    assert_eq!(chk_ok["schema"], "zedc.replay_check.v1");
    assert_eq!(chk_ok["matched"], true);
    assert_eq!(chk_ok["live_objects"], 0);
    assert_eq!(chk_ok["events_verified"], 1);

    // Divergent program fails closed with structured JSON diff and non-zero exit.
    dir.write(
        "prog_div.zed",
        "main(m: MainArgs) -> int { m.stdout <- \"DIFFERENT\"; 99 }\n",
    )?;
    let div_out = run_raw(
        &dir.0,
        &["replay", "--check", "run.jsonl", "prog_div.zed", "--json"],
    )?;
    assert!(
        !div_out.status.success(),
        "diverged replay must exit non-zero"
    );
    let div_json: Value = serde_json::from_str(&String::from_utf8(div_out.stderr)?)?;
    assert_eq!(div_json["matched"], false);
    assert!(
        div_json["divergences"]
            .as_array()
            .is_some_and(|a| !a.is_empty())
    );
    Ok(())
}

#[test]
fn cli_abi_bindings_c_and_python_relevant_laws_doc_trust_box_and_black_box() -> Result<()> {
    let dir = TempDir::new("all_others")?;
    dir.write(
        "lib.zed",
        r#"//! Sample exported library.
struct Pt { x: i64, y: i64 }

/// Adds two signed 32-bit integers into an overflow-free 64-bit integer.
@export("c")
add2(a: i32, b: i32) -> i64 = a + b;

/// Constant-time range mixer.
@cryptosafe
ct_add(a: int[0..=50], b: int[0..=50]) -> int[0..=100] = a + b;
"#,
    )?;

    // 1. abi bindings --lang c & --lang python
    let c_out = run_ok(&dir.0, &["abi", "bindings", "lib.zed", "--lang", "c"])?;
    assert!(c_out.contains("static_assert"));
    assert!(c_out.contains("lib_add2_call"));
    let py_out = run_ok(&dir.0, &["abi", "bindings", "lib.zed", "--lang", "python"])?;
    assert!(py_out.contains("import ctypes"));
    assert!(py_out.contains("def add2("));
    let bad_lang = run_raw(&dir.0, &["abi", "bindings", "lib.zed", "--lang", "cobol"])?;
    assert!(!bad_lang.status.success());

    // 2. query --relevant-laws AND inspect --relevant-laws
    let q_laws: Value = serde_json::from_str(&run_ok(
        &dir.0,
        &["query", "lib.zed", "--relevant-laws", "ct_add", "--json"],
    )?)?;
    assert_eq!(q_laws["schema"], "zedc.relevant_laws.v1");
    assert!(q_laws["law_count"].as_u64().unwrap_or(0) >= 4);
    let i_laws: Value = serde_json::from_str(&run_ok(
        &dir.0,
        &["inspect", "lib.zed", "--relevant-laws", "ct_add", "--json"],
    )?)?;
    assert_eq!(q_laws["laws"], i_laws["laws"]);

    // 3. doc Trust-Boundary Box (Markdown, HTML, JSON)
    let md_out = run_ok(&dir.0, &["doc", "lib.zed", "--markdown"])?;
    assert!(md_out.contains("> **Trust-Boundary Summary (module)**"));
    assert!(md_out.contains("> **Trust-Boundary Summary (ct_add)**"));
    let doc_json: Value = serde_json::from_str(&run_ok(&dir.0, &["doc", "lib.zed", "--json"])?)?;
    assert!(doc_json["items"][0]["trust_boundary"].is_object());
    let _ = run_ok(&dir.0, &["doc", "lib.zed", "--out", "docs_html"])?;
    let html = fs::read_to_string(dir.0.join("docs_html/modules/root/lib.html"))?;
    assert!(html.contains("class=\"trust-boundary-box\""));

    // 4. test --black-box (clean passes; private local access fails with E_BLACK_BOX_PRIVATE_ACCESS)
    dir.write(
        "bb_ok.zed",
        "local priv(x: int) -> int = x * 2;\npub_fn(x: int) -> int = priv(x) + 1 test { 3 -> 7 }\ntest_pub() -> bool = pub_fn(3) == 7;\n",
    )?;
    let bb_ok = run_ok(&dir.0, &["test", "bb_ok.zed", "--black-box", "--no-cache"])?;
    assert!(bb_ok.contains("2 passed"));

    dir.write(
        "bb_bad.zed",
        "local priv(x: int) -> int = x * 2;\npub_fn(x: int) -> int = priv(x) + 1;\ntest_leak() -> bool = priv(3) == 6;\n",
    )?;
    let bb_bad = run_raw(
        &dir.0,
        &["test", "bb_bad.zed", "--black-box", "--json", "--no-cache"],
    )?;
    assert!(
        !bb_bad.status.success(),
        "black-box violation must exit non-zero"
    );
    let bb_err: Value = serde_json::from_str(&String::from_utf8(bb_bad.stderr)?)?;
    assert_eq!(bb_err["schema"], "zedc.test.black_box.v1");
    assert_eq!(bb_err["passed"], false);
    assert_eq!(
        bb_err["violations"][0]["code"],
        "E_BLACK_BOX_PRIVATE_ACCESS"
    );
    Ok(())
}
