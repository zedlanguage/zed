//! End-to-end CLI verification suite for the version-pinned agent-review and
//! verification-hardening `zedc` surface (`R9-04c`, `R9-02c`):
//! `skill`, `explain`, `spec`, `context`, `diff` (`capability_escalation` +
//! `--dry-run`), `check-exe`, and `test --distrust/--hostile/--fault-all`.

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
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zedc_r9_agent_review_{tag}_{}_{seq}",
            std::process::id()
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
fn skill_and_explain_commands_match_embedded_prompt_and_full_catalog() -> TestRes {
    let bin = zedc_bin();

    // 1. `zedc skill` summary (plain & JSON) and `--full` (exact embedded prompt, zero drift).
    let sk_sum = Command::new(bin).args(["skill"]).output()?;
    assert!(sk_sum.status.success());
    let sum_txt = String::from_utf8_lossy(&sk_sum.stdout);
    assert!(sum_txt.contains("zedc skill v") && sum_txt.contains("zedc skill --full"));

    let sk_sum_json = Command::new(bin).args(["skill", "--json"]).output()?;
    assert!(sk_sum_json.status.success());
    let sj: serde_json::Value = serde_json::from_slice(&sk_sum_json.stdout)?;
    assert_eq!(sj["schema"], "zedc.skill.v1");
    assert_eq!(sj["full"], false);
    assert!(sj["sections"].as_array().is_some_and(|a| !a.is_empty()));

    let sk_full = Command::new(bin).args(["skill", "--full"]).output()?;
    assert!(sk_full.status.success());
    let expected_prompt = include_str!("../../../design/ZED_AUTHORING_PROMPT.md");
    assert_eq!(
        String::from_utf8_lossy(&sk_full.stdout).trim_end_matches('\n'),
        expected_prompt.trim_end_matches('\n')
    );

    let sk_full_json = Command::new(bin)
        .args(["skill", "--full", "--json"])
        .output()?;
    assert!(sk_full_json.status.success());
    let sfj: serde_json::Value = serde_json::from_slice(&sk_full_json.stdout)?;
    assert_eq!(sfj["full"], true);
    assert!(
        sfj["content"]
            .as_str()
            .is_some_and(|s| s.contains("Zed Authoring Prompt"))
    );

    // 2. `zedc explain` over newly cataloged E_*/W_*/R_* codes + full list + fail-closed unknown.
    for code in [
        "E_UNHANDLED_FAILURE",
        "E_AD_IMPURE_CALLEE",
        "E_CAPABILITY_ESCALATION",
        "E_REPLAY_CHAIN_TAMPERED",
        "R_OPT_REUSE",
        "W_DEPRECATED",
    ] {
        let out = Command::new(bin)
            .args(["explain", code, "--json"])
            .output()?;
        assert!(out.status.success(), "explain failed for {code}");
        let v: serde_json::Value = serde_json::from_slice(&out.stdout)?;
        assert_eq!(v["code"], code);
        assert!(v["repair_hint"].as_str().is_some_and(|s| !s.is_empty()));
        assert!(
            v["spec_ref"]
                .as_str()
                .is_some_and(|s| s.starts_with("design/"))
        );
    }

    let list_json = Command::new(bin)
        .args(["explain", "list", "--json"])
        .output()?;
    assert!(list_json.status.success());
    let arr: serde_json::Value = serde_json::from_slice(&list_json.stdout)?;
    assert!(arr.as_array().is_some_and(|a| a.len() >= 370));

    let bad = Command::new(bin)
        .args(["explain", "E_NONEXISTENT_SENTINEL", "--json"])
        .output()?;
    assert!(!bad.status.success());
    assert!(String::from_utf8_lossy(&bad.stderr).contains("E_NONEXISTENT_SENTINEL"));
    Ok(())
}

#[test]
fn spec_and_context_extract_signatures_effects_contracts_and_respect_budget() -> TestRes {
    let bin = zedc_bin();
    let tmp = TempDir::new("spec_ctx")?;
    let file = tmp.0.join("service.zed");
    let src = "\
struct Boxed { val: int }

@ensure(x >= 0)
@preallocated
leaf(x: int[0..=100]) -> int = x + 1;

@fuel(16)
mid(x: int[0..=50]) -> int | #fuelExhausted = leaf(x) + leaf(x + 1);

Boxed.bump(d: int) -> int = this.val + d;

log_emit(m) {
  m.stdout <- \"ok\\n\";
}

main(m) {
  v = mid(5) else #fuelExhausted -> 0;
  _ = v;
  log_emit(m);
}
";
    fs::write(&file, src)?;

    // `zedc spec` in DotAssign mode (JSON & plain).
    let sp_json = Command::new(bin)
        .args(["spec"])
        .arg(&file)
        .args(["--dot-assign", "--json"])
        .output()?;
    assert!(
        sp_json.status.success(),
        "spec failed: {}",
        String::from_utf8_lossy(&sp_json.stderr)
    );
    let sv: serde_json::Value = serde_json::from_slice(&sp_json.stdout)?;
    assert_eq!(sv["schema"], "zedc.spec.v1");
    let funcs = sv["functions"]
        .as_array()
        .ok_or("missing functions array")?;
    let leaf = funcs
        .iter()
        .find(|f| f["name"] == "leaf")
        .ok_or("missing leaf")?;
    let leaf_contracts = leaf["contracts"].to_string();
    assert!(leaf_contracts.contains("@ensure"));
    assert!(leaf_contracts.contains("@preallocated"));

    let mid = funcs
        .iter()
        .find(|f| f["name"] == "mid")
        .ok_or("missing mid")?;
    assert!(mid["contracts"].to_string().contains("@fuel(16)"));
    assert!(funcs.iter().any(|f| f["name"] == "Boxed.bump"));
    assert!(sv["effects"].to_string().contains("writesExternal"));
    assert!(sv["capabilities"].to_string().contains("stdout"));

    let sp_plain = Command::new(bin)
        .args(["spec"])
        .arg(&file)
        .arg("--dot-assign")
        .output()?;
    assert!(sp_plain.status.success());
    let sp_txt = String::from_utf8_lossy(&sp_plain.stdout);
    assert!(sp_txt.contains("leaf") && sp_txt.contains("contracts=["));

    // `zedc context`: tight budget truncates deterministically within budget; wide budget admits all.
    let ctx_tight = Command::new(bin)
        .args(["context"])
        .arg(&file)
        .args(["--budget", "25", "--dot-assign", "--json"])
        .output()?;
    assert!(ctx_tight.status.success());
    let ct: serde_json::Value = serde_json::from_slice(&ctx_tight.stdout)?;
    assert_eq!(ct["schema"], "zedc.context.v1");
    assert_eq!(ct["entry"], "main");
    assert_eq!(ct["truncated"], true);
    assert!(ct["tokens_used"].as_u64().unwrap_or(999) <= 25);
    assert!(ct["omitted_count"].as_u64().unwrap_or(0) >= 1);

    let ctx_wide = Command::new(bin)
        .args(["context"])
        .arg(&file)
        .args(["--budget", "2000", "--dot-assign", "--json"])
        .output()?;
    assert!(ctx_wide.status.success());
    let cw: serde_json::Value = serde_json::from_slice(&ctx_wide.stdout)?;
    assert_eq!(cw["truncated"], false);
    let items = cw["items"].as_array().ok_or("missing items")?;
    assert_eq!(items[0]["name"], "main");
    assert_eq!(items[0]["depth"], 0);
    assert!(
        items
            .iter()
            .any(|it| it["name"] == "leaf" && it["depth"] == 2)
    );

    let ctx_plain = Command::new(bin)
        .args(["context"])
        .arg(&file)
        .args(["--budget", "2000", "--entry", "mid", "--dot-assign"])
        .output()?;
    assert!(ctx_plain.status.success());
    assert!(String::from_utf8_lossy(&ctx_plain.stdout).contains("entry=mid"));

    // Empty file and bad source fail-closed checks.
    let empty_f = tmp.0.join("empty.zed");
    fs::write(&empty_f, "type Alias = int;\n")?;
    let ctx_empty = Command::new(bin)
        .args(["context"])
        .arg(&empty_f)
        .args(["--budget", "64", "--json"])
        .output()?;
    assert!(ctx_empty.status.success());
    let ce: serde_json::Value = serde_json::from_slice(&ctx_empty.stdout)?;
    assert_eq!(ce["included_count"], 0);

    let bad_f = tmp.0.join("bad.zed");
    fs::write(&bad_f, "f(x: int) -> int = \"not_int\";\n")?;
    let sp_bad = Command::new(bin).args(["spec"]).arg(&bad_f).output()?;
    assert!(!sp_bad.status.success());
    Ok(())
}

#[test]
fn diff_detects_capability_escalation_and_previews_dry_run_effect_plan() -> TestRes {
    let bin = zedc_bin();
    let tmp = TempDir::new("diff_esc")?;
    let pure_v1 = tmp.0.join("v1.zed");
    let pure_v2 = tmp.0.join("v2_pure.zed");
    let io_v2 = tmp.0.join("v2_io.zed");

    fs::write(
        &pure_v1,
        "compute(x: int) -> int = x + 1;\nmain() -> int = compute(10);\n",
    )?;
    fs::write(
        &pure_v2,
        "compute(x: int) -> int = x + 2;\nmain() -> int = compute(10);\n",
    )?;
    fs::write(
        &io_v2,
        "compute(x: int) -> int = x + 1;\nmain(m) {\n  m.stdout <- \"escalated\\n\";\n}\n",
    )?;

    // Negative escalation control: pure -> pure has `capability_escalation == false`.
    let no_esc = Command::new(bin)
        .args(["diff"])
        .arg(&pure_v1)
        .arg(&pure_v2)
        .args(["--dot-assign", "--json"])
        .output()?;
    assert!(no_esc.status.success());
    let nev: serde_json::Value = serde_json::from_slice(&no_esc.stdout)?;
    assert_eq!(nev["schema"], "zedc.diff.v1");
    assert_eq!(nev["capability_escalation"], false);

    // Positive escalation control: pure -> stdout write has `capability_escalation == true` + dry-run plan.
    let esc = Command::new(bin)
        .args(["diff"])
        .arg(&pure_v1)
        .arg(&io_v2)
        .args(["--dot-assign", "--dry-run", "--json"])
        .output()?;
    assert!(esc.status.success());
    let ev: serde_json::Value = serde_json::from_slice(&esc.stdout)?;
    assert_eq!(ev["capability_escalation"], true);
    assert_eq!(ev["dry_run"], true);
    assert!(
        ev["widened_capabilities"]
            .as_array()
            .is_some_and(|a| !a.is_empty())
    );
    assert!(ev["widened_effects"].to_string().contains("writesExternal"));
    assert!(ev["effect_plan"].as_array().is_some_and(|a| !a.is_empty()));

    // Narrowing control: io -> pure has `capability_escalation == false` and non-empty narrowed_capabilities.
    let narrow = Command::new(bin)
        .args(["diff"])
        .arg(&io_v2)
        .arg(&pure_v1)
        .args(["--dot-assign", "--json"])
        .output()?;
    assert!(narrow.status.success());
    let nv: serde_json::Value = serde_json::from_slice(&narrow.stdout)?;
    assert_eq!(nv["capability_escalation"], false);
    assert!(
        nv["narrowed_capabilities"]
            .as_array()
            .is_some_and(|a| !a.is_empty())
    );

    // Plain output with `--dry-run`.
    let esc_plain = Command::new(bin)
        .args(["diff"])
        .arg(&pure_v1)
        .arg(&io_v2)
        .args(["--dot-assign", "--dry-run"])
        .output()?;
    assert!(esc_plain.status.success());
    let ep = String::from_utf8_lossy(&esc_plain.stdout);
    assert!(ep.contains("capability_escalation=true") && ep.contains("dry-run effect plan:"));

    // Additional `diff` surface: `old..new` syntax, 0-change plain, `--impact` plain, added/type decls, parse error.
    let range_arg = format!("{}..{}", pure_v1.display(), pure_v1.display());
    let zero_plain = Command::new(bin)
        .args(["diff", &range_arg, "--dot-assign"])
        .output()?;
    assert!(zero_plain.status.success());
    assert!(String::from_utf8_lossy(&zero_plain.stdout).contains("0 semantic changes"));

    let v3_added = tmp.0.join("v3_added.zed");
    fs::write(
        &v3_added,
        "type Alias = int;\nstruct Pt { x: int }\ncompute(x: int) -> int = x + 1;\nextra(y: int) -> int = y * 2;\nmain() -> int = compute(10);\n",
    )?;
    let impact_plain = Command::new(bin)
        .args(["diff"])
        .arg(&pure_v1)
        .arg(&v3_added)
        .args(["--dot-assign", "--impact"])
        .output()?;
    assert!(impact_plain.status.success());
    let ip = String::from_utf8_lossy(&impact_plain.stdout);
    assert!(ip.contains("[added]") && ip.contains("safety="));

    let bad_src = tmp.0.join("bad_diff.zed");
    fs::write(&bad_src, "broken( -> ???\n")?;
    let bad_diff = Command::new(bin)
        .args(["diff"])
        .arg(&pure_v1)
        .arg(&bad_src)
        .args(["--dot-assign"])
        .output()?;
    assert!(!bad_diff.status.success());
    let bad_arg = Command::new(bin)
        .args(["diff", "missing_second"])
        .output()?;
    assert!(!bad_arg.status.success());
    Ok(())
}

#[test]
fn check_exe_verifies_standalone_aot_elf_and_rejects_corrupt_or_compiler_elfs() -> TestRes {
    let bin = zedc_bin();
    let tmp = TempDir::new("check_exe")?;
    let src_file = tmp.0.join("app.zed");
    let aot_bin = tmp.0.join("app_stripped");
    let zir_file = tmp.0.join("app.zir");
    fs::write(&src_file, "main() -> int = 21 + 21;\n")?;
    fs::write(
        &zir_file,
        b"(zir-module (version 1) (entry none) (consts) (values) (nodes) (regions) (funcs))",
    )?;

    let built = Command::new(bin)
        .args(["build"])
        .arg(&src_file)
        .args(["--strip", "-o"])
        .arg(&aot_bin)
        .output()?;
    assert!(
        built.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&built.stderr)
    );

    // Positive control 1: real stripped AOT ELF + `.zed` source (JSON & plain).
    let ok_json = Command::new(bin)
        .args(["check-exe"])
        .arg(&aot_bin)
        .arg(&src_file)
        .arg("--json")
        .output()?;
    assert!(
        ok_json.status.success(),
        "check-exe failed: {}",
        String::from_utf8_lossy(&ok_json.stderr)
    );
    let cv: serde_json::Value = serde_json::from_slice(&ok_json.stdout)?;
    assert_eq!(cv["schema"], "zedc.check_exe.v1");
    assert_eq!(cv["ok"], true);
    assert_eq!(cv["source_kind"], "zed-source");
    assert_eq!(cv["disallowed_symbols"], 0);
    assert_eq!(cv["rpath_count"], 0);
    assert!(cv["total_bytes"].as_u64().unwrap_or(u64::MAX) < 1_048_576);

    // Positive control 2: real stripped AOT ELF + `.zir` artifact (plain).
    let ok_plain = Command::new(bin)
        .args(["check-exe"])
        .arg(&aot_bin)
        .arg(&zir_file)
        .output()?;
    assert!(ok_plain.status.success());
    assert!(String::from_utf8_lossy(&ok_plain.stdout).contains("check-exe OK:"));

    // Negative control 1: corrupted non-ELF binary fails closed.
    let corrupt = tmp.0.join("corrupt.bin");
    fs::write(&corrupt, b"not-an-elf-binary")?;
    let fail_corrupt = Command::new(bin)
        .args(["check-exe"])
        .arg(&corrupt)
        .arg(&src_file)
        .output()?;
    assert!(!fail_corrupt.status.success());

    // Negative control 2: binary exceeding `--max-bytes` ceiling fails closed.
    let fail_size = Command::new(bin)
        .args(["check-exe"])
        .arg(&aot_bin)
        .arg(&src_file)
        .args(["--max-bytes", "64"])
        .output()?;
    assert!(!fail_size.status.success());

    // Negative control 3: real ELF containing compiler symbols (`zedc` itself) fails closed!
    let fail_syms = Command::new(bin)
        .args(["check-exe"])
        .arg(bin)
        .arg(&zir_file)
        .args(["--max-bytes", "500000000"])
        .output()?;
    assert!(!fail_syms.status.success());

    // Negative control 4: empty source/ZIR file fails closed.
    let empty_zir = tmp.0.join("empty.zir");
    fs::write(&empty_zir, b"")?;
    let fail_empty = Command::new(bin)
        .args(["check-exe"])
        .arg(&aot_bin)
        .arg(&empty_zir)
        .output()?;
    assert!(!fail_empty.status.success());
    Ok(())
}

#[test]
fn test_hardening_flags_run_distrust_hostile_fault_all_and_preserve_normal_tests() -> TestRes {
    let bin = zedc_bin();
    let tmp = TempDir::new("hardening")?;
    let good_file = tmp.0.join("clean.zed");
    let bad_file = tmp.0.join("fragile.zed");

    fs::write(
        &good_file,
        "\
clamp(x: int[-10..=10]) -> int = if x < 0 { 0 } else { x } test { -3 -> 0, 5 -> 5 }
safe_div(a: int, b: int) -> int = a div b else #divByZero -> 0;
flip(b: bool) -> bool = !b;
scale(x: f64) -> f64 = x * 2.0;
pick(xs: [int], i: int) -> int = xs[i] else #outOfBounds -> 0;
main() -> int = clamp(4) + safe_div(10, 2) + pick([1, 2], 0);
",
    )?;
    fs::write(
        &bad_file,
        "\
prop_positive(x: int) -> bool = x > 0;
main() -> int = if prop_positive(1) { 1 } else { 0 };
",
    )?;

    // 1. Existing `zedc test` behavior preserved 100%.
    let base = Command::new(bin).args(["test"]).arg(&good_file).output()?;
    assert!(
        base.status.success(),
        "baseline test failed: {}",
        String::from_utf8_lossy(&base.stderr)
    );
    assert!(String::from_utf8_lossy(&base.stdout).contains("2 passed, 0 failed"));

    // 2. `--distrust --hostile --fault-all --json` on clean file succeeds.
    let h_json = Command::new(bin)
        .args(["test"])
        .arg(&good_file)
        .args([
            "--distrust",
            "--hostile",
            "--fault-all",
            "--fault-budget",
            "1",
            "--json",
        ])
        .output()?;
    assert!(
        h_json.status.success(),
        "hardening json failed: {}",
        String::from_utf8_lossy(&h_json.stderr)
    );
    let hv: serde_json::Value = serde_json::from_slice(&h_json.stdout)?;
    assert_eq!(hv["schema"], "zedc.test.hardening.v1");
    assert_eq!(hv["ok"], true);
    assert!(hv["distrust"]["probes_run"].as_u64().unwrap_or(0) >= 8);
    assert_eq!(hv["hostile"]["universal"], true);
    assert_eq!(hv["hostile"]["passed_count"], 6);
    assert!(hv["fault_all"]["site_count"].as_u64().unwrap_or(0) >= 2);
    assert_eq!(hv["fault_all"]["truncated_by_budget"], true);
    assert_eq!(hv["fault_all"]["explored_count"], 1);

    // 3. Plain-text output in `--dot-assign` mode.
    let h_plain = Command::new(bin)
        .args(["test"])
        .arg(&good_file)
        .args(["--distrust", "--hostile", "--fault-all", "--dot-assign"])
        .output()?;
    assert!(h_plain.status.success());
    let hp = String::from_utf8_lossy(&h_plain.stdout);
    assert!(
        hp.contains("distrust:")
            && hp.contains("hostile: universal=true")
            && hp.contains("fault-all:")
    );

    // 4. Negative control: fragile invariant fails `--distrust` and `--hostile` closed!
    let bad_dist = Command::new(bin)
        .args(["test"])
        .arg(&bad_file)
        .args(["--distrust", "--hostile", "--json"])
        .output()?;
    assert!(!bad_dist.status.success());
    let berr = String::from_utf8_lossy(&bad_dist.stderr);
    assert!(berr.contains("\"ok\":false") && berr.contains("\"universal\":false"));

    let bad_plain = Command::new(bin)
        .args(["test"])
        .arg(&bad_file)
        .args(["--distrust", "--hostile"])
        .output()?;
    assert!(!bad_plain.status.success());
    assert!(String::from_utf8_lossy(&bad_plain.stderr).contains("FAIL"));
    Ok(())
}
