//! Live-CLI end-to-end verification closing `R9-01b/tooling-suite` and verifying
//! `R9-01c` (`docs-live-runner`, `docs-visualizers`, `docs-content`, `docs-verify`)
//! against the real compiled `zedc` binary, host `node`, and `wasm-validate`.

#![forbid(unsafe_code)]

use std::fs;
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use anyhow::{Context, Result, ensure};
use serde_json::Value;
use zed_codegen::COMPILER_SYMBOL_DENYLIST;
use zed_driver::{
    BuildConfig, CompileConfig, OptLevel, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::retained_port::{
    PortId, PortRetentionAction, PortRetentionProfile, PortSafety, PortSiteCandidate, PortStratum,
    SiteId, plan_port_retention,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self> {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let p = std::env::temp_dir().join(format!("zedc-r9-e2e-{tag}-{}-{id}", std::process::id()));
        let _ = fs::remove_dir_all(&p);
        fs::create_dir_all(&p)?;
        Ok(Self(p))
    }

    fn write(&self, rel: &str, text: &str) -> Result<PathBuf> {
        let p = self.0.join(rel);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent)?;
        }
        fs::write(&p, text)?;
        Ok(p)
    }

    fn read(&self, rel: &str) -> Result<String> {
        Ok(fs::read_to_string(self.0.join(rel))?)
    }

    fn run(&self, cmd: &str, stdin: &str, ok: bool) -> Result<(String, String)> {
        let args: Vec<&str> = cmd.split_whitespace().collect();
        let mut child = Command::new(zedc_bin())
            .current_dir(&self.0)
            .args(&args)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .with_context(|| format!("spawn zedc {args:?}"))?;
        if !stdin.is_empty() {
            let mut pipe = child.stdin.take().context("stdin")?;
            pipe.write_all(stdin.as_bytes())?;
        }
        let out = child.wait_with_output()?;
        let stdout = String::from_utf8(out.stdout)?;
        let stderr = String::from_utf8(out.stderr)?;
        ensure!(
            out.status.success() == ok,
            "zedc `{cmd}` ok={ok}\n{stdout}\n{stderr}"
        );
        Ok((stdout, stderr))
    }

    fn ok(&self, cmd: &str) -> Result<(String, String)> {
        self.run(cmd, "", true)
    }

    fn err(&self, cmd: &str) -> Result<String> {
        Ok(self.run(cmd, "", false)?.1)
    }

    fn json(&self, cmd: &str) -> Result<Value> {
        Ok(serde_json::from_str(&self.ok(cmd)?.0)?)
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn zedc_bin() -> &'static Path {
    Path::new(env!("CARGO_BIN_EXE_zedc"))
}

fn repo_root() -> Result<PathBuf> {
    Ok(fs::canonicalize(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."),
    )?)
}

fn run_host(cwd: &Path, prog: &str, args: &[&str]) -> Result<String> {
    let out = Command::new(prog).current_dir(cwd).args(args).output()?;
    let (stdout, stderr) = (
        String::from_utf8(out.stdout)?,
        String::from_utf8(out.stderr)?,
    );
    ensure!(
        out.status.success(),
        "{prog} {args:?} failed:\n{stdout}\n{stderr}"
    );
    Ok(stdout)
}

fn sorted_files(dir: &Path) -> Result<Vec<PathBuf>> {
    if !dir.exists() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for e in fs::read_dir(dir)? {
        out.push(e?.path());
    }
    out.sort();
    Ok(out)
}

fn assert_four_way_clean_elf(tag: &str, src: &str, mode: SyntaxMode, want: &str) -> Result<()> {
    let r = verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?;
    assert_eq!(r.kernel_canonical, want);
    assert_eq!(r.jit_pre_pe_canonical, want);
    assert_eq!(r.jit_post_pe_canonical, want);
    assert_eq!(r.aot_canonical, want);
    assert!(r.aot_size_bytes < 1_000_000);
    let tmp = TempDir::new(tag)?;
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), mode)?;
    let cfg = BuildConfig {
        strip: true,
        emit_dwarf: false,
        opt_level: OptLevel::Speed,
        ..BuildConfig::new(tmp.0.join("app_elf"))
    };
    let img = build_aot(&unit, &cfg)?;
    let elf = inspect_elf64(&fs::read(&img.binary.path)?)?;
    for sym in elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(elf.undefined.iter().map(String::as_str))
    {
        ensure!(
            !COMPILER_SYMBOL_DENYLIST.iter().any(|b| sym.contains(b)),
            "bad sym `{sym}`"
        );
    }
    Ok(())
}

#[test]
fn repl_batch_dot_assign_rollback_and_shebang_scripts() -> Result<()> {
    let dir = TempDir::new("repl_shebang")?;
    let script = "x = 10;\ndbl(v: int) -> int = { t = v * 2; t };\ndbl(x)\n:type dbl(x)\n\
                  :vars\nx: bool = 1;\n1 + \"bad\"\ndbl(x)\n:reset\nx\n:quit\n";
    let (plain, _) = dir.run("repl --batch --dot-assign", script, true)?;
    assert!(plain.lines().any(|l| l == "20") && plain.contains("error:"));

    let (jout, _) = dir.run("repl --batch --dot-assign --json", script, true)?;
    let rows: Vec<Value> = jout
        .lines()
        .map(serde_json::from_str)
        .collect::<Result<_, _>>()?;
    assert_eq!(rows.len(), 10);
    assert_eq!(rows[0]["ok"], true);
    assert_eq!(rows[2]["result"], "20");
    assert!(
        rows[3]["result"]
            .as_str()
            .is_some_and(|s| s.contains("int"))
    );
    assert!(rows[4]["result"].as_str().is_some_and(|s| s.contains('x')));
    // Transactional rollback: bad type & bad expr leave `x` and `dbl` intact.
    assert_eq!(rows[5]["ok"], false);
    assert_eq!(rows[6]["ok"], false);
    assert_eq!(rows[7]["ok"], true);
    assert_eq!(rows[7]["result"], "20");
    assert_eq!(rows[8]["ok"], true);
    assert_eq!(rows[9]["ok"], false);

    // Real executable `#!` shebang `.zed` script (stdout + error line-number preservation).
    let body = "scale(n: int) -> int = {\n  t = n * 6;\n  t + 6\n};\nmain() -> int = scale(6);\n";
    let shebang_txt = format!("#!/usr/bin/env -S zedc run --dot-assign\n{body}");
    let shebang = dir.write("script.zed", &shebang_txt)?;
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&shebang, fs::Permissions::from_mode(0o755))?;
        let mut path_env = zedc_bin()
            .parent()
            .context("zedc dir")?
            .as_os_str()
            .to_os_string();
        if let Some(existing) = std::env::var_os("PATH") {
            path_env.push(":");
            path_env.push(existing);
        }
        let direct = Command::new(&shebang).env("PATH", path_env).output()?;
        ensure!(
            direct.status.success(),
            "{}",
            String::from_utf8_lossy(&direct.stderr)
        );
        assert_eq!(String::from_utf8(direct.stdout)?.trim(), "42");
    }
    assert_eq!(dir.ok("run --dot-assign script.zed")?.0.trim(), "42");
    let bad = "#!/usr/bin/env -S zedc run --dot-assign\nmain() -> bool = 42;\n";
    dir.write("bad.zed", bad)?;
    assert!(dir.err("run --dot-assign bad.zed")?.contains(":2:"));

    assert_four_way_clean_elf("shebang_dot", body, SyntaxMode::DotAssign, "int:42")?;
    let leg =
        "scale(n: int) -> int = {\n  local t = n * 6;\n  t + 6\n};\nmain() -> int = scale(6);\n";
    assert_four_way_clean_elf("shebang_legacy", leg, SyntaxMode::Legacy, "int:42")?;
    Ok(())
}

#[test]
fn doc_site_alpha_zir_verdict_cache_mutate_and_cover() -> Result<()> {
    let dir = TempDir::new("doc_cover")?;
    dir.write(
        "api.zed",
        "//! API module.\n\n\
         /// Computes `x + 1`. See {@link bump}, {@sig bump}, and {@eval 20 + 22}.\n\
         /// ```zed\n/// main() -> int = { v = 40; v + 2 };\n/// ```\n\
         bump(x: int) -> int = {\n  t = x + 1;\n  t\n};\n\
         @docHidden\nhidden_internal(x: int) -> int = x;\n",
    )?;
    let dj = dir.json("doc api.zed --dot-assign --test --strict-links --json --out html_site")?;
    assert_eq!(dj["schema"], "zedc.doc.v1");
    assert_eq!(dj["fences_ok"], 1);
    assert!(dj["directives_ok"].as_u64().unwrap_or(0) >= 3);
    assert!(dir.0.join("html_site/index.html").is_file());
    assert!(dir.0.join("html_site/assets/style.css").is_file());
    let sidx = dir.read("html_site/assets/search_index.json")?;
    assert!(sidx.contains("bump") && !sidx.contains("hidden_internal"));

    // Negative control: broken `{@link}` fails closed.
    dir.write(
        "bad_doc.zed",
        "/// Broken {@link nonexistent_fn}.\nf() -> int = 1;\n",
    )?;
    assert!(
        dir.err("doc bad_doc.zed --dot-assign --test")?
            .contains("nonexistent_fn")
    );

    // `zedc test --dot-assign --mutate --cache-dir`: cold -> alpha-renamed hit -> controls.
    dir.write(
        "mut.zed",
        "inc(x: int) -> int = {\n  val = x + 1;\n  val\n} test { 5 -> 6 }\n",
    )?;
    let mcmd = "test mut.zed --dot-assign --mutate --json --cache-dir verdicts";
    let m1 = dir.json(mcmd)?;
    assert_eq!(m1["schema"], "zedc.mutate.v1");
    assert_eq!(m1["total"], 1);
    assert_eq!(m1["killed"], 1);
    assert_eq!(m1["survived"], 0);
    let keys = sorted_files(&dir.0.join("verdicts"))?;
    assert_eq!(keys.len(), 2);

    let renamed = "// renamed\ninc(x: int) -> int = {\n  v2 = x + 1;\n  v2\n} test { 5 -> 6 }\n";
    dir.write("mut.zed", renamed)?;
    assert_eq!(dir.json(mcmd)?, m1);
    assert_eq!(sorted_files(&dir.0.join("verdicts"))?, keys);

    // Weakened assertion misses boundary `0` -> surviving mutant; broken assertion fails closed.
    let weak_src = "pos(x: int) -> int = if x > 0 { 1 } else { 0 } test { 5 -> 1, -2 -> 0 }\n";
    dir.write("weak.zed", weak_src)?;
    let wcmd = "test weak.zed --dot-assign --mutate --cache-dir verdicts";
    assert!(dir.ok(wcmd)?.0.contains("SURVIVED [H1]"));
    dir.write("weak.zed", "pos(x: int) -> int = x + 1 test { 5 -> 999 }\n")?;
    let _ = dir.err(wcmd)?;

    // `zedc cover --dot-assign`: partial branch coverage -> 100% full coverage.
    let body = "classify(x: int) -> int = if x > 0 { a = x + 1; a } else { b = x - 1; b }";
    dir.write("branches.zed", &format!("{body} test {{ 4 -> 5 }}\n"))?;
    let c1 = dir.json("cover branches.zed --dot-assign --json")?;
    assert_eq!(c1["schema"], "zedc.cover.v1");
    assert!(c1["reached"].as_u64().unwrap_or(0) >= 1);
    assert!(c1["uncovered"].as_u64().unwrap_or(0) >= 1);
    dir.write(
        "branches.zed",
        &format!("{body} test {{ 4 -> 5, -3 -> -4 }}\n"),
    )?;
    let c2 = dir.json("cover branches.zed --dot-assign --json")?;
    assert_eq!(c2["uncovered"], 0);
    assert_eq!(c2["branch_percent"], 100.0);
    Ok(())
}

#[test]
fn live_debug_replay_continue_and_nan_origin() -> Result<()> {
    let dir = TempDir::new("live_debug")?;
    dir.write(
        "nan.zed",
        "faulty_ratio(x: f64) -> f64 = {\n  z = x - x;\n  bad = z / z;\n  bad + 1.0\n};\n\
         main() -> f64 = faulty_ratio(7.0);\n",
    )?;
    dir.write(
        "clean.zed",
        "safe_ratio(x: f64) -> f64 = {\n  y = x * 2.0;\n  y / 4.0\n};\n\
         main() -> f64 = safe_ratio(8.0);\n",
    )?;

    let nan = dir.json("live-debug nan.zed --dot-assign --debug-nan-origin --json")?;
    assert_eq!(nan["schema"], "zed.debug.nan_origin.v1");
    assert_eq!(nan["nan_detected"], true);
    assert_eq!(nan["first_nan"]["func"], "faulty_ratio");
    assert_eq!(nan["first_nan"]["op"], "div");
    assert!(nan["first_nan"]["line"].as_u64().unwrap_or(0) >= 1);

    let clean = dir.json("live-debug clean.zed --dot-assign --debug-nan-origin --json")?;
    assert_eq!(clean["nan_detected"], false);
    assert!(clean["first_nan"].is_null());

    let rep_cmd = "live-debug nan.zed --dot-assign --debug-nan-origin --edit-file clean.zed --json";
    let rep = dir.json(rep_cmd)?;
    assert_eq!(rep["schema"], "zed.debug.replay_continue.v1");
    assert_eq!(rep["mode"], "replay");
    assert_eq!(rep["waves_replayed"], 2);
    assert_eq!(rep["edited_live_objects"], 0);
    assert_eq!(rep["nan_origin"]["nan_detected"], false);

    let cont_cmd = "live-debug nan.zed --dot-assign --debug-nan-origin --edit-file clean.zed --continue-from 2 --json";
    let cont = dir.json(cont_cmd)?;
    assert_eq!(cont["mode"], "continue");
    assert_eq!(cont["waves_replayed"], 1);
    assert_eq!(cont["live_waves_continued"], 1);
    assert_eq!(cont["edited_live_objects"], 0);

    let (rout, rerr) = dir.ok("run --dot-assign --debug-nan-origin clean.zed")?;
    assert_eq!(rout.trim(), "4");
    assert!(rerr.contains("nan-origins=0"), "{rerr}");
    Ok(())
}

#[test]
fn canonical_fmt_and_three_way_semantic_merge_driver() -> Result<()> {
    let dir = TempDir::new("fmt_merge")?;
    let orig = "add(a:int,b:int)->int={local s=a+b;s};\n";
    let broken_src = "bad(x: int) -> = ;;;\n";
    dir.write("tree/good.zed", orig)?;
    dir.write("tree/broken.zed", broken_src)?;

    // Shorthand `zedc --format --check` fails closed without modifying disk.
    let _ = dir.err("--format --check tree/good.zed")?;
    assert_eq!(dir.read("tree/good.zed")?, orig);

    // Tree format isolates `broken.zed` while formatting `good.zed` cleanly with zero temp files.
    let _ = dir.err("fmt tree")?;
    assert_eq!(dir.read("tree/broken.zed")?, broken_src);
    assert_ne!(dir.read("tree/good.zed")?, orig);
    let _ = dir.ok("--format --check tree/good.zed")?;
    let names: Vec<String> = sorted_files(&dir.0.join("tree"))?
        .into_iter()
        .filter_map(|p| p.file_name().map(|n| n.to_string_lossy().into_owned()))
        .collect();
    assert_eq!(names, vec!["broken.zed", "good.zed"]);

    // 3-way semantic merge driver: non-overlapping edits + formatting noise exits 0.
    dir.write(
        "base.zed",
        "f(x: int) -> int = x+1;\ng(y: int) -> int = y+2;\n",
    )?;
    dir.write(
        "ours.zed",
        "f(x: int) -> int = x   +   1;\ng(y: int) -> int = y + 20;\n",
    )?;
    dir.write(
        "theirs.zed",
        "f(x: int) -> int = x + 10;\ng(y: int) -> int = y+2;\n",
    )?;
    let mcmd = "merge-driver --dot-assign --json base.zed ours.zed theirs.zed -o merged.zed";
    let ok_m = dir.json(mcmd)?;
    assert_eq!(ok_m["schema"], "zedc.merge_driver.v1");
    assert!(ok_m["clean"] == true && ok_m["conflicts"] == 0);
    let merged = dir.read("merged.zed")?;
    assert!(merged.contains("x + 10") && merged.contains("y + 20"));

    // Conflicting body edit exits non-zero with standard conflict markers.
    let conf = "f(x: int) -> int = x + 99;\ng(y: int) -> int = y + 99;\n";
    dir.write("conflict.zed", conf)?;
    let _ = dir.err("merge-driver --dot-assign base.zed ours.zed conflict.zed -o cout.zed")?;
    let ctxt = dir.read("cout.zed")?;
    assert!(ctxt.contains("<<<<<<< ours") && ctxt.contains("=======") && ctxt.contains(">>>>>>>"));
    Ok(())
}

#[test]
fn vscode_extension_sketchbook_smoke_suite_passes() -> Result<()> {
    let root = repo_root()?;
    let ext = root.join("zed/tooling/vscode_ext");
    for rel in [
        "src/extension.js",
        "src/lspClient.js",
        "src/dagMargin.js",
        "src/notebookController.js",
        "out/renderer.js",
        "test/smoke.test.js",
    ] {
        ensure!(ext.join(rel).is_file(), "missing VS Code ext file `{rel}`");
    }
    let test_js = "zed/tooling/vscode_ext/test/smoke.test.js";
    let out = run_host(&root, "node", &["--test", test_js])?;
    assert!(out.contains("VSCODE_EXT_SMOKE_OK") && out.contains("# fail 0"));
    Ok(())
}

#[test]
fn reactive_wave_cli_and_docs_site_wasm_end_to_end() -> Result<()> {
    let dir = TempDir::new("reactive_docs")?;
    let rsrc = "@reactive\n@wave\nsum_wave(n: int, k: int) -> int = loop {\n  \
        initial i = 0;\n  initial .acc = 0;\n  while i < n;\n  step = k * k + 7;\n  \
        acc' = acc + step;\n  i' = i + 1;\n}.acc;\nmain() -> int = sum_wave(6, 5);\n";
    dir.write("rw.zed", rsrc)?;
    let (co, ce) = dir.ok("check --dot-assign --opt release --remarks reactive rw.zed")?;
    assert!(format!("{co}\n{ce}").contains("R_OPT_REACTIVE_HOIST"));
    let ro = dir.ok("run --dot-assign --opt release rw.zed")?.0;
    assert_eq!(ro.trim(), "192");
    assert_four_way_clean_elf("rw", rsrc, SyntaxMode::DotAssign, "int:192")?;

    let cand = |id, safety| PortSiteCandidate {
        site_id: SiteId(id),
        port_id: PortId(id),
        adapter_verified: true,
        static_stratum: PortStratum::InitOnce,
        dynamic_stratum: PortStratum::WaveReactive(0),
        hot_stratum: PortStratum::HotTransient,
        safety,
        expected_waves: 64,
        change_prob_ppm: 100_000,
        cost_immediate: 200,
        cost_retain: 100,
        cost_patch: 15,
        cost_invoke: 5,
        resource_cost: 64,
    };
    let cands = [
        cand(1, PortSafety::Clean),
        cand(2, PortSafety::SecretOrCryptosafe),
    ];
    let plan = plan_port_retention(&cands, PortRetentionProfile::balanced());
    assert_eq!(
        plan.decisions[0].action,
        PortRetentionAction::RetainPortInitOnce
    );
    assert_eq!(
        plan.decisions[1].action,
        PortRetentionAction::SubmitImmediate
    );

    let root = repo_root()?;
    let v_out = run_host(&root, "node", &["docs/site/tests/verify_site.mjs"])?;
    let v_line = v_out
        .lines()
        .find_map(|l| l.strip_prefix("ZED_DOCS_VERIFY_JSON="))
        .context("missing ZED_DOCS_VERIFY_JSON")?;
    let vj: Value = serde_json::from_str(v_line)?;
    assert!(vj["ok"] == true && vj["pageCount"] == 26 && vj["wasmModules"] == 29);

    let viz_js = "docs/site/visualizers/test_visualizers.mjs";
    assert!(run_host(&root, "node", &[viz_js])?.contains("ALL_DOCS_VISUALIZER_TESTS_PASS"));

    let wasms: Vec<PathBuf> = sorted_files(&root.join("docs/site/wasm"))?
        .into_iter()
        .filter(|p| p.extension().is_some_and(|e| e == "wasm"))
        .collect();
    assert_eq!(wasms.len(), 29);
    for w in &wasms {
        let _ = run_host(&root, "wasm-validate", &[&w.to_string_lossy()])?;
    }
    let script = "import fs from 'node:fs'; import path from 'node:path'; \
        const d='docs/site/wasm', f=fs.readdirSync(d).filter(x=>x.endsWith('.wasm')).sort(); \
        for (const x of f) { const b=fs.readFileSync(path.join(d,x)); \
        if (!WebAssembly.validate(b)) throw new Error(x); await WebAssembly.compile(b); } \
        console.log('VALIDATED='+f.length);";
    let nv = run_host(&root, "node", &["--input-type=module", "-e", script])?;
    assert_eq!(nv.trim(), "VALIDATED=29");
    Ok(())
}
