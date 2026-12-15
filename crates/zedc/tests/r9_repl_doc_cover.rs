//! End-to-end incremental sessions, executable scripts, verdicts, shrinking and probes.
#![forbid(unsafe_code)]
use anyhow::{Context, Result, ensure};
use serde_json::Value;
use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::atomic::{AtomicUsize, Ordering},
};
use zed_driver::{SyntaxMode, verify_differential_with_mode};

const CHOOSE: &str = "choose(x: int) -> int = if x > 0 {\n  42\n} else {\n  7\n};\n";
struct Temp(PathBuf);
impl Temp {
    fn new() -> Result<Self> {
        static ID: AtomicUsize = AtomicUsize::new(0);
        let path = std::env::temp_dir().join(format!(
            "zedc-repl-{}-{}",
            std::process::id(),
            ID.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&path)?;
        Ok(Self(path))
    }
}
impl Drop for Temp {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn invoke(dir: &Path, args: &[&str], input: &str, ok: bool) -> Result<String> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_zedc"))
        .current_dir(dir)
        .args(args)
        .env("ZED_VERDICT_CACHE_DIR", dir.join("cache"))
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()?;
    child
        .stdin
        .take()
        .context("stdin")?
        .write_all(input.as_bytes())?;
    let out = child.wait_with_output()?;
    let err = String::from_utf8(out.stderr)?;
    let text = String::from_utf8(out.stdout)?;
    ensure!(ok == out.status.success(), "{args:?}: {text} {err}");
    Ok(if ok { text } else { err })
}
fn json(dir: &Path, args: &[&str]) -> Result<Value> {
    Ok(serde_json::from_str(&invoke(dir, args, "", true)?)?)
}

#[test]
fn transactional_session_in_both_modes() -> Result<()> {
    let dir = Temp::new()?;
    fs::write(
        dir.0.join("defs.zed"),
        "triple(x: int) -> int = x * 3;\nbase = 5;",
    )?;
    fs::write(
        dir.0.join("bad.zed"),
        "triple(x: int) = false;\nbroken() -> bool = 1;",
    )?;
    for mode in [false, true] {
        let mut args = vec!["repl", "--batch", "--json", "--stack-limit", "64"];
        if mode {
            args.push("--dot-assign");
        }
        let binding = if mode { "x = 10;" } else { "local x = 10;" };
        let script = format!(
            "{binding}\nf(y: int) -> int = y + 1;\nf(x) * 2\n:type f(x) * 2\nf(x) * 2\nx: bool = 1;\nx = #divByZero;\nf(y: int) -> bool = 1;\nf(x) * 2\nx = x + 1;\nf(y: int) = y + 3;\nf(x)\n:load defs.zed\ntriple(base)\n:load bad.zed\ntriple(base)\n:vars\n:defs\n:help\n:bogus\n:reset\nx\n:q\n123\n"
        );
        let out = invoke(&dir.0, &args, &script, true)?;
        let rows: Vec<Value> = out
            .lines()
            .map(serde_json::from_str)
            .collect::<Result<_, _>>()?;
        assert_eq!(rows.len(), 22, "{out}");
        for (i, v) in [
            (2, "22"),
            (4, "22"),
            (8, "22"),
            (9, "11"),
            (11, "14"),
            (13, "15"),
            (15, "15"),
        ] {
            assert_eq!(rows[i]["result"], v, "{out}");
        }
        assert!(rows[3]["result"].as_str().unwrap().contains("int"));
        assert_eq!(rows[4]["cached"], true);
        for i in [5, 6, 7, 14, 19, 21] {
            assert_eq!(rows[i]["ok"], false, "{out}");
        }
        assert_eq!(rows[16], rows[17]);
    }
    let plain = invoke(&dir.0, &["repl"], "\n3+4\nunknown\n:quit\n", true)?;
    assert!(plain.starts_with("7\nerror:"));
    Ok(())
}

#[test]
fn shebang_and_four_way_parity() -> Result<()> {
    let dir = Temp::new()?;
    let source = format!("{CHOOSE}main() -> int = choose(1);\n");
    for mode in [SyntaxMode::Legacy, SyntaxMode::DotAssign] {
        fs::write(
            dir.0.join("app.zed"),
            format!("#!/usr/bin/env -S zedc run\n{source}"),
        )?;
        #[cfg(unix)]
        {
            use std::os::unix::fs::PermissionsExt;
            fs::set_permissions(dir.0.join("app.zed"), fs::Permissions::from_mode(0o755))?;
        }
        let mut args = vec!["run", "app.zed"];
        if mode == SyntaxMode::DotAssign {
            args.push("--dot-assign");
        }
        args.extend(["--", "sample"]);
        assert_eq!(invoke(&dir.0, &args, "", true)?.trim(), "42");
        let r = verify_differential_with_mode("repl_cover", &source, &Default::default(), mode)?;
        assert_eq!(r.kernel_canonical, "int:42");
        assert_eq!(r.kernel_canonical, r.jit_pre_pe_canonical);
        assert_eq!(r.kernel_canonical, r.jit_post_pe_canonical);
        assert_eq!(r.kernel_canonical, r.aot_canonical);
        assert!(r.aot_size_bytes < 1_000_000);
        let unit =
            zed_driver::compile_source_with_mode("repl_cover", &source, Default::default(), mode)?;
        let build = zed_driver::BuildConfig {
            strip: true,
            emit_dwarf: false,
            opt_level: zed_driver::OptLevel::Speed,
            ..zed_driver::BuildConfig::new(dir.0.join("image"))
        };
        let image = zed_driver::build_aot(&unit, &build)?;
        let elf = zed_driver::inspect_elf64(&fs::read(&image.binary.path)?)?;
        assert!(
            elf.total_bytes > 0 && elf.total_bytes <= r.aot_size_bytes,
            "ExitCode ELF {} B must be <= PrintResult ELF {} B",
            elf.total_bytes,
            r.aot_size_bytes
        );
        for symbol in elf
            .defined
            .iter()
            .map(|s| s.name.as_str())
            .chain(elf.undefined.iter().map(String::as_str))
        {
            assert!(
                !zed_codegen::COMPILER_SYMBOL_DENYLIST
                    .iter()
                    .any(|bad| symbol.contains(bad)),
                "{symbol}"
            );
        }
        println!(
            "{mode:?}: {} ELF bytes, zero compiler symbols, {}",
            r.aot_size_bytes, r.aot_canonical
        );
    }
    fs::write(dir.0.join("app.zed"), "#!/bin/zedc\nmain() -> bool = 42;")?;
    let err = invoke(&dir.0, &["run", "app.zed"], "", false)?;
    assert!(err.contains(":2:"), "{err}");
    Ok(())
}

#[test]
fn cache_invariance_refresh_and_impurity() -> Result<()> {
    let dir = Temp::new()?;
    let file = dir.0.join("unit.zed");
    let args = ["test", "unit.zed", "--json", "--cache-dir", "verdicts"];
    let source = "inc(x: int) -> int = { y = x+1; y } test { 8 -> 9 }\n";
    fs::write(&file, source)?;
    assert_eq!(json(&dir.0, &args)?["cached"], 0);
    fs::write(
        &file,
        format!(
            "// revised\n{}",
            source.replace(" y", " result").replace("x+1", "x + 1")
        ),
    )?;
    assert_eq!(json(&dir.0, &args)?["cached"], 1);
    let mut bypass = args.to_vec();
    bypass.push("--no-cache");
    assert_eq!(json(&dir.0, &bypass)?["cached"], 0);
    assert_eq!(json(&dir.0, &args)?["cached"], 1);
    let key = fs::read_dir(dir.0.join("verdicts"))?
        .next()
        .unwrap()?
        .path();
    fs::write(key, "damaged")?;
    assert_eq!(json(&dir.0, &args)?["cached"], 0);
    fs::write(&file, source.replace("-> 9", "-> 11"))?;
    assert!(invoke(&dir.0, &args, "", false)?.contains("\"failed\":1"));
    fs::write(
        &file,
        "test_io() -> bool = { m.stdout <- \"event\"; true };",
    )?;
    for _ in 0..2 {
        assert_eq!(json(&dir.0, &args)?["cached"], 0);
    }
    Ok(())
}

#[test]
fn doc_fence_cache_and_link_validation() -> Result<()> {
    let dir = Temp::new()?;
    let file = dir.0.join("doc.zed");
    let doc =
        "/// Example.\n/// ```zed\n/// main() -> int = { a = 2; a + 1 };\n/// ```\nf() = 0;\n";
    fs::write(&file, doc)?;
    let args = ["doc", "doc.zed", "--test", "--json", "--cache-dir", "docs"];
    assert_eq!(json(&dir.0, &args)?["fences_ok"], 1);
    let records = || -> Result<Vec<PathBuf>> {
        Ok(fs::read_dir(dir.0.join("docs"))?
            .map(|e| e.map(|f| f.path()))
            .collect::<Result<_, _>>()?)
    };
    let before = records()?;
    assert_eq!(before.len(), 1);
    fs::write(&file, doc.replace(" a", " b"))?;
    assert_eq!(json(&dir.0, &args)?["fences_ok"], 1);
    assert_eq!(records()?, before);
    let mut fresh = args.to_vec();
    fresh.push("--no-cache");
    assert_eq!(json(&dir.0, &fresh)?["fences_ok"], 1);
    fs::write(&file, doc.replace("Example.", "See [no_such_symbol]."))?;
    assert!(invoke(&dir.0, &args, "", false)?.contains("no_such_symbol"));
    Ok(())
}

#[test]
fn seeded_boundary_shrinks_and_replays() -> Result<()> {
    let dir = Temp::new()?;
    fs::write(dir.0.join("p.zed"), "prop_cut(x: int) -> bool = x < 100;")?;
    let args = ["test", "p.zed", "--trials", "64", "--seed", "5"];
    let a = invoke(&dir.0, &args, "", false)?;
    assert_eq!(a, invoke(&dir.0, &args, "", false)?);
    assert!(
        a.contains("counterexample [100]") && a.contains("seed 5") && !a.contains("original [100]"),
        "{a}"
    );
    fs::write(dir.0.join("p.zed"), "prop_small(x: u8) -> bool = x >= 0;")?;
    assert_eq!(json(&dir.0, &["test", "p.zed", "--json"])?["passed"], 1);
    assert!(invoke(&dir.0, &["test", "p.zed", "--trials", "0"], "", false)?.contains("positive"));
    Ok(())
}

#[test]
fn executed_arm_hits_and_spans() -> Result<()> {
    let dir = Temp::new()?;
    let file = dir.0.join("c.zed");
    let args = ["cover", "c.zed", "--json"];
    fs::write(&file, format!("{CHOOSE}main() = choose(3);"))?;
    let first = json(&dir.0, &args)?;
    assert_eq!(first["branch_percent"], 50.0);
    let arms = first["sites"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|s| s["kind"] == "branch")
        .collect::<Vec<_>>();
    assert_eq!(
        (arms[1]["line"].as_u64(), arms[1]["hits"].as_u64()),
        (Some(4), Some(0))
    );
    fs::write(
        &file,
        format!("{CHOOSE}test_paths() = choose(2) + choose(0) == 49;"),
    )?;
    let both = json(&dir.0, &args)?;
    assert_eq!(both["branch_percent"], 100.0);
    assert_eq!(both["function_percent"], 100.0);
    assert_eq!(both["functions"][0]["hits"], 2);
    Ok(())
}

#[test]
fn session_load_captures_values_and_rolls_back_all_changes() -> Result<()> {
    let dir = Temp::new()?;
    fs::write(dir.0.join("ok.zed"), "local saved = x + 1;\nf() = saved;")?;
    fs::write(dir.0.join("bad.zed"), "f() = 100;\nsaved = #stackOverflow;")?;
    fs::write(dir.0.join("expr.zed"), "1 + 2")?;
    let out = invoke(
        &dir.0,
        &["repl", "--json"],
        "x = 1;\n:load ok.zed\nx = 8;\nf()\n:load bad.zed\nf()\n:load expr.zed\n:load absent\n__zed_repl_value() = 0;\nx = #green;\nx\nx = #errs(5);\nx\n",
        true,
    )?;
    let rows: Vec<Value> = out
        .lines()
        .map(serde_json::from_str)
        .collect::<Result<_, _>>()?;
    for i in [3, 5] {
        assert_eq!(rows[i]["result"], "2", "{out}");
    }
    for i in [4, 6, 7, 8, 11] {
        assert_eq!(rows[i]["ok"], false, "{out}");
    }
    assert!(
        rows[4]["error"]
            .as_str()
            .unwrap()
            .contains("E_REPL_RUNTIME")
    );
    assert_eq!(rows[12]["result"], "#green", "{out}");
    Ok(())
}

#[test]
fn methods_tuples_properties_and_cache_io() -> Result<()> {
    let dir = Temp::new()?;
    let file = dir.0.join("test.zed");
    let args = ["test", "test.zed", "--json"];
    fs::write(
        &file,
        "struct Box { v: int }\nBox.bump(n: int) = this.v + n test { (Box(v: 40), 2) -> 42 }\n__zed_test_actual_0() = 9;\nconstant() = 7 test { () -> 7 }\n",
    )?;
    assert_eq!(json(&dir.0, &args)?["passed"], 2);
    fs::write(dir.0.join("blocked"), "file")?;
    assert!(
        !invoke(
            &dir.0,
            &["test", "test.zed", "--cache-dir", "blocked/child"],
            "",
            false
        )?
        .is_empty()
    );
    fs::write(&file, "prop_number(x: int) -> int = x;")?;
    assert!(invoke(&dir.0, &args, "", false)?.contains("expected bool"));
    fs::write(&file, "prop_bool(x: bool) -> bool = x;")?;
    assert!(invoke(&dir.0, &args, "", false)?.contains("must be integers"));
    fs::write(
        &file,
        "prop_both(x: int, y: int) -> bool = x > -25 && y == y;",
    )?;
    let err = invoke(&dir.0, &["test", "test.zed", "--seed", "5"], "", false)?;
    assert!(err.contains("counterexample [-25, 0]"), "{err}");
    Ok(())
}

#[test]
fn match_arms_main_args_and_eval_doc_verdicts() -> Result<()> {
    let dir = Temp::new()?;
    let file = dir.0.join("match.zed");
    fs::write(
        &file,
        "select(x: int) -> int = match x { 0 -> 0, 1 -> 1, _ -> 2 };\nmain(m: MainArgs) -> int = { m.stdout <- \"hi\"; select(1) };",
    )?;
    let row = json(&dir.0, &["cover", "match.zed", "--json"])?;
    let sites = row["sites"].as_array().unwrap();
    assert_eq!(
        sites
            .iter()
            .filter(|s| s["kind"] == "branch" && s["hits"] == 1)
            .count(),
        1,
        "{row}"
    );
    assert!(
        sites
            .iter()
            .any(|s| s["kind"] == "branch" && s["status"] == "uncovered"),
        "{row}"
    );
    let docs = "/// Monoid.\ninterface Monoid(T) {\n/// Identity.\nempty: T,\n/// Example {@eval 2+3}.\nlaw id(x: int) = x == x,\n}\n";
    fs::write(&file, docs)?;
    for _ in 0..2 {
        assert_eq!(
            json(&dir.0, &["doc", "match.zed", "--test", "--json"])?["directives_ok"],
            1
        );
    }
    fs::write(&file, "/// ```zed\n/// f() = 2;\n/// ```\na() = 0;")?;
    assert_eq!(
        json(&dir.0, &["doc", "match.zed", "--test", "--json"])?["fences_ok"],
        1
    );
    fs::write(&file, "/// {@eval 3}\na() = 0;")?;
    fs::write(dir.0.join("blocked"), "file")?;
    assert!(
        !invoke(
            &dir.0,
            &["doc", "match.zed", "--test", "--cache-dir", "blocked/x"],
            "",
            false
        )?
        .is_empty()
    );
    Ok(())
}

#[test]
fn linked_test_verdicts_and_coverage_source_locations() -> Result<()> {
    let dir = Temp::new()?;
    fs::write(dir.0.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(dir.0.join("lib.zed"), format!("// dependency\n{CHOOSE}"))?;
    fs::write(
        dir.0.join("app.zed"),
        "import lib.{choose};\n\nentry(x: int) = choose(x) test { 2 -> 42 }\nmain() = entry(1);",
    )?;
    let args = [
        "test", "app.zed", "--only", "entry", "--skip", "absent", "--json",
    ];
    assert_eq!(json(&dir.0, &args)?["cached"], 0);
    assert_eq!(json(&dir.0, &args)?["cached"], 1);
    let rep = json(&dir.0, &["cover", "app.zed", "--json"])?;
    assert_eq!(rep["branch_percent"], 50.0, "{rep}");
    let arm = rep["sites"]
        .as_array()
        .unwrap()
        .iter()
        .find(|s| s["kind"] == "branch" && s["hits"] == 0)
        .unwrap();
    assert!(arm["file"].as_str().unwrap().ends_with("lib.zed"), "{rep}");
    assert_eq!(arm["line"], 5, "{rep}");
    Ok(())
}

#[test]
#[cfg(target_os = "linux")]
fn repl_terminal_eof_and_stream_errors() -> Result<()> {
    for (input, full) in [(vec![0xff, b'\n'], false), (b"42\n".to_vec(), true)] {
        let stdout = if full {
            Stdio::from(fs::OpenOptions::new().write(true).open("/dev/full")?)
        } else {
            Stdio::null()
        };
        let mut child = Command::new(env!("CARGO_BIN_EXE_zedc"))
            .arg("repl")
            .stdin(Stdio::piped())
            .stdout(stdout)
            .stderr(Stdio::piped())
            .spawn()?;
        child.stdin.take().unwrap().write_all(&input)?;
        assert!(!child.wait_with_output()?.status.success());
    }
    Ok(())
}

#[test]
fn cache_rejects_modified_records_and_impure_doc_fences() -> Result<()> {
    let dir = Temp::new()?;
    let test = dir.0.join("pure.zed");
    fs::write(&test, "test_pass() = true;")?;
    let args = ["test", "pure.zed", "--json", "--cache-dir", "rows"];
    assert_eq!(json(&dir.0, &args)?["cached"], 0);
    let file = fs::read_dir(dir.0.join("rows"))?.next().unwrap()?.path();
    let mut entry: Value = serde_json::from_slice(&fs::read(&file)?)?;
    entry[1] = Value::from("forged");
    fs::write(&file, serde_json::to_vec(&entry)?)?;
    assert_eq!(json(&dir.0, &args)?["cached"], 0);
    fs::write(
        &test,
        "/// ```zed\n/// main() = { m.stdout <- \"event\"; 1 };\n/// ```\nf() = 3;",
    )?;
    for _ in 0..2 {
        assert_eq!(
            json(
                &dir.0,
                &[
                    "doc",
                    "pure.zed",
                    "--cache-dir",
                    "fences",
                    "--test",
                    "--json"
                ]
            )?["fences_ok"],
            1
        );
        assert!(!dir.0.join("fences").exists());
    }
    fs::write(&test, "prop_single(x: 4) -> bool = x == 4;")?;
    assert_eq!(json(&dir.0, &args)?["passed"], 1);
    Ok(())
}

#[test]
fn real_failure_handlers_and_heap_backed_bindings() -> Result<()> {
    let dir = Temp::new()?;
    fs::write(
        dir.0.join("handler.zed"),
        "f(x: int | #bad) -> int = x else #bad -> 17;\nmain() = f(#bad);",
    )?;
    let row = json(&dir.0, &["cover", "handler.zed", "--json"])?;
    assert!(
        row["sites"]
            .as_array()
            .unwrap()
            .iter()
            .any(|s| s["kind"] == "branch" && s["hits"] == 1),
        "{row}"
    );
    let out = invoke(
        &dir.0,
        &["repl", "--json"],
        "s = \"hello\";\ns\nr = 2.0;\nr\n:type r\nf(x: int = 3;\ns\n",
        true,
    )?;
    let rows: Vec<Value> = out
        .lines()
        .map(serde_json::from_str)
        .collect::<Result<_, _>>()?;
    assert_eq!(rows[1]["result"], "\"hello\"", "{out}");
    assert_eq!(rows[3]["result"], "2.0", "{out}");
    assert_eq!(rows[5]["ok"], false);
    assert_eq!(rows[6]["result"], rows[1]["result"]);
    Ok(())
}

#[test]
fn division_error_rollback_and_unrunnable_modules() -> Result<()> {
    let dir = Temp::new()?;
    let script = "safe_div(a: int, b: int) -> int | #divByZero = a div b;\nx = 42;\ny = 0;\nx = safe_div(x, y);\nx\n";
    let out = invoke(&dir.0, &["repl", "--json"], script, true)?;
    let rows: Vec<Value> = out
        .lines()
        .map(serde_json::from_str)
        .collect::<Result<_, _>>()?;
    let error = rows[3]["error"].as_str().unwrap();
    assert!(
        error.contains("E_REPL_RUNTIME") && error.contains("#divByZero"),
        "{out}"
    );
    assert_eq!(rows[4]["result"], "42");
    let bad = zed_driver::compile_source("bad.zed", "main() -> int = false;", Default::default())?;
    assert!(zedc::bench_cover_probes(&bad).is_err());
    assert!(zedc::bench_verdict_index(&bad).is_err());
    let path = dir.0.join("regular");
    fs::write(&path, "not a directory")?;
    assert!(zedc::bench_verdict_lookup(path, 1).is_err());
    fs::write(
        dir.0.join("library.zed"),
        "print_line(x: int) = { m.stdout <- Utf8String(x); x };",
    )?;
    let rep = json(&dir.0, &["cover", "library.zed", "--json"])?;
    assert_eq!(rep["function_percent"], 0.0);
    Ok(())
}

#[test]
fn default_cache_location_for_doc_directory_and_exported_port_roots() -> Result<()> {
    let dir = Temp::new()?;
    let file = dir.0.join("mod.zed");
    fs::write(&file, "/// {@eval 2+3}\nf() = 8;")?;
    let out = Command::new(env!("CARGO_BIN_EXE_zedc"))
        .current_dir(&dir.0)
        .env_remove("ZED_VERDICT_CACHE_DIR")
        .args(["doc", ".", "--test", "--json"])
        .output()?;
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(fs::read_dir(dir.0.join(".zed-cache/verdicts"))?.count(), 1);
    fs::write(
        &file,
        "write_it(x: int) = { m.stdout <- Utf8String(x); x };\nrun_it(x: int) = write_it(x);",
    )?;
    let ports = json(&dir.0, &["ports", "mod.zed", "--json"])?;
    assert!(!ports["ports"].as_array().unwrap().is_empty(), "{ports}");
    fs::write(dir.0.join("zed.manifest"), "version = \"0.1.0\";")?;
    let plain = invoke(&dir.0, &["info", "--path", "."], "", true)?;
    assert!(plain.contains("workspace:"));
    Ok(())
}

#[test]
fn probe_methods_and_partial_property_domains() -> Result<()> {
    let dir = Temp::new()?;
    let file = dir.0.join("partial.zed");
    fs::write(
        &file,
        "struct Box { v: int }\nBox.pos(x: int) -> int = if x > 0 { 1 } else { 0 } test { (Box(v: 3), 2) -> 1 }",
    )?;
    let report = json(&dir.0, &["cover", "partial.zed", "--json"])?;
    assert!(
        report["functions"]
            .as_array()
            .unwrap()
            .iter()
            .any(|f| f["name"] == "Box.pos" && f["branch_percent"] == 50.0),
        "{report}"
    );
    Ok(())
}

#[test]
fn partial_property_shrinks_propagate_errors() -> Result<()> {
    let dir = Temp::new()?;
    let file = dir.0.join("partial.zed");
    for body in [
        "if x == 0 { #unknown } else { false }",
        "if x <= 0 { true } else { if x > 100000 { false } else { #unknown } }",
    ] {
        fs::write(&file, format!("prop_partial(x: int) = {body};"))?;
        let err = invoke(&dir.0, &["test", "partial.zed", "--seed", "5"], "", false)?;
        assert!(err.contains("expected bool"), "{err}");
    }
    fs::write(&file, "prop_huge(x: 18446744073709551616) = x == x;")?;
    assert!(
        invoke(&dir.0, &["test", "partial.zed"], "", false)?.contains("no signed 64-bit examples")
    );
    fs::write(&file, "add(a: int, b: int) = a+b test { 1 -> 3 }")?;
    assert!(!invoke(&dir.0, &["test", "partial.zed"], "", false)?.is_empty());
    Ok(())
}

#[test]
fn library_export_audit_and_missing_source_map() -> Result<()> {
    let mut unit = zed_driver::compile_source(
        "exports.zed",
        "f() = { m.stdout <- \"hi\"; 1 };\ng() = f();",
        Default::default(),
    )?;
    let mut library = unit.elaborated().context("library")?.module.clone();
    library.entry = None;
    assert!(zedc::bench_a9_audit_zir_ports(&library, &unit.interner) > 0);
    unit.sources = zed_span::SourceMap::new();
    assert!(zedc::bench_cover_probes(&unit).is_err());
    Ok(())
}

#[test]
fn declaration_revision_reuse_and_load_syntax_diagnostics() -> Result<()> {
    let dir = Temp::new()?;
    fs::write(dir.0.join("import.zed"), "import lib.{not_here};")?;
    let out = invoke(
        &dir.0,
        &["repl", "--json"],
        "x = 1;\nx + 3\nx = 1;\nx + 3\n:load import.zed\nimport lib.{a};\nx\n",
        true,
    )?;
    let rows: Vec<Value> = out
        .lines()
        .map(serde_json::from_str)
        .collect::<Result<_, _>>()?;
    assert_eq!(rows[3]["cached"], true, "{out}");
    assert_eq!(rows[4]["ok"], false);
    assert_eq!(rows[5]["ok"], false);
    assert_eq!(rows[6]["result"], "1");
    Ok(())
}
