//! Compile the published curriculum and exercise the exact binaries delivered to the editor.
#![forbid(unsafe_code)]

#[path = "../../zedc/tests/common/mod.rs"]
mod json;

use json::{JsonVal, parse_json};
use std::{
    collections::BTreeSet,
    error::Error,
    fs,
    path::{Path, PathBuf},
    process::Command,
};
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, check_standalone_elf,
    wasm::{WasmHost, compile_wasm},
};
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    RunConfig, SyntaxMode, build_aot, compile_source_with_mode, compile_workspace_file,
    inspect_elf64, run_jit, verify_differential_with_mode,
};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

fn site() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../docs/site")
}

struct Work(PathBuf);
impl Drop for Work {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn temporary(tag: &str) -> Result<Work> {
    let dir = std::env::temp_dir().join(format!("zed-site-{tag}-{}", std::process::id()));
    fs::create_dir(&dir)?;
    Ok(Work(dir))
}

fn output(cmd: &mut Command) -> Result<String> {
    let out = cmd.output()?;
    assert!(
        out.status.success(),
        "{cmd:?}\n{}\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    Ok(String::from_utf8(out.stdout)?.trim().to_owned())
}

fn read_json(path: &Path) -> Result<JsonVal> {
    Ok(parse_json(&fs::read_to_string(path)?)?)
}

fn array<'a>(obj: &'a JsonVal, field: &str) -> Result<&'a [JsonVal]> {
    Ok(obj
        .field(field)
        .and_then(JsonVal::as_array)
        .ok_or_else(|| field.to_owned())?)
}

fn string<'a>(obj: &'a JsonVal, key: &str) -> Result<&'a str> {
    Ok(obj
        .field(key)
        .and_then(JsonVal::as_str)
        .ok_or_else(|| key.to_owned())?)
}

#[derive(Eq, Ord, PartialEq, PartialOrd)]
struct Example {
    module: String,
    source: String,
    canonical: String,
    variant: bool,
}

fn collect(entry: &JsonVal, key: &str, all: &mut BTreeSet<Example>) -> Result<()> {
    if string(entry, "mode")? == "expected_error" {
        return Ok(());
    }
    assert_eq!(string(entry, "mode")?, "executable");
    all.insert(Example {
        module: string(entry, "wasm")?.to_owned(),
        source: string(entry, key)?.to_owned(),
        canonical: string(entry, "expectedOutput")?.to_owned(),
        variant: key == "tryCode",
    });
    Ok(())
}

fn curriculum() -> Result<BTreeSet<Example>> {
    let mut all = BTreeSet::new();
    let index = read_json(&site().join("pages/index.json"))?;
    let mut pages = BTreeSet::new();
    for item in array(&index, "pages")? {
        pages.insert(format!("{}.json", string(item, "id")?));
    }
    for file in fs::read_dir(site().join("pages"))? {
        let file = file?;
        if file.file_name() == "index.json" {
            continue;
        }
        assert!(
            pages.remove(
                &file
                    .file_name()
                    .into_string()
                    .map_err(|_| "invalid filename")?
            )
        );
        let page = read_json(&file.path())?;
        for ex in array(&page, "examples")? {
            collect(ex, "code", &mut all)?;
        }
        for exp in array(&page, "experiments")? {
            collect(exp, "tryCode", &mut all)?;
        }
    }
    assert!(pages.is_empty());
    for tier in array(&read_json(&site().join("toc.json"))?, "tiers")? {
        for topic in array(tier, "topics")? {
            collect(
                topic.field("example").ok_or("no example")?,
                "code",
                &mut all,
            )?;
            collect(
                topic.field("experiment").ok_or("no experiment")?,
                "tryCode",
                &mut all,
            )?;
        }
    }
    all.insert(Example {
        module: "quantize".into(),
        source: fs::read_to_string(site().join("wasm/quantize.zed"))?,
        canonical: "int:0".into(),
        variant: false,
    });
    Ok(all)
}

fn compile(ex: &Example, work: &Path) -> Result<Vec<u8>> {
    let file = work.join(format!("{}.zed", ex.module));
    fs::write(&file, &ex.source)?;
    let ws = compile_workspace_file(
        &file,
        PackageConfig {
            syntax_mode: SyntaxMode::DotAssign,
            ..PackageConfig::default()
        },
    )?;
    assert_eq!(ws.diagnostics.warning_count(), 0, "{}", ex.module);
    let u = ws.require_compiled()?;
    Ok(compile_wasm(
        &u.elaborated().ok_or("no ZIR")?.module,
        &u.interner,
        u.atoms,
        WasmHost::Standalone,
    )?)
}

fn check_asset(ex: &Example, bytes: &[u8]) -> Result<()> {
    let mut asset = fs::read(site().join("wasm").join(format!("{}.wasm", ex.module)))?;
    if ex.variant {
        let marker = b"dial:";
        let mut offsets = asset
            .windows(marker.len())
            .enumerate()
            .filter(|(_, s)| *s == marker);
        let at = offsets.next().ok_or("missing input field")?.0 + marker.len();
        assert!(offsets.next().is_none());
        let (_, literal) = ex
            .source
            .split_once("\"dial:")
            .ok_or("missing input literal")?;
        let digit = literal.as_bytes()[0];
        assert!(digit.is_ascii_digit());
        asset[at] = digit;
    }
    assert_eq!(bytes, asset, "{}: rebuild the published module", ex.module);
    Ok(())
}

fn engines(path: &Path, expected: &str) -> Result<()> {
    let wt = output(
        Command::new("wasmtime")
            .args(["run", "--invoke", "main"])
            .arg(path),
    )?;
    let node = output(Command::new("node").args(["--input-type=module","-e",
        "import fs from 'node:fs'; const {instance}=await WebAssembly.instantiate(fs.readFileSync(process.argv[1])); console.log(String(instance.exports.main()));"
    ]).arg(path))?;
    assert_eq!(format!("int:{wt}"), expected);
    assert_eq!(node, wt);
    Ok(())
}

fn native(ex: &Example, work: &Path, wasm_size: usize) -> Result<()> {
    let mode = SyntaxMode::DotAssign;
    let report =
        verify_differential_with_mode(&ex.module, &ex.source, &OracleConfig::default(), mode)?;
    for canonical in [
        &report.kernel_canonical,
        &report.jit_pre_pe_canonical,
        &report.jit_post_pe_canonical,
        &report.aot_canonical,
    ] {
        assert_eq!(canonical, &ex.canonical);
    }
    let unit = compile_source_with_mode("lesson.zed", &ex.source, CompileConfig::default(), mode)?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    assert_eq!(run_jit(&unit, &RunConfig::default(), None)?.live_objects, 0);
    let built = build_aot(&unit, &BuildConfig::new(work.join(&ex.module)))?;
    let elf = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    let info = inspect_elf64(&elf)?;
    for name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        assert!(
            !COMPILER_SYMBOL_DENYLIST
                .iter()
                .any(|bad| name.contains(bad)),
            "{name}"
        );
    }
    assert_eq!(output(&mut Command::new(&built.binary.path))?, ex.canonical);
    eprintln!(
        "{} {} ELF={} Wasm={}",
        ex.module,
        ex.canonical,
        elf.len(),
        wasm_size
    );
    Ok(())
}

#[test]
fn every_published_program_matches_compiler_and_both_engines() -> Result<()> {
    let work = temporary("curriculum")?;
    let mut audited = BTreeSet::new();
    for ex in curriculum()? {
        let bytes = compile(&ex, &work.0)?;
        check_asset(&ex, &bytes)?;
        let wasm = work.0.join("fresh.wasm");
        fs::write(&wasm, &bytes)?;
        engines(&wasm, &ex.canonical)?;
        if !ex.variant
            && matches!(
                ex.module.as_str(),
                "blocks-shadowing-and-forms"
                    | "overview-score-pipeline"
                    | "frames-fib-window"
                    | "units-affine-kelvin"
            )
        {
            native(&ex, &work.0, bytes.len())?;
            audited.insert(ex.module);
        }
    }
    assert_eq!(audited.len(), 4);
    Ok(())
}

#[test]
fn node_site_suites() -> Result<()> {
    for (suite, sentinel) in [
        ("tests/verify_site.mjs", "ZED_DOCS_VERIFY_JSON="),
        (
            "visualizers/test_visualizers.mjs",
            "ALL_DOCS_VISUALIZER_TESTS_PASS",
        ),
        (
            "runtime/test_reactive_runner.mjs",
            "REACTIVE_RUNNER_TESTS_OK",
        ),
        (
            "runtime/test_reactive_regressions.mjs",
            "REACTIVE_REGRESSIONS_OK",
        ),
        ("test_workbench.mjs", "WORKBENCH_TESTS_OK"),
        ("runtime/bench_wave_scaling.mjs", "WAVE_SCALING_JSON="),
    ] {
        assert!(output(Command::new("node").arg(site().join(suite)))?.contains(sentinel));
    }
    Ok(())
}

#[test]
fn verifier_and_diagnostic_examples_use_the_published_dialect() -> Result<()> {
    let mode = SyntaxMode::DotAssign;
    let verifier = fs::read_to_string(site().join("tests/doc_verify.zed"))?;
    let unit =
        compile_source_with_mode("doc_verify.zed", &verifier, CompileConfig::default(), mode)?;
    assert!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let verified = run_jit(&unit, &RunConfig::default(), None)?;
    assert!(verified.canonical.starts_with("int:") && verified.canonical != "int:-999");
    assert_eq!(verified.live_objects, 0);
    for file in fs::read_dir(site().join("pages"))? {
        let page = read_json(&file?.path())?;
        if page.field("experiments").is_none() {
            continue;
        }
        for demo in array(&page, "experiments")? {
            if string(demo, "mode")? != "expected_error" {
                continue;
            }
            let unit = compile_source_with_mode(
                string(demo, "id")?,
                string(demo, "tryCode")?,
                CompileConfig::default(),
                mode,
            )?;
            let expected = string(demo, "expectedErrorCode")?;
            assert!(
                unit.has_errors()
                    && unit
                        .diagnostics
                        .as_slice()
                        .iter()
                        .any(|d| d.code.as_str() == expected),
                "{expected}: {}",
                unit.render_diagnostics(DiagFormat::Plain)
            );
        }
    }
    Ok(())
}

#[test]
fn node_differential_driver() -> Result<()> {
    let work = temporary("driver")?;
    let input = work.0.join("wave.json");
    fs::write(
        &input,
        r##"[{"program":"@reactive s = 2;\ny = s * 3;\ny","profile":"#balanced","waveRoot":"s","waves":[5]}]"##,
    )?;
    let result = parse_json(&output(
        Command::new("node")
            .arg(site().join("runtime/diff_driver.mjs"))
            .stdin(fs::File::open(input)?),
    )?)?;
    let case = result
        .as_array()
        .and_then(|items| items.first())
        .ok_or("missing result")?;
    assert_eq!(string(case, "initOutput")?, "int:6");
    let wave = array(case, "waves")?.first().ok_or("missing wave")?;
    assert_eq!(string(wave, "output")?, "int:15");
    Ok(())
}
