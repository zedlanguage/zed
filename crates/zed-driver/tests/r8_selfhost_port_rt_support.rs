//! Shared runtime differential test driver.
#![forbid(unsafe_code)]
use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RunConfig, build_aot, compile_source_with_mode, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, run_jit, verify_differential_with_mode,
    word_to_kernel,
};
use zed_kernel::Value;
use zed_rt::RtContext;
/// Result of a runtime verification test.
pub type TestRes = Result<(), Box<dyn Error>>;
/// Fallible result with a diagnostic suitable for the test runner.
pub type Res<T> = Result<T, Box<dyn Error>>;

/// Repository-relative directory containing the port.
pub const RT_DIR: &str = "zed/selfhost/rt";

/// Prime used by the Rust and Zed checksum reductions.
pub const CHECKSUM_MOD: i128 = 1_000_000_007;

/// Manifest for an isolated copy of the runtime.
pub const TEMP_MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"selfhost\";\n\
                             options = \"bootstrap, deterministic\";\n";

/// Extra imports for the 4-way checksum drivers.
pub const FOLD_HEADER: &str = "import rt.tests.probe_fold.{probe_fold};
";

/// Entry point for drivers whose functions are called directly.
pub const UNUSED_MAIN: &str = "\n/// Unused entry point.\nmain() -> int = 0;\n";

/// One Zed probe expression with the value computed by the Rust runtime.
pub struct Case {
    /// Zed expression returning the observation vector.
    pub expr: String,
    /// Expected ordered observations from the Rust runtime.
    pub want: Vec<i128>,
}

/// Pairs a probe call with the output computed by Rust.
pub fn case(expr: String, want: Vec<i128>) -> Case {
    Case { expr, want }
}

/// Owns an isolated workspace for the lifetime of a test.
pub struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Res<Self> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let name = format!("zed_r8_port_rt_core_{label}_{}_{id}", std::process::id());
        let dir = std::env::temp_dir().join(name);
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    /// Returns the temporary workspace directory.
    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Returns the source checkout containing this integration test.
pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// Returns every `.zed` file under `zed/selfhost/rt`, relative to that directory, sorted.
pub fn rt_files() -> Res<Vec<PathBuf>> {
    let root = repo_root().join(RT_DIR);
    let mut out = Vec::new();
    let mut stack = vec![root.clone()];
    while let Some(dir) = stack.pop() {
        for ent in fs::read_dir(&dir)? {
            let path = ent?.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().is_some_and(|e| e == "zed") {
                out.push(path.strip_prefix(&root)?.to_path_buf());
            }
        }
    }
    out.sort();
    Ok(out)
}

/// Copies the port and its shared hash dependency and writes the requested entry.
pub fn stage_selfhost_workspace(label: &str, entry_src: &str) -> Res<(TempDirGuard, PathBuf)> {
    let tmp = TempDirGuard::new(label)?;
    fs::write(tmp.path().join("zed.manifest"), TEMP_MANIFEST)?;
    for library in ["hash", "num", "span", "ds", "intern"] {
        let shared = tmp.path().join(library);
        fs::create_dir(&shared)?;
        for entry in fs::read_dir(repo_root().join("zed/selfhost").join(library))? {
            let entry = entry?;
            if entry.path().extension().is_some_and(|ext| ext == "zed") {
                fs::copy(entry.path(), shared.join(entry.file_name()))?;
            }
        }
    }
    for rel in rt_files()? {
        let dst = tmp.path().join("rt").join(&rel);
        fs::create_dir_all(dst.parent().ok_or("no parent")?)?;
        fs::copy(repo_root().join(RT_DIR).join(&rel), dst)?;
    }
    let entry = tmp.path().join("entry.zed");
    fs::write(&entry, entry_src)?;
    Ok((tmp, entry))
}

/// Selects dot-assign syntax for workspace resolution.
pub fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    }
}

/// Resolves and links the entry with all imported production modules.
pub fn link_staged_entry(label: &str, entry_src: &str) -> Res<String> {
    let (_tmp, entry) = stage_selfhost_workspace(label, entry_src)?;
    let ws = load_workspace_from_file(&entry, &dot_pkg_config())?;
    let diags = render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain);
    if ws.has_errors() {
        return Err(diags.into());
    }
    Ok(link_workspace_to_source(&ws))
}

/// Builds a driver from [header] plus one `case_<i>()` function per case and [main].
pub fn driver_src(header: &str, cases: &[Case], main: &str) -> String {
    let mut src = header.to_owned();
    for (i, c) in cases.iter().enumerate() {
        let _ = write!(
            src,
            "\n/// Differential case {i}.\ncase_{i}() -> [int] {{\n  {}\n}}\n",
            c.expr
        );
    }
    src + main
}

/// Compiles linked source in `DotAssign` mode and asserts zero errors and zero warnings.
pub fn compile_clean(tag: &str, linked: &str) -> Res<CompiledUnit> {
    let unit = compile_source_with_mode(tag, linked, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] compile errors/warnings:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

/// Owns the checked unit and native JIT functions.
pub struct JitHarness {
    pub(crate) unit: CompiledUnit,
    pub(crate) jit: JitModule,
}

impl JitHarness {
    /// Stages an entry and compiles its reachable workspace.
    pub fn compile(tag: &str, entry_src: &str) -> Res<Self> {
        let linked = link_staged_entry(tag, entry_src)?;
        Self::from_linked(tag, &linked)
    }

    /// Compiles previously linked source, including a workspace containing a test mutation.
    pub fn from_linked(tag: &str, linked: &str) -> Res<Self> {
        let unit = compile_clean(tag, linked)?;
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { unit, jit })
    }

    /// Calls the zero-argument function [fn_name] and asserts the heap is empty afterward.
    pub fn call0(&self, fn_name: &str) -> Res<Value> {
        let sym = self.unit.interner.get(fn_name);
        let sym = sym.ok_or_else(|| format!("missing JIT symbol `{fn_name}`"))?;
        let mut ctx = RtContext::default();
        let out = self.jit.call_by_name_owned(sym, &mut ctx, &[])?;
        let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
        ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
        assert_eq!(ctx.heap.live_objects(), 0, "[{fn_name}] leaked RtHeap");
        Ok(val)
    }
}

/// Extracts an exact integer from an interpreter value.
pub fn expect_int(val: &Value) -> Res<i128> {
    match val {
        Value::Int(n) => Ok(n.to_i128().ok_or("int out of i128 range")?),
        other => Err(format!("expected Int, got {other:?}").into()),
    }
}

/// Returns the elements of an array or tuple.
pub fn expect_items(val: &Value) -> Res<&[Value]> {
    match val {
        Value::Tuple(items) => Ok(items.as_slice()),
        other => Err(format!("expected Tuple/Array, got {other:?}").into()),
    }
}

/// Compares a complete observation vector and reports the exact failing probe.
pub fn compare_observations(tag: &str, c: &Case, got: &[i128]) -> TestRes {
    if got != c.want {
        return Err(format!("[{tag}] {} expected {:?}, observed {got:?}", c.expr, c.want).into());
    }
    Ok(())
}

/// Compiles all [cases] into one JIT driver and compares each result with the Rust value.
pub fn run_jit_cases(tag: &str, header: &str, cases: &[Case]) -> TestRes {
    let src = driver_src(header, cases, UNUSED_MAIN);
    let j = JitHarness::compile(tag, &src)?;
    for (i, c) in cases.iter().enumerate() {
        let got = j.call0(&format!("case_{i}"))?;
        let ints = expect_items(&got)?
            .iter()
            .map(expect_int)
            .collect::<Res<Vec<_>>>()?;
        compare_observations(tag, c, &ints)?;
    }
    Ok(())
}

/// Rust side of the Zed `probe_fold` checksum.
pub fn checksum(cases: &[Case]) -> i128 {
    cases.iter().fold(7, |h, c| {
        c.want.iter().fold(h, |acc, x| {
            (acc * 31 + x.rem_euclid(CHECKSUM_MOD)).rem_euclid(CHECKSUM_MOD)
        })
    })
}

/// Builds a 4-way driver whose `main` folds every case into one checksum.
pub fn four_way_src(header: &str, cases: &[Case]) -> String {
    let mut body = String::from("7");
    for i in 0..cases.len() {
        body = format!("probe_fold({body}, case_{i}())");
    }
    let main = format!("\n/// Folds every case into one checksum.\nmain() -> int = {body};\n");
    driver_src(&(header.to_owned() + FOLD_HEADER), cases, &main)
}

/// Checks the size, symbol table, debug sections and runtime search paths.
pub fn audit_stripped_elf(tag: &str, elf: &[u8]) -> TestRes {
    let max = MAX_STANDALONE_AOT_BYTES;
    let audit = check_standalone_elf(elf, COMPILER_SYMBOL_DENYLIST, Some(max))?;
    let size = audit.total_bytes;
    eprintln!(
        "{tag}: stripped={size} bytes, debug={} bytes",
        audit.debug_bytes
    );
    assert!(size < max, "[{tag}] stripped AOT ELF {size} B >= 1 MB");
    assert_eq!(audit.debug_bytes, 0, "[{tag}] retained debug bytes");
    assert!(
        extract_elf_rpaths(elf)?.is_empty(),
        "[{tag}] unexpected RPATH/RUNPATH"
    );
    Ok(())
}

/// Compares all four execution tiers and checks the emitted binary and runtime heap.
pub fn assert_four_way_and_aot_under_1mb(tag: &str, entry_src: &str, expected: &str) -> TestRes {
    let linked = link_staged_entry(tag, entry_src)?;
    let rep = verify_differential_with_mode(tag, &linked, &OracleConfig::default(), DotAssign)?;
    let (pre, post) = (&rep.jit_pre_pe_canonical, &rep.jit_post_pe_canonical);
    let outs = [&rep.kernel_canonical, pre, post, &rep.aot_canonical];
    // kernel == pre-PE JIT == post-PE JIT == AOT == the Rust-computed value.
    assert!(
        outs.iter().all(|o| *o == expected),
        "[{tag}] 4-way mismatch: {outs:?}"
    );
    assert!(rep.max_check_executions <= 1);
    let aot = rep.aot_size_bytes;
    assert!(
        aot < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] AOT {aot} B >= 1 MB"
    );
    let unit = compile_clean(tag, &linked)?;
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, expected);
    assert_eq!(jit_out.live_objects, 0, "[{tag}] leaked RtHeap");
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.path().join("aot_bin")))?;
    audit_stripped_elf(tag, &fs::read(&built.binary.path)?)
}

/// Imports only the entrypoints used in this set of differential cases.
pub fn header(cases: &[Case]) -> String {
    let probes: std::collections::BTreeSet<_> = cases
        .iter()
        .flat_map(|case| {
            case.expr
                .split(|c: char| !c.is_ascii_alphanumeric() && c != '_')
        })
        .filter(|name| name.starts_with("probe_"))
        .collect();
    probes
        .into_iter()
        .map(|p| format!("import rt.tests.{p}.{{{p}}};\n"))
        .collect()
}

/// Runs one independently linked group of Rust differential fixtures.
pub fn four_way(tag: &str, cases: &[Case]) -> TestRes {
    assert!(!cases.is_empty());
    let expected = format!("int:{}", checksum(cases));
    assert_four_way_and_aot_under_1mb(tag, &four_way_src(&header(cases), cases), &expected)
}
