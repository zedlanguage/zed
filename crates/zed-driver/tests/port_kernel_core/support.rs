//! Shared test harness for the pure-Zed `zed/selfhost/kernel` core port.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;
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

/// Result of a kernel-core verification test.
pub type TestRes = Result<(), Box<dyn Error>>;
/// Fallible helper result.
pub type Res<T> = Result<T, Box<dyn Error>>;

/// Repository-relative directory containing the kernel core port.
pub const KERNEL_DIR: &str = "zed/selfhost/kernel";

/// Prime used by both Rust and Zed checksum reductions.
pub const CHECKSUM_MOD: i128 = 1_000_000_007;

/// Manifest written into every isolated staged workspace.
pub const TEMP_MANIFEST: &str = "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ncprefix = \"selfhost\";\n\
                                 options = \"bootstrap, deterministic\";\n";

/// Checksum folder import added to 4-way drivers.
pub const FOLD_HEADER: &str = "import kernel.tests.probe_fold.{probe_fold};\n";

/// Unused entry point for multi-case JIT drivers.
pub const UNUSED_MAIN: &str = "\n/// Unused entry point.\nmain() -> int = 0;\n";

/// One Zed probe expression paired with its Rust `zed-kernel` oracle observation vector.
pub struct Case {
    /// Zed expression evaluating to `[int]`.
    pub expr: String,
    /// Ordered observations computed directly by Rust `zed-kernel`.
    pub want: Vec<i128>,
}

/// Pairs a Zed probe expression with the Rust oracle output.
pub fn case(expr: String, want: Vec<i128>) -> Case {
    Case { expr, want }
}

/// Renders an `i64` as a valid Zed integer literal (`i64::MIN` needs subtraction).
pub fn zl(v: i64) -> String {
    if v == i64::MIN {
        "(-9223372036854775807 - 1)".to_owned()
    } else {
        v.to_string()
    }
}

/// Renders [s] as a Zed string literal using `\u{..}` escapes outside printable ASCII.
pub fn zs(s: &str) -> String {
    let esc = |c: char| match c {
        ' '..='~' if c != '"' && c != '\\' => c.to_string(),
        _ => format!("\\u{{{:x}}}", c as u32),
    };
    format!("\"{}\"", s.chars().map(esc).collect::<String>())
}

/// Renders a slice of `i64` values as a Zed `[int]` literal.
pub fn zlist(xs: &[i64]) -> String {
    let parts: Vec<String> = xs.iter().map(|&x| zl(x)).collect();
    format!("[{}]", parts.join(", "))
}

/// Converts a slice of integer-convertible values into `Vec<i128>`.
pub fn i128s<T: Into<i128> + Copy>(xs: &[T]) -> Vec<i128> {
    xs.iter().map(|&x| x.into()).collect()
}

/// Encodes a UTF-8 string identically to `probe_str_bytes` (unsigned bytes + `-1`).
pub fn str_bytes_obs(s: &str) -> Vec<i128> {
    let mut out = i128s(s.as_bytes());
    out.push(-1);
    out
}

/// Owns a unique temporary directory removed on drop.
pub struct TempDirGuard(PathBuf);

impl TempDirGuard {
    /// Creates a fresh temporary directory tagged with [label].
    pub fn new(label: &str) -> Res<Self> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let name = format!(
            "zed_r8_port_kernel_core_{label}_{}_{id}",
            std::process::id()
        );
        let dir = std::env::temp_dir().join(name);
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    /// Returns the canonical temporary directory path.
    pub fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Returns the repository root containing this integration test crate.
pub fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// Recursively collects sorted relative `.zed` file paths under [root].
pub fn walk_zed_files(root: &Path) -> Res<Vec<PathBuf>> {
    let mut out = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        for ent in fs::read_dir(&dir)? {
            let path = ent?.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().is_some_and(|e| e == "zed") {
                out.push(path.strip_prefix(root)?.to_path_buf());
            }
        }
    }
    out.sort();
    Ok(out)
}

/// Returns every `.zed` file under `zed/selfhost/kernel`, relative to that directory, sorted.
pub fn kernel_files() -> Res<Vec<PathBuf>> {
    walk_zed_files(&repo_root().join(KERNEL_DIR))
}

/// Recursively copies all `.zed` files under [src_root] into [dst_root].
fn copy_zed_tree(src_root: &Path, dst_root: &Path) -> TestRes {
    for rel in walk_zed_files(src_root)? {
        let dst = dst_root.join(&rel);
        fs::create_dir_all(dst.parent().ok_or("missing parent dir")?)?;
        fs::copy(src_root.join(&rel), dst)?;
    }
    Ok(())
}

/// Stages an isolated selfhost workspace containing `hash`, `num`, `span`, `ds`, `intern`, `kernel`,
/// and the generated `entry.zed`.
pub fn stage_selfhost_workspace(label: &str, entry_src: &str) -> Res<(TempDirGuard, PathBuf)> {
    let tmp = TempDirGuard::new(label)?;
    fs::write(tmp.path().join("zed.manifest"), TEMP_MANIFEST)?;
    let selfhost = repo_root().join("zed/selfhost");
    for lib in ["hash", "num", "span", "ds", "intern", "kernel"] {
        copy_zed_tree(&selfhost.join(lib), &tmp.path().join(lib))?;
    }
    let entry = tmp.path().join("entry.zed");
    fs::write(&entry, entry_src)?;
    Ok((tmp, entry))
}

/// Selects `DotAssign` syntax mode for workspace loading.
pub fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    }
}

/// Resolves and links [entry_src] against all imported selfhost modules.
pub fn link_staged_entry(label: &str, entry_src: &str) -> Res<String> {
    let (_tmp, entry) = stage_selfhost_workspace(label, entry_src)?;
    let ws = load_workspace_from_file(&entry, &dot_pkg_config())?;
    let diags = render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain);
    if ws.has_errors() {
        return Err(diags.into());
    }
    Ok(link_workspace_to_source(&ws))
}

/// Builds a driver source containing [header], one `case_<i>()` per case, and [main].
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

/// Compiles linked source in `DotAssign` mode, asserting zero errors and zero warnings.
pub fn compile_clean(tag: &str, linked: &str) -> Res<CompiledUnit> {
    let unit = compile_source_with_mode(tag, linked, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] compile errors/warnings:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

/// Owns a compiled unit and Cranelift JIT module.
pub struct JitHarness {
    /// Compiled unit metadata and interner.
    pub unit: CompiledUnit,
    /// Native JIT module.
    pub jit: JitModule,
}

impl JitHarness {
    /// Stages and compiles [entry_src] in `DotAssign` mode.
    pub fn compile(tag: &str, entry_src: &str) -> Res<Self> {
        let linked = link_staged_entry(tag, entry_src)?;
        Self::from_linked(tag, &linked)
    }

    /// Compiles already-linked Zed source into a native JIT module.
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

    /// Calls zero-arg JIT function [fn_name] and asserts `live_objects() == 0`.
    pub fn call0(&self, fn_name: &str) -> Res<Value> {
        let sym = self
            .unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing JIT symbol `{fn_name}`"))?;
        let mut ctx = RtContext::default();
        let out = self.jit.call_by_name_owned(sym, &mut ctx, &[])?;
        let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
        ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
        assert_eq!(ctx.heap.live_objects(), 0, "[{fn_name}] leaked RtHeap");
        Ok(val)
    }
}

/// Extracts an `i128` from a kernel `Value::Int`.
pub fn expect_int(val: &Value) -> Res<i128> {
    match val {
        Value::Int(n) => Ok(n.to_i128().ok_or("int out of i128 range")?),
        other => Err(format!("expected Int, got {other:?}").into()),
    }
}

/// Extracts slice elements from a kernel `Value::Tuple`.
pub fn expect_items(val: &Value) -> Res<&[Value]> {
    match val {
        Value::Tuple(items) => Ok(items.as_slice()),
        other => Err(format!("expected Tuple/Array, got {other:?}").into()),
    }
}

/// Compares observed `[i128]` against expected Rust oracle observations.
pub fn compare_observations(tag: &str, c: &Case, got: &[i128]) -> TestRes {
    if got != c.want {
        let first_diff = got
            .iter()
            .zip(&c.want)
            .position(|(a, b)| a != b)
            .unwrap_or_else(|| got.len().min(c.want.len()));
        return Err(format!(
            "[{tag}] {} mismatch at idx {first_diff} (got len {}, want len {}): got {:?}, want {:?}",
            c.expr,
            got.len(),
            c.want.len(),
            &got[first_diff..got.len().min(first_diff + 12)],
            &c.want[first_diff..c.want.len().min(first_diff + 12)],
        )
        .into());
    }
    Ok(())
}

/// Runs every case in one compiled JIT driver and asserts bit-exact parity.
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

/// Rust-side mirror of `kernel.tests.probe_fold.probe_fold`.
pub fn checksum(cases: &[Case]) -> i128 {
    cases.iter().fold(7, |h, c| {
        c.want.iter().fold(h, |acc, x| {
            (acc * 31 + x.rem_euclid(CHECKSUM_MOD)).rem_euclid(CHECKSUM_MOD)
        })
    })
}

/// Builds a 4-way driver folding every case into one checksum integer.
pub fn four_way_src(header: &str, cases: &[Case]) -> String {
    let mut body = String::from("7");
    for i in 0..cases.len() {
        body = format!("probe_fold({body}, case_{i}())");
    }
    let main = format!("\n/// Folds every case into one checksum.\nmain() -> int = {body};\n");
    driver_src(&(header.to_owned() + FOLD_HEADER), cases, &main)
}

/// Audits a stripped standalone AOT ELF (`< 1 MB`, `0` compiler symbols, `0` debug bytes, `0` rpaths).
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

/// Verifies 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`)
/// plus `live_objects() == 0`.
pub fn assert_four_way_and_aot_under_1mb(tag: &str, entry_src: &str, expected: &str) -> TestRes {
    let linked = link_staged_entry(tag, entry_src)?;
    let rep = verify_differential_with_mode(tag, &linked, &OracleConfig::default(), DotAssign)?;
    let outs = [
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    ];
    assert!(
        outs.iter().all(|o| *o == expected),
        "[{tag}] 4-way mismatch: {outs:?} vs {expected}"
    );
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] AOT {} B >= 1 MB",
        rep.aot_size_bytes
    );
    let unit = compile_clean(tag, &linked)?;
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, expected);
    assert_eq!(jit_out.live_objects, 0, "[{tag}] leaked RtHeap");
    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.path().join("aot_bin")))?;
    audit_stripped_elf(tag, &fs::read(&built.binary.path)?)
}

/// Runs a 4-way differential parity check over [cases] under [header].
pub fn four_way(tag: &str, header: &str, cases: &[Case]) -> TestRes {
    assert!(!cases.is_empty());
    let expected = format!("int:{}", checksum(cases));
    assert_four_way_and_aot_under_1mb(tag, &four_way_src(header, cases), &expected)
}

/// Injects one exact source mutation in `kernel/<file>` and asserts the differential check catches it.
pub fn mutated_case(
    tag: &str,
    header: &str,
    file: &str,
    from: &str,
    to: &str,
    c: Case,
) -> Res<(Vec<i128>, Vec<i128>)> {
    let src = driver_src(header, std::slice::from_ref(&c), UNUSED_MAIN);
    let (dir, entry) = stage_selfhost_workspace(tag, &src)?;
    let path = dir.path().join("kernel").join(file);
    let original = fs::read_to_string(&path)?;
    assert_eq!(
        original.matches(from).count(),
        1,
        "[{tag}] mutation target must match uniquely in {file}"
    );
    fs::write(&path, original.replace(from, to))?;
    let ws = load_workspace_from_file(&entry, &dot_pkg_config())?;
    assert!(!ws.has_errors(), "[{tag}] mutated workspace failed to load");
    let j = JitHarness::from_linked(tag, &link_workspace_to_source(&ws))?;
    let observed = j.call0("case_0")?;
    let values = expect_items(&observed)?
        .iter()
        .map(expect_int)
        .collect::<Res<Vec<_>>>()?;
    let Err(mismatch) = compare_observations(tag, &c, &values) else {
        return Err(format!("[{tag}] mutation in {file} escaped differential check").into());
    };
    eprintln!("detected kernel source mutation ({file}): {mismatch}");
    Ok((values, c.want))
}

/// Collects probe module import lines for a slice of `(module, fn_name)` pairs.
pub fn probe_header(items: &[(&str, &str)]) -> String {
    let mut by_mod: std::collections::BTreeMap<&str, BTreeSet<&str>> =
        std::collections::BTreeMap::new();
    for &(m, f) in items {
        by_mod.entry(m).or_default().insert(f);
    }
    let mut out = String::new();
    for (m, fns) in by_mod {
        let joined = fns.into_iter().collect::<Vec<_>>().join(", ");
        let _ = writeln!(out, "import kernel.tests.{m}.{{{joined}}};");
    }
    out
}
