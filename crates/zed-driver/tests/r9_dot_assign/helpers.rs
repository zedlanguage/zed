//! Shared helpers for the `R9-04/dot-assign-compiler` end-to-end driver suite.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::CheckConfig;
use zed_diag::Severity;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, OracleConfig, OracleReport,
    RunConfig, build_aot, compile_source_with_mode, inspect_elf64, run_jit,
    verify_differential_with_mode,
};
use zed_syntax::SyntaxMode;

pub type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

pub struct TempDir {
    pub path: std::path::PathBuf,
}

impl TempDir {
    pub fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!(
            "zed-r9-dot-assign-{tag}-{}-{seq}",
            std::process::id()
        ));
        fs::create_dir_all(&path)?;
        Ok(Self { path })
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

pub fn compile_dot(src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    assert_eq!(CheckConfig::default(), CheckConfig::UNIFORM_BLOCKS);
    assert_eq!(SyntaxMode::default(), SyntaxMode::Legacy);
    let cfg = CompileConfig {
        use_prelude: false,
        ..CompileConfig::default()
    };
    Ok(compile_source_with_mode(
        "r9_dot_assign.zed",
        src,
        cfg,
        SyntaxMode::DotAssign,
    )?)
}

pub fn diag_codes(unit: &CompiledUnit) -> Vec<&'static str> {
    unit.diagnostics
        .as_slice()
        .iter()
        .map(|d| d.code.as_str())
        .collect()
}

pub fn assert_has_error_code(src: &str, code: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_dot(src)?;
    let codes = diag_codes(&unit);
    assert!(
        unit.has_errors()
            && unit
                .diagnostics
                .as_slice()
                .iter()
                .any(|d| d.code.as_str() == code && d.severity == Severity::Error),
        "expected error `{code}`, got {codes:?} on:\n{src}"
    );
    Ok(unit)
}

pub fn assert_has_warning_code(src: &str, code: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_dot(src)?;
    let codes = diag_codes(&unit);
    assert!(
        !unit.has_errors()
            && unit
                .diagnostics
                .as_slice()
                .iter()
                .any(|d| d.code.as_str() == code && d.severity == Severity::Warning),
        "expected warning `{code}` with zero errors, got {codes:?} on:\n{src}"
    );
    Ok(unit)
}

pub fn apply_repair_and_verify_clean(
    src: &str,
    code: &str,
    repair_idx: usize,
) -> Result<String, Box<dyn Error>> {
    let unit = compile_dot(src)?;
    let diag = unit
        .diagnostics
        .as_slice()
        .iter()
        .find(|d| d.code.as_str() == code)
        .ok_or_else(|| format!("missing `{code}`; got {:?}", diag_codes(&unit)))?;
    let rep = diag
        .repairs
        .get(repair_idx)
        .ok_or_else(|| format!("missing repair[{repair_idx}] on `{code}`"))?;
    let mut edits: Vec<_> = rep.edits.iter().collect();
    edits.sort_by_key(|a| std::cmp::Reverse(a.span.start));
    let mut patched = src.to_owned();
    for e in edits {
        let s = e.span.start.0 as usize;
        let end = e.span.end.0 as usize;
        patched.replace_range(s..end, &e.replacement);
    }
    let clean = compile_dot(&patched)?;
    assert!(
        !clean.has_errors(),
        "repair[{repair_idx}] for `{code}` produced errors {:?} on:\n{patched}",
        diag_codes(&clean)
    );
    Ok(patched)
}

pub fn assert_four_way_parity(
    tag: &str,
    src: &str,
    expected_canonical: &str,
) -> Result<OracleReport, Box<dyn Error>> {
    let cfg = OracleConfig::default();
    let rep = verify_differential_with_mode(tag, src, &cfg, SyntaxMode::DotAssign)?;
    assert_eq!(rep.kernel_canonical, expected_canonical, "{tag} kernel");
    assert_eq!(rep.jit_pre_pe_canonical, expected_canonical, "{tag} pre-PE");
    assert_eq!(
        rep.jit_post_pe_canonical, expected_canonical,
        "{tag} post-PE"
    );
    assert_eq!(rep.aot_canonical, expected_canonical, "{tag} AOT ELF");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag} stripped AOT ELF {} >= 1 MB",
        rep.aot_size_bytes
    );
    assert!(rep.max_check_executions <= 1, "{tag} duplicate check");
    Ok(rep)
}

pub fn assert_aot_hygiene_and_zero_leaks(tag: &str, src: &str, expected: &str) -> TestRes {
    let unit = compile_dot(src)?;
    assert!(!unit.has_errors(), "{tag} errors: {:?}", diag_codes(&unit));
    let jit = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit.canonical, expected, "{tag} JIT canonical");
    assert_eq!(jit.live_objects, 0, "{tag} live_objects must be 0");
    let dir = TempDir::new(tag)?;
    let out_path = dir.path.join(format!("{tag}.elf"));
    let built = build_aot(&unit, &BuildConfig::new(&out_path))?;
    assert!(
        built.binary.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag} ELF {} >= 1 MB",
        built.binary.size_bytes
    );
    let bytes = fs::read(&built.binary.path)?;
    let elf = inspect_elf64(&bytes)?;
    let forbidden = ["zed_check", "zed_syntax", "zed_codegen", "cranelift"];
    for sym in &elf.defined {
        for bad in forbidden {
            assert!(
                !sym.name.contains(bad),
                "{tag} leaked compiler symbol `{}`",
                sym.name
            );
        }
    }
    Ok(())
}
