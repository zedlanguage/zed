//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT
//! == stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` host rpaths,
//! `live_objects() == 0`) and fail-closed driver compilation checks covering all 4
//! documented refinement-type surface forms (`R9-04c` Bucket `A3`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel, emit_module_object,
    link_executable,
};
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig,
    compile_source_with_mode, format_source_verified, inspect_elf64, run_jit, verify_differential,
    verify_differential_with_mode,
};
use zed_syntax::SyntaxMode;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_04c_a3_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn assert_4way_elf(tag: &str, src: &str, mode: SyntaxMode, expected: &str) -> TestRes {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), mode)?;
    assert!(
        !unit.has_errors(),
        "[{tag}/{mode:?}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit.live_objects, 0, "[{tag}] RtHeap leak");
    assert_eq!(jit.canonical, expected);

    let rep = if mode == SyntaxMode::Legacy {
        verify_differential(tag, src, &OracleConfig::default())?
    } else {
        verify_differential_with_mode(tag, src, &OracleConfig::default(), mode)?
    };
    assert_eq!(rep.kernel_canonical, expected);
    assert_eq!(rep.jit_pre_pe_canonical, expected);
    assert_eq!(rep.jit_post_pe_canonical, expected);
    assert_eq!(rep.aot_canonical, expected);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let res = unit.residual().ok_or("missing residual")?;
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    assert!(
        !extract_elf_symbol_records(&obj.bytes)?.is_empty()
            && extract_elf_rpaths(&obj.bytes)?.is_empty()
    );

    let tmp = TempDirGuard::new(tag)?;
    let mut lcfg = LinkConfig::new(tmp.path().join(tag));
    lcfg.strip = true;
    let linked = link_executable(&obj, &lcfg)?;
    assert!(
        linked.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] ELF size {} >= {}",
        linked.size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    let elf = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(!low.contains(bad), "[{tag}] leaked compiler symbol `{sym}`");
        }
    }
    assert!(extract_elf_rpaths(&elf)?.is_empty());
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success());
    assert_eq!(String::from_utf8(out.stdout)?.trim(), expected);
    Ok(())
}

#[test]
fn all_four_refinement_forms_pass_4way_differential_parity_in_both_modes() -> TestRes {
    let src_legacy = r#"
struct Point { x: f64[finite], y: f64[finite] }
struct Circle { center: Point, r: f64[> 0.0] }

type ShortLabel = Utf8String[len 1..=80];
type SmallNums = [int][len 1..=16];
type Even = (x: int where x mod 2 == 0);
type RawLine = (s: Utf8String where !s.contains("\n"));

score(
  c: Circle,
  tag: ShortLabel,
  xs: SmallNums,
  step: Even,
  line: RawLine,
  limit: int[x <= 5],
) -> int {
  local base = if c.r > 1.0 { step + limit } else { 0 };
  base + len(tag) + len(xs) + len(line)
}

main() -> int {
  local p = Point(x: 1.0, y: 2.0);
  local c = Circle(center: p, r: 2.5);
  score(c: c, tag: "zed", xs: [10, 20, 30], step: 4, line: "clean", limit: 5)
}
"#;
    let src_dot = src_legacy.replace("local ", "");
    let formatted = format_source_verified("a3.zed", &src_dot)
        .map_err(|e| format!("format_source_verified: {e}"))?
        .formatted;
    assert!(formatted.contains("f64[finite]"));
    assert!(formatted.contains("f64[> 0.0]"));
    assert!(formatted.contains("Utf8String[len 1..=80]"));
    assert!(formatted.contains("(x: int where x mod 2 == 0)"));
    assert!(formatted.contains("(s: Utf8String where !s.contains(\"\\n\"))"));

    // 4 + 5 + 3 + 3 + 5 = 20
    assert_4way_elf("a3_legacy", src_legacy, SyntaxMode::Legacy, "int:20")?;
    assert_4way_elf("a3_dot", &src_dot, SyntaxMode::DotAssign, "int:20")?;
    Ok(())
}

fn assert_driver_rejects(tag: &str, src_legacy: &str, expected_code: &str) -> TestRes {
    let src_dot = src_legacy.replace("local ", "");
    for (mode, src) in [
        (SyntaxMode::Legacy, src_legacy),
        (SyntaxMode::DotAssign, src_dot.as_str()),
    ] {
        let unit = compile_source_with_mode(tag, src, CompileConfig::default(), mode)?;
        assert!(
            unit.has_errors(),
            "[{tag}/{mode:?}] expected compile error for invalid refinement `{src}`"
        );
        let codes: Vec<&str> = unit
            .staged
            .typed
            .diags
            .as_slice()
            .iter()
            .map(|d| d.code.as_str())
            .collect();
        assert!(
            codes.contains(&expected_code),
            "[{tag}/{mode:?}] expected `{expected_code}`, got {codes:?}"
        );
    }
    Ok(())
}

#[test]
fn driver_compile_rejects_violations_across_all_four_refinement_forms() -> TestRes {
    let bad_cases = [
        (
            "open_cmp",
            "main() -> int { local x: f64[> 0.0] = 0.0; 0 }\n",
            "E_TYPE_MISMATCH",
        ),
        (
            "finite_nan",
            "main() -> int { local x: f64[finite] = 0.0 / 0.0; 0 }\n",
            "E_TYPE_MISMATCH",
        ),
        (
            "str_len",
            "main() -> int { local s: Utf8String[len 1..=80] = \"\"; 0 }\n",
            "E_WHERE_REFINEMENT_UNPROVED",
        ),
        (
            "arr_len",
            "main() -> int { local xs: [int][len 1..=16] = []; 0 }\n",
            "E_TYPE_MISMATCH",
        ),
        (
            "even_where",
            "type Even = (x: int where x mod 2 == 0);\nmain() -> int { local n: Even = 3; n }\n",
            "E_TYPE_MISMATCH",
        ),
        (
            "line_where",
            "type RawLine = (s: Utf8String where !s.contains(\"\\n\"));\nmain() -> int { local s: RawLine = \"a\\nb\"; 0 }\n",
            "E_WHERE_REFINEMENT_UNPROVED",
        ),
        (
            "early_return",
            "f(flag: bool) -> Utf8String[len 1..=10] { if flag { return \"\"; }; \"ok\" }\nmain() -> int { len(f(true)) }\n",
            "E_WHERE_REFINEMENT_UNPROVED",
        ),
        (
            "tail_return",
            "f() -> Utf8String[len 1..=10] = \"\";\nmain() -> int { len(f()) }\n",
            "E_WHERE_REFINEMENT_UNPROVED",
        ),
        (
            "top_bind",
            "BAD: Utf8String[len 1..=10] = \"\";\nmain() -> int { len(BAD) }\n",
            "E_WHERE_REFINEMENT_UNPROVED",
        ),
        (
            "const_bracket",
            "N = 5;\nmain() -> int { local x: int[0, N] = 3; x }\n",
            "E_TYPE_MISMATCH",
        ),
    ];
    for (tag, src_legacy, expected_code) in bad_cases {
        assert_driver_rejects(tag, src_legacy, expected_code)?;
    }
    Ok(())
}
