//! End-to-end verification for `R9-04c/spec-impl-reconcile` Bucket C slice (`C3` + `C7`):
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//!   `0` compiler symbols, `0` host rpaths, `live_objects() == 0`) for multi-line leading-`|` union
//!   `type` aliases (`Signal` & `IoReason` from `design/03-02` & `design/03-06`).
//! - End-to-end `explain_rule` lookup (plain + JSON) and live emission verification for all 5
//!   newly cataloged diagnostic codes (`E_RES_RESERVED`, `E_SYN_BREAK_VALUE`,
//!   `E_SYN_CARRY_FORWARD_KEYED`, `E_SYN_LOCAL_INITIAL`, `E_SYN_WILDCARD_INITIAL`).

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
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, RunConfig,
    compile_source, compile_source_with_mode, compile_workspace_file, explain_rule, inspect_elf64,
    run_jit, verify_differential, verify_differential_with_mode,
};
use zed_syntax::SyntaxMode;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_04c_c1_{tag}_{}_{}",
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

fn assert_4way_elf(tag: &str, src: &str, expected: &str) -> TestRes {
    let unit = compile_source(tag, src, CompileConfig::default())?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile errors:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let jit = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit.live_objects, 0, "[{tag}] RtHeap leak");
    assert_eq!(jit.canonical, expected);

    let rep = verify_differential(tag, src, &OracleConfig::default())?;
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
fn c3_leading_pipe_union_aliases_pass_4way_differential_parity() -> TestRes {
    let src = r#"
type Signal =
  | #sigint | #sigterm | #sighup | #sigkill
  | #other(int);

type IoReason =
  | #notFound | #denied | #busy | #timeout
  | #other(int);

sig_code(s: Signal) -> int = match s {
    #sigint -> 2,
    #sigterm -> 15,
    #sighup -> 1,
    #sigkill -> 9,
    #other(n) -> n,
};

io_retryable(r: IoReason) -> int = match r {
    (#busy | #timeout) -> 1,
    (#notFound | #denied) -> 0,
    #other(c) -> c,
};

main() -> int = sig_code(#sigterm) + sig_code(#other(20)) + io_retryable(#busy) + io_retryable(#other(6));
"#;
    assert_4way_elf("c3_leading_pipe_union", src, "int:42")?;
    let dot_rep = verify_differential_with_mode(
        "c3_leading_pipe_union_dot",
        src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(dot_rep.kernel_canonical, "int:42");
    assert_eq!(dot_rep.aot_canonical, "int:42");
    assert!(dot_rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn c7_live_emitted_codes_and_explain_rule_roundtrip() -> TestRes {
    let syntax_cases = [
        (
            "E_SYN_WILDCARD_INITIAL",
            "f() { loop i { initial _ = 0; while i < 2; } }",
        ),
        (
            "E_SYN_LOCAL_INITIAL",
            "f() { loop i { local initial x = 0; while i < 2; x' = x + 1; } }",
        ),
        (
            "E_SYN_CARRY_FORWARD_KEYED",
            "f() { loop i { initial dp[0] = 1 with carryForward; while i < 2; dp[i + 1] = dp[i]; } }",
        ),
        (
            "E_SYN_BREAK_VALUE",
            "f() { loop i { initial s = 0; if i == 1 { break s; }; s' = s + i; } }",
        ),
    ];

    let cfg = CompileConfig {
        use_prelude: false,
        ..CompileConfig::default()
    };
    for (code, src) in syntax_cases {
        let mode = if code == "E_SYN_LOCAL_INITIAL" {
            SyntaxMode::Legacy
        } else {
            SyntaxMode::DotAssign
        };
        let unit = compile_source_with_mode(code, src, cfg, mode)?;
        assert!(
            unit.diagnostics.as_slice().iter().any(|d| d.code == code),
            "expected live diagnostic `{code}`, got: {:?}",
            unit.diagnostics
                .as_slice()
                .iter()
                .map(|d| d.code)
                .collect::<Vec<_>>()
        );
        let plain = explain_rule(code, false)?;
        let json = explain_rule(code, true)?;
        assert!(plain.contains(code) && json.contains(code));
    }

    let tmp = TempDirGuard::new("reserved")?;
    fs::write(tmp.path().join("zed.manifest"), "version = \"0.1.0\";\n")?;
    let main_path = tmp.path().join("main.zed");
    fs::write(
        &main_path,
        "__zed_illegal() -> int = 1;\nmain() -> int = 1;\n",
    )?;
    let ws = compile_workspace_file(&main_path, PackageConfig::default())?;
    assert!(
        ws.diagnostics
            .as_slice()
            .iter()
            .any(|d| d.code == "E_RES_RESERVED"),
        "expected E_RES_RESERVED from workspace compile, got: {:?}",
        ws.diagnostics
            .as_slice()
            .iter()
            .map(|d| d.code)
            .collect::<Vec<_>>()
    );
    let plain = explain_rule("E_RES_RESERVED", false)?;
    let json = explain_rule("E_RES_RESERVED", true)?;
    assert!(plain.contains("E_RES_RESERVED") && json.contains("E_RES_RESERVED"));
    Ok(())
}
