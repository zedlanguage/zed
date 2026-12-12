//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols,
//! `live_objects() == 0`) proving `format_source_canonical_with_mode` with
//! Markdown-aware comment auto-wrap and auto-unwrap preserves exact AST and
//! runtime semantics before and after canonical formatting.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::{CheckConfig, check_module_source_with_config, elaborate_unit_checked};
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, RunConfig, format_word_canonical, inspect_elf64, kernel_to_word,
    run_zir_jit,
};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, EvalConfig, MemoryPorts, eval_with_ports_and_interner};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_span::FileId;
use zed_stage::build_residual_zir;
use zed_syntax::{CANON_LINE_WIDTH, SyntaxMode, format_source_canonical_with_mode};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDir(PathBuf);

impl TempDir {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed-r9-fmt-reflow-{tag}-{}-{seq}",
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

fn eval_kernel_canonical(
    elab: &zed_check::elab::ElaboratedUnit,
    interner: &mut Interner,
    tag: &str,
) -> Result<String, Box<dyn Error>> {
    let entry = elab
        .kernel
        .entry
        .ok_or_else(|| format!("[{tag}] missing kernel entry"))?;
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::default();
    zed_check::elab::KernelOracle::register_stdio_outputs(&mut ports, interner);
    let k_atoms = BuiltinAtoms::from_interner(interner);
    let k_val = eval_with_ports_and_interner(
        &elab.kernel.arena,
        entry,
        &mut env,
        &mut ports,
        k_atoms,
        EvalConfig::default(),
        interner,
    )?;
    let mut k_rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let k_word = kernel_to_word(&mut k_rt, &k_val)?;
    let canon = format_word_canonical(&k_rt, k_word.as_ref(&k_rt.heap)?);
    k_rt.heap.release(k_word)?;
    assert_eq!(k_rt.heap.live_objects(), 0, "[{tag}] kernel leak");
    Ok(canon)
}

fn verify_aot_elf(
    tag: &str,
    res_mod: &zed_zir::ZirModule,
    res_rc: &zed_zir::ModuleRcPlan,
    atoms: AtomTable,
    interner: &Interner,
    expected: &str,
) -> TestRes {
    let tmp = TempDir::new(tag)?;
    let exe_path = tmp.0.join(tag);
    let obj = emit_module_object(
        res_mod,
        res_rc,
        None,
        Some(interner),
        &AotConfig {
            atoms,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?;
    let linked = link_executable(&obj, &LinkConfig::new(&exe_path))?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&linked.path)?;
    let elf = inspect_elf64(&elf_bytes)?;
    for sym in elf.defined.iter().map(|s| s.name.as_str()) {
        let lower = sym.to_ascii_lowercase();
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(!lower.contains(bad), "[{tag}] leaked symbol `{sym}`");
        }
    }
    let out = Command::new(&linked.path).output()?;
    assert_eq!(out.status.code(), Some(0));
    let aot_canon = String::from_utf8(out.stdout)?
        .trim_end_matches('\n')
        .to_owned();
    assert_eq!(aot_canon, expected, "[{tag}] AOT mismatch");
    Ok(())
}

fn assert_four_way(tag: &str, src: &str, expected: &str) -> TestRes {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) =
        check_module_source_with_config(FileId(0), src, &mut interner, CheckConfig::DOT_ASSIGN);
    assert!(
        parsed.errors.is_empty(),
        "[{tag}] parse: {:?}",
        parsed.errors
    );
    assert!(!typed.has_errors(), "[{tag}] type: {:?}", typed.diags);
    let elab = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let residual = build_residual_zir(&elab.module, &FastHashMap::default(), &interner)?;
    assert_eq!(eval_kernel_canonical(&elab, &mut interner, tag)?, expected);
    let atoms = AtomTable::from_interner(&mut interner);
    let pre = run_zir_jit(
        &elab.module,
        &elab.rc_plan,
        atoms,
        &interner,
        &RunConfig {
            opt_level: OptLevel::Speed,
            use_residual: false,
            ..RunConfig::default()
        },
        None,
    )?;
    let post = run_zir_jit(
        &residual.residual_module,
        &residual.residual_rc_plan,
        atoms,
        &interner,
        &RunConfig {
            opt_level: OptLevel::Speed,
            use_residual: true,
            ..RunConfig::default()
        },
        None,
    )?;
    assert_eq!(pre.canonical, expected, "[{tag}] Pre-PE JIT mismatch");
    assert_eq!(post.canonical, expected, "[{tag}] Post-PE JIT mismatch");
    verify_aot_elf(
        tag,
        &residual.residual_module,
        &residual.residual_rc_plan,
        atoms,
        &interner,
        expected,
    )
}

#[test]
fn commented_program_preserves_four_way_parity_before_and_after_comment_reflow() -> TestRes {
    let raw = r#"/// Computes the triangular sum over `[0..<n]` using a pure Form-3 generation loop that intentionally carries a long Markdown doc comment exceeding one hundred and ten columns.
///
/// ## Params
/// - [n]: non-negative upper bound whose description wraps cleanly across multiple lines with a two-space hanging indent for every continuation row.
///
/// ```zed
///   tri_sum(6) == 15   // verbatim fence example
/// ```
///
/// $$ \sum_{i=0}^{n-1} i = \frac{n(n-1)}{2} $$
tri_sum(n: int) -> int = loop i {
  // Ragged inner comment
  // that unwraps cleanly.
  initial acc = 0;
  while i < n;
  acc' = acc + i;  // trailing comment preserved
  acc'
};

main() -> int = tri_sum(6) + tri_sum(10);
"#;
    let fmt1 = format_source_canonical_with_mode(FileId(0), raw, SyntaxMode::DotAssign)?;
    assert!(fmt1.changed, "expected comment reflow changes");
    let fmt2 =
        format_source_canonical_with_mode(FileId(0), &fmt1.formatted, SyntaxMode::DotAssign)?;
    assert!(!fmt2.changed, "not idempotent:\n{}", fmt1.formatted);
    for line in fmt1.formatted.lines() {
        assert!(
            line.chars().count() <= CANON_LINE_WIDTH,
            "over 110: `{line}`"
        );
    }
    assert!(
        fmt1.formatted
            .contains("  // Ragged inner comment that unwraps cleanly.\n")
    );
    assert!(
        fmt1.formatted
            .contains("///   tri_sum(6) == 15   // verbatim fence example\n")
    );
    assert!(
        fmt1.formatted
            .contains("/// $$ \\sum_{i=0}^{n-1} i = \\frac{n(n-1)}{2} $$\n")
    );

    // 15 + 45 = 60 before AND after canonical comment reflow across all 4 tiers.
    assert_four_way("comment_reflow_before", raw, "int:60")?;
    assert_four_way("comment_reflow_after", &fmt1.formatted, "int:60")
}
