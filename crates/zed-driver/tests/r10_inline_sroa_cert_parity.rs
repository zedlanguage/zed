//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//! `0` compiler symbols, `live_objects() == 0`) + certified `InlineCert` / `SroaCert` verification
//! on Zed programs exercising small-function inlining and loop-record SROA.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, build_aot,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_opt::{InlineSmallConfig, inline_small_helpers_certified, sroa_loop_records_certified};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_verify::{
    decode_inline_cert, decode_sroa_cert, encode_inline_cert, encode_sroa_cert, verify_inline_cert,
    verify_sroa_cert,
};

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir =
            std::env::temp_dir().join(format!("zed_r10_cert_{tag}_{}_{seq}", std::process::id()));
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

fn verify_four_way_sub1mb(
    tag: &str,
    src: &str,
    expected_canon: &str,
    expected_stdout: &str,
) -> Result<zed_driver::CompiledUnit, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] compile diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );

    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, expected_canon);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let main_sym = unit.interner.get("main").ok_or("missing `main`")?;
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    ctx.heap.release(out)?;
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "[{tag}] RtHeap leak: live_objects() != 0"
    );

    let tmp = TempDirGuard::new(&format!("{tag}_elf"))?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.path().join(tag)))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(
        audit.debug_bytes, 0,
        "[{tag}] stripped AOT ELF must have 0 debug bytes"
    );
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let run = Command::new(&built.binary.path).output()?;
    assert!(
        run.status.success(),
        "[{tag}] AOT execution failed: {run:?}"
    );
    assert_eq!(String::from_utf8(run.stdout)?.trim(), expected_stdout);
    eprintln!(
        "[r10_inline_sroa_cert_parity] 4-way parity OK ({tag}): {} ({} B stripped ELF < 1 MB, 0 compiler syms, live_objects=0)",
        rep.aot_canonical, audit.total_bytes
    );
    Ok(unit)
}

const INLINE_PARITY_SRC: &str = r#"
add_one(x: int) -> int {
  x + 1
}

main() -> int {
  x0 = 10;
  x1 = x0 + 2;
  x2 = x1 + 3;
  x3 = x2 + 4;
  x4 = x3 + 5;
  x5 = x4 + 6;
  x6 = x5 + 7;
  x7 = x6 + 8;
  x8 = x7 + 9;
  a = add_one(x8);
  b = add_one(a);
  a + b
}
"#;

const SROA_PARITY_SRC: &str = r#"
step_pair(n: int) -> int {
  res = loop i {
    initial .acc = { .a = 1; .b = 2; };
    while i < n;
    next = if (i mod 2) == 0 {
      { .a = acc.a + i; .b = acc.b + 1; }
    } else {
      { .a = acc.a + 1; .b = acc.b + i; }
    };
    acc' = next;
  }.acc;
  res.a * 100 + res.b
}

main() -> int {
  step_pair(20)
}
"#;

#[test]
fn inline_cert_4way_parity_sub1mb_and_cert_verified() -> TestRes {
    // a=35, b=112, c=347, d=1054, e=3179 -> sum = 4727.
    let unit = verify_four_way_sub1mb("inline_cert_4way", INLINE_PARITY_SRC, "int:111", "int:111")?;
    let before = unit
        .elaborated()
        .ok_or("missing elaborated ZIR")?
        .module
        .clone();
    let mut after = before.clone();
    let (stats, cert) =
        inline_small_helpers_certified(&mut after, &InlineSmallConfig::default(), &unit.interner);
    assert!(
        stats.inlined_calls >= 1,
        "expected >= 1 inlined call, got {stats:?}"
    );
    let cert = cert.ok_or("expected InlineCert from inline_small_helpers_certified")?;
    let rep = verify_inline_cert(&before, &after, &cert, &unit.interner)?;
    assert!(rep.sites_verified >= 1);
    assert_eq!(decode_inline_cert(&encode_inline_cert(&cert))?, cert);
    Ok(())
}

#[test]
fn sroa_cert_4way_parity_sub1mb_and_cert_verified() -> TestRes {
    // Even i in 0..20: sum = 0+2+...+18 = 90 (10 evens); odd i: sum = 1+3+...+19 = 100 (10 odds).
    // acc.a = 1 + 90 + 10 = 101; acc.b = 2 + 10 + 100 = 112 -> 101 * 100 + 112 = 10212.
    let unit = verify_four_way_sub1mb("sroa_cert_4way", SROA_PARITY_SRC, "int:10212", "int:10212")?;
    let before = unit
        .elaborated()
        .ok_or("missing elaborated ZIR")?
        .module
        .clone();
    let mut after = before.clone();
    let (rep, cert) = sroa_loop_records_certified(&mut after, &unit.interner);
    assert!(
        rep.record_gets_folded >= 1 || rep.gammas_split >= 1,
        "expected >= 1 SROA rewrite, got {rep:?}"
    );
    let cert = cert.ok_or("expected SroaCert from sroa_loop_records_certified")?;
    let vrep = verify_sroa_cert(&before, &after, &cert, &unit.interner)?;
    assert!(vrep.sites_verified >= 1);
    assert_eq!(decode_sroa_cert(&encode_sroa_cert(&cert))?, cert);
    Ok(())
}
