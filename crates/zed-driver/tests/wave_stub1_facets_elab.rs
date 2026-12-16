//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//! < 1 MB`, `0` compiler symbols, `0` RPATH, `live_objects() == 0`) for Wave STUB-1:
//!
//! 1. Runtime string `::` ReadFacet views (`::chars`, `::nfc`, `::nfd`, `::nfkc`, `::nfkd`).
//! 2. Custom non-monoid `><` reducer closures (`RemapReducerKind::CustomFn`) on `as`/`into` remaps.
//! 3. Block-local `Decl::Method` lowering in both ZIR and `zed-kernel` (including captures).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    build_aot, compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn verify_four_way_int(tag: &str, src: &str, expected: i64) -> TestRes {
    let canon = format!("int:{expected}");
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.kernel_canonical, canon, "[{tag}] kernel mismatch");
    assert_eq!(
        rep.jit_pre_pe_canonical, canon,
        "[{tag}] pre-PE JIT mismatch"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, canon,
        "[{tag}] post-PE JIT mismatch"
    );

    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if unit.has_errors() {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let owned = jit.call_entry_owned(&mut ctx)?;
    ctx.heap.release(owned)?;
    assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] JIT heap leak");

    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let out_bin =
        std::env::temp_dir().join(format!("zed_stub1_aot_{tag}_{}_{seq}", std::process::id()));
    let built = build_aot(&unit, &BuildConfig::new(&out_bin))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "[{tag}] stripped ELF has debug bytes");
    assert!(
        audit.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] AOT ELF too large: {}",
        audit.total_bytes
    );
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), canon);
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

/// All five runtime string `::` ReadFacet views (`::chars`, `::nfc`, `::nfd`, `::nfkc`, `::nfkd`)
/// across ASCII fast-path, combining marks, Hangul syllables, compatibility ligatures, and
/// idempotence, evaluated across all 4 tiers.
#[test]
fn stub1_01_str_read_facets_chars_and_uax15_four_way_parity() -> TestRes {
    let src = r#"
mk_str(k: int) -> Utf8String =
  if k == 0 then "cafe\u{0301} \u{FB01}le \u{D55C}" else "ascii-only-fast-path";

check_all(k: int) -> int {
  s = mk_str(k);
  nfc = s::nfc;
  nfd = s::nfd;
  nfkc = s::nfkc;
  nfkd = s::nfkd;
  cs = nfc::chars;
  cps = nfc::codepoints;
  ok_chars = if cs == cps && cs.len == 10 then 1 else 0;
  ok_nfc = if nfc == "caf\u{00E9} \u{FB01}le \u{D55C}" && nfc::nfc == nfc then 10 else 0;
  ok_nfd = if nfd == "cafe\u{0301} \u{FB01}le \u{1112}\u{1161}\u{11AB}" && nfd::nfd == nfd then 100 else 0;
  ok_nfkc = if nfkc == "caf\u{00E9} file \u{D55C}" && nfkc::nfkc == nfkc then 1000 else 0;
  ok_nfkd = if nfkd == "cafe\u{0301} file \u{1112}\u{1161}\u{11AB}" && nfkd::nfkd == nfkd then 10000 else 0;
  a = mk_str(1);
  ok_ascii = if a::nfc == a && a::nfd == a && a::nfkc == a && a::nfkd == a && a::chars.len == 20 then 100000 else 0;
  ok_chars + ok_nfc + ok_nfd + ok_nfkc + ok_nfkd + ok_ascii
}

main() -> int = check_all(0);
"#;
    verify_four_way_int("str_facets_uax15", src, 111_111)
}

/// CCC canonical ordering (`\u{0323}` CCC=220 + `\u{0302}` CCC=230 vs reversed),
/// canonical composition (`\u{1EC7}`), and fullwidth NFKC (`ABC`).
#[test]
fn stub1_02_str_uax15_ccc_reordering_and_composition_four_way_parity() -> TestRes {
    let src = r#"
run(flag: bool) -> int {
  s1 = if flag then "e\u{0302}\u{0323}" else "x";
  s2 = if flag then "e\u{0323}\u{0302}" else "y";
  ok_nfd = if s1::nfd == s2::nfd then 1 else 0;
  ok_nfc = if s1::nfc == s2::nfc && s1::nfc == "\u{1EC7}" then 10 else 0;
  ok_nfkc_fullwidth = if "\u{FF21}\u{FF22}\u{FF23}"::nfkc == "ABC" then 100 else 0;
  ok_nfd + ok_nfc + ok_nfkc_fullwidth
}

main() -> int = run(true);
"#;
    verify_four_way_int("str_uax15_ccc", src, 111)
}

/// Custom non-monoid `><` reducer closure (`RemapReducerKind::CustomFn`) on `as`/`into` remaps,
/// verifying multi-element collision folding and empty-source `#empty` handling across all 4 tiers.
#[test]
fn stub1_03_custom_fn_remap_reducer_four_way_parity() -> TestRes {
    let src = r#"
comb(a: int, b: int) -> int = a * 10 + b;

main() -> int {
  m = { 0 -> 10, 1 -> 20, 2 -> 30, 3 -> 40 };
  // Group 0 gets [10, 30] -> 10 * 10 + 30 = 130
  // Group 1 gets [20, 40] -> 20 * 10 + 40 = 240
  grouped = (m as k -> v into (k mod 2) -> v >< comb) else #empty -> m;
  g0 = grouped[0] else #notFound -> -1;
  g1 = grouped[1] else #notFound -> -1;
  // Closure reducer capturing a local multiplier
  mult = 3;
  clos = (a: int, b: int) -> a * mult + b;
  g_clos = (m as k -> v into (k mod 2) -> v >< clos) else #empty -> m;
  // Group 0: 10 * 3 + 30 = 60
  c0 = g_clos[0] else #notFound -> -1;
  g0 * 1000 + g1 + c0
}
"#;
    // 130 * 1000 + 240 + 60 = 130300
    verify_four_way_int("custom_remap_fn", src, 130_300)
}

/// Block-local `Decl::Method` lowering in both ZIR and `zed-kernel`, including `this` receiver
/// and lexical closure captures from the enclosing block, across all 4 tiers.
#[test]
fn stub1_04_block_local_method_decl_four_way_parity() -> TestRes {
    let src = r#"
compute(base: int, scale: int) -> int {
  int.affine(delta: int) -> int = this * scale + delta;
  a = base.affine(5);
  b = a.affine(1);
  b
}

main() -> int = compute(4, 3);
"#;
    // a = 4 * 3 + 5 = 17; b = 17 * 3 + 1 = 52
    verify_four_way_int("local_method_decl", src, 52)
}
