//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//! `debug_bytes == 0`, `0` RPATH, `0` compiler symbols, `live_objects() == 0`) and Core-0
//! Hardware-PMU `1x -> 8x` scaling benchmarks for runtime `::chars` and UAX #15 Unicode
//! normalization (`::nfc`, `::nfd`, `::nfkc`, `::nfkd`) `ReadFacet` views (§9.1).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, check_scaling,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, build_aot, compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_stage::{MixConfig, MixResidualCache, mix_staged_unit};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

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
    let out_bin = std::env::temp_dir().join(format!(
        "zed_unicode_norm_aot_{tag}_{}_{seq}",
        std::process::id()
    ));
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
        "[{tag}] AOT ELF exceeds 1 MB: {}",
        audit.total_bytes
    );
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), canon);
    let _ = fs::remove_file(&built.binary.path);
    Ok(())
}

fn compile_jit(
    src: &str,
    entry_name: &str,
) -> Result<(JitModule, zed_zir::FuncId), Box<dyn Error>> {
    let cu: CompiledUnit = compile_source_with_mode(
        "feature_unicode_norm_readfacet_pmu.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    let mut interner = cu.interner;
    let mut cache = MixResidualCache::default();
    let mixed = mix_staged_unit(&cu.staged, &mut interner, MixConfig::default(), &mut cache)?
        .ok_or("missing mixed residual")?;
    let (opt_mod, _) = zed_driver::middle_end::optimize_residual(
        &mixed.residual.residual_module,
        &interner,
        MiddleEndLevel::Release,
    )?;
    let (module, rc_plan) = opt_mod.unwrap_or_else(|| {
        (
            mixed.residual.residual_module.clone(),
            mixed.residual.residual_rc_plan.clone(),
        )
    });
    let fid = module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| interner.resolve(f.name) == Some(entry_name))
        .map(|(id, _)| id)
        .ok_or("missing entry func")?;
    let jit = JitModule::compile(
        &module,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: cu.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, fid))
}

#[test]
fn unicode_norm_readfacet_four_way_parity() -> TestRes {
    let src = r#"
mk_sample(k: int) -> Utf8String =
  if k == 0 then "cafe\u{0301} \u{FB01}le \u{D55C}\u{AE00}" else "ascii-zero-copy-fast-path";

verify(k: int) -> int {
  s = mk_sample(k);
  nfc = s::nfc;
  nfd = s::nfd;
  nfkc = s::nfkc;
  nfkd = s::nfkd;
  cs = nfc::chars;
  cps = nfc::codepoints;
  ok_chars = if cs == cps && cs.len == 11 then 1 else 0;
  ok_nfc = if nfc == "caf\u{00E9} \u{FB01}le \u{D55C}\u{AE00}" && nfc::nfc == nfc then 10 else 0;
  ok_nfd = if nfd == "cafe\u{0301} \u{FB01}le \u{1112}\u{1161}\u{11AB}\u{1100}\u{1173}\u{11AF}" && nfd::nfd == nfd then 100 else 0;
  ok_nfkc = if nfkc == "caf\u{00E9} file \u{D55C}\u{AE00}" && nfkc::nfkc == nfkc then 1000 else 0;
  ok_nfkd = if nfkd == "cafe\u{0301} file \u{1112}\u{1161}\u{11AB}\u{1100}\u{1173}\u{11AF}" && nfkd::nfkd == nfkd then 10000 else 0;
  a = mk_sample(1);
  ok_ascii = if a::nfc == a && a::nfd == a && a::nfkc == a && a::nfkd == a && a::chars.len == 25 then 100000 else 0;
  ok_chars + ok_nfc + ok_nfd + ok_nfkc + ok_nfkd + ok_ascii
}

main() -> int = verify(0);
"#;
    verify_four_way_int("uax15_all_facets", src, 111_111)
}

#[test]
fn unicode_norm_ccc_hangul_singleton_four_way_parity() -> TestRes {
    let src = r#"
check_edges(flag: bool) -> int {
  s1 = if flag then "e\u{0302}\u{0323}" else "a";
  s2 = if flag then "e\u{0323}\u{0302}" else "b";
  ok_ccc = if s1::nfd == s2::nfd && s1::nfc == "\u{1EC7}" && s2::nfc == "\u{1EC7}" then 1 else 0;
  ok_lv = if "\u{AC00}"::nfd == "\u{1100}\u{1161}" && "\u{1100}\u{1161}"::nfc == "\u{AC00}" then 10 else 0;
  ok_sing = if "\u{212B}"::nfc == "\u{00C5}" && "\u{FF21}\u{FF22}\u{FF23}"::nfkc == "ABC" then 100 else 0;
  ok_ccc + ok_lv + ok_sing
}

main() -> int = check_edges(true);
"#;
    verify_four_way_int("uax15_ccc_hangul", src, 111)
}

#[test]
fn ascii_norm_fast_path_zero_alloc_pmu() -> TestRes {
    let src = r#"
hot(s: Utf8String) -> int {
  n1 = s::nfc;
  n2 = n1::nfd;
  n3 = n2::nfkc;
  n4 = n3::nfkd;
  n4.byte_len
}

main(m: MainArgs) -> int = hot("seed");
"#;
    let (jit, fid) = compile_jit(src, "hot")?;
    let rep = check_scaling(
        "ascii_norm_fast_path_zero_alloc",
        4_096,
        3,
        |n| {
            let mut ctx = RtContext::new(256);
            let s = "a".repeat(n);
            let w = ctx
                .heap
                .alloc_rope_str_owned(&s)
                .unwrap_or_else(|_| OwnedWord::int(0));
            RefCell::new((ctx, w))
        },
        |cell| {
            let mut guard = cell.borrow_mut();
            let (ctx, w) = &mut *guard;
            let mut acc: i64 = 0;
            for _ in 0..64 {
                let out = jit
                    .call_func_owned(fid, ctx, &[w])
                    .unwrap_or_else(|_| OwnedWord::int(0));
                acc = acc.wrapping_add(out.as_int().unwrap_or(0));
                let _ = ctx.heap.release(out);
            }
            black_box(acc)
        },
    )?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(rep.work_ratio <= 1.5, "ASCII fast-path ratio: {rep:?}");
    Ok(())
}

#[test]
fn unicode_norm_all_forms_linear_pmu() -> TestRes {
    let src = r#"
hot(s: Utf8String) -> int =
  s::nfc.byte_len + s::nfd.byte_len + s::nfkc.byte_len + s::nfkd.byte_len;

main(m: MainArgs) -> int = hot("cafe\u{0301}");
"#;
    let (jit, fid) = compile_jit(src, "hot")?;
    let rep = check_scaling(
        "unicode_norm_all_forms_linear",
        256,
        3,
        |n| {
            let mut ctx = RtContext::new(256);
            let s = "cafe\u{0301}\u{FB01}\u{D55C}e\u{0302}\u{0323}".repeat(n);
            let w = ctx
                .heap
                .alloc_rope_str_owned(&s)
                .unwrap_or_else(|_| OwnedWord::int(0));
            RefCell::new((ctx, w))
        },
        |cell| {
            let mut guard = cell.borrow_mut();
            let (ctx, w) = &mut *guard;
            let out = jit
                .call_func_owned(fid, ctx, &[w])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = out.as_int().unwrap_or(0);
            let _ = ctx.heap.release(out);
            black_box(v)
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn str_chars_linear_pmu() -> TestRes {
    let src = r#"
hot(s: Utf8String) -> int = s::chars.len;

main(m: MainArgs) -> int = hot("seed");
"#;
    let (jit, fid) = compile_jit(src, "hot")?;
    let rep = check_scaling(
        "str_chars_linear",
        512,
        3,
        |n| {
            let mut ctx = RtContext::new(256);
            let s = "caf\u{00E9}\u{D55C}".repeat(n);
            let w = ctx
                .heap
                .alloc_rope_str_owned(&s)
                .unwrap_or_else(|_| OwnedWord::int(0));
            RefCell::new((ctx, w))
        },
        |cell| {
            let mut guard = cell.borrow_mut();
            let (ctx, w) = &mut *guard;
            let out = jit
                .call_func_owned(fid, ctx, &[w])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = out.as_int().unwrap_or(0);
            let _ = ctx.heap.release(out);
            black_box(v)
        },
    )?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn unicode_norm_negative_controls_pmu() -> TestRes {
    let neg_alloc = check_scaling(
        "neg_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating body must fail ExpectZero"
    );

    let neg_quad = check_scaling(
        "neg_quad",
        64,
        3,
        |n| n as u64,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic work must fail Linear budget: {neg_quad:?}"
    );

    let neg_sub = check_scaling(
        "neg_sub",
        1_024,
        3,
        |n| n,
        |&n| {
            let mut s: u64 = 1;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s)
        },
    )?;
    assert!(
        matches!(
            neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "linear LCG work must fail Sublinear budget: {neg_sub:?}"
    );
    Ok(())
}
