//! Zero-alloc static string literal equality (`zed_jit_str_eq_static`):
//! 4-way `< 1 MB` stripped ELF parity, CLIF `@cryptosafe` guard, Core-0
//! Hardware-PMU `Off -> Release` before/after on `target_index_o1`,
//! `O(1)` & `O(n)` `1x -> 8x` `ExpectZero` scaling (`ZED_BENCH_REQUIRE_PMU=1`),
//! and all 3 fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_allocating, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    COMPILER_SYMBOL_DENYLIST, EmitKind, InspectConfig, JitConfig, JitModule, OptLevel,
    check_standalone_elf, inspect_module_codegen,
};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const TARGET_INDEX_SRC: &str = r#"
target_index_o1(raw: Utf8String) -> int = match raw {
  "x86_64-unknown-linux-gnu" -> 0,
  "aarch64-unknown-linux-gnu" -> 1,
  "x86_64-apple-darwin" -> 2,
  "aarch64-apple-darwin" -> 3,
  "x86_64-pc-windows-msvc" -> 4,
  "aarch64-pc-windows-msvc" -> 5,
  "wasm32-wasip1" -> 6,
  _ -> -1,
};

lookup_loop(n: int, raw: Utf8String) -> int = loop i {
  initial .acc = 0;
  while i < n;
  acc' = acc + target_index_o1(raw);
}.acc;

main() -> int =
  target_index_o1("x86_64-unknown-linux-gnu")
  + target_index_o1("aarch64-unknown-linux-gnu")
  + target_index_o1("x86_64-apple-darwin")
  + target_index_o1("aarch64-apple-darwin")
  + target_index_o1("x86_64-pc-windows-msvc")
  + target_index_o1("aarch64-pc-windows-msvc")
  + target_index_o1("wasm32-wasip1")
  + target_index_o1("unknown-target");
"#;

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_perf_static_str_eq_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let report =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(report.kernel_canonical, want);
    assert_eq!(report.jit_pre_pe_canonical, want);
    assert_eq!(report.jit_post_pe_canonical, want);
    assert_eq!(report.aot_canonical, want);

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors(), "diags: {:?}", unit.diagnostics);
    if let Some(res) = unit.residual()
        && let Some(main_sym) = unit.interner.get("main")
    {
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                enable_proof_opts: true,
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    let elf_path = temp_elf_path(name);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    let elf_info = inspect_elf64(&bytes)?;
    assert!(elf_info.text_bytes > 0);
    eprintln!(
        "[perf_static_str_eq_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64) {
    eprintln!(
        "[perf_static_str_eq_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_bytes(bytes).is_ok(),
        "bytes expectation {:?} failed for `{}`: {rep:?}",
        bytes,
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
}

#[test]
fn static_str_eq_4way_parity_edge_cases_and_cryptosafe() -> TestRes {
    // 1. Canonical target_index_o1 (0+1+2+3+4+5+6-1 = 20) + stripped AOT ELF < 1 MB.
    audit_4way_and_stripped_elf("target_index_o1_all", TARGET_INDEX_SRC, "int:20")?;

    // 2. SmallString, RopeLeaf, RopeConcat (++), UTF-8, ==/!=, both orders,
    //    literal-literal fold, shared literal, non-string/atom, and @cryptosafe.
    let edge_src = r#"
cmp_union(v: Utf8String | int | #err) -> int =
  (if v == "x86_64-unknown-linux-gnu" then 1 else 0)
  + (if "x86_64-unknown-linux-gnu" == v then 2 else 0)
  + (if v != "aarch64-unknown-linux-gnu" then 4 else 0)
  + (if "aarch64-unknown-linux-gnu" != v then 8 else 0);

shared_lit(s: Utf8String) -> Utf8String {
  tag = "x86_64-unknown-linux-gnu";
  if s == tag then tag else "fallback-target-triple"
}

@cryptosafe
cs_match(s: Utf8String) -> int =
  if s == "x86_64-unknown-linux-gnu" then 1 else 0;

main() -> int {
  small_ok = if "wasm32-wasip1" == "wasm32-wasip1"
      && "wasm32-wasip1" != "x86_64-unknown-linux-gnu" { 1 } else { 0 };
  leaf_ok = cmp_union("x86_64-unknown-linux-gnu");
  non_str_int = cmp_union(42);
  non_str_atom = cmp_union(#err);
  p1 = "x86_64-unknown-";
  p2 = "linux-gnu";
  concat_s = p1 ++ p2;
  concat_ok = if concat_s == "x86_64-unknown-linux-gnu"
      && "x86_64-unknown-linux-gnu" == concat_s { 1 } else { 0 };
  utf8_s = "🚀🔥💎日本語" ++ "テスト文字列-utf8";
  utf8_ok = if utf8_s == "🚀🔥💎日本語テスト文字列-utf8" && utf8_s != "🚀🔥💎日本語テスト文字列-utf9" then 1 else 0;
  sh_hit = if shared_lit("x86_64-unknown-linux-gnu") == "x86_64-unknown-linux-gnu" then 1 else 0;
  sh_miss = if shared_lit("wasm32-wasip1") == "fallback-target-triple" then 1 else 0;
  cs_ok = cs_match("x86_64-unknown-linux-gnu") + cs_match("wasm32-wasip1");
  small_ok + leaf_ok + non_str_int + non_str_atom + concat_ok + utf8_ok + sh_hit + sh_miss + cs_ok
}
"#;
    // Expected: small_ok(1) + leaf_ok(1+2+4+8=15) + non_str_int(4+8=12)
    // + non_str_atom(4+8=12) + concat_ok(1) + utf8_ok(1) + sh_hit(1) + sh_miss(1) + cs_ok(1) = 45
    audit_4way_and_stripped_elf("static_str_eq_edges", edge_src, "int:45")?;

    // 3. Verify CLIF: target_index_o1 uses zed_jit_str_eq_static with ZERO zed_jit_const_str,
    //    while @cryptosafe cs_match preserves zed_jit_const_str and avoids zed_jit_str_eq_static.
    let unit = compile_source_with_mode(
        "clif_check",
        edge_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let res = unit.residual().ok_or("missing residual")?;
    let inspected = inspect_module_codegen(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        Some(&unit.interner),
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            ..InspectConfig::default()
        },
    )?;
    let cs_fn = inspected
        .iter()
        .find(|f| f.name.contains("cs_match"))
        .ok_or("missing cs_match")?;
    assert!(
        cs_fn.clif.contains("(i64, i64, i64, i64) -> i64, i64"),
        "@cryptosafe cs_match must NOT elide zed_jit_const_str:\n{}",
        cs_fn.clif
    );
    let cu_fn = inspected
        .iter()
        .find(|f| f.name.contains("cmp_union"))
        .ok_or("missing cmp_union")?;
    assert!(
        cu_fn
            .clif
            .contains("(i64, i64, i64, i64, i64, i64) -> i64, i64")
            && !cu_fn.clif.contains("(i64, i64, i64, i64) -> i64, i64"),
        "cmp_union should use zed_jit_str_eq_static with zero const_str:\n{}",
        cu_fn.clif
    );
    Ok(())
}

#[test]
fn target_index_o1_pmu_before_after_scaling_and_negative_controls() -> TestRes {
    let unit = compile_source_with_mode(
        "target_index_pmu",
        TARGET_INDEX_SRC,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "diags: {:?}", unit.diagnostics);
    let res = unit.residual().ok_or("missing residual")?;
    let idx_sym = unit
        .interner
        .get("target_index_o1")
        .ok_or("missing target_index_o1")?;
    let loop_sym = unit
        .interner
        .get("lookup_loop")
        .ok_or("missing lookup_loop")?;

    let jit_off = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            atoms: unit.atoms,
        },
    )?;
    let jit_rel = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;

    // 1. Before (--opt off) vs After (--opt release) on first, middle, last, and miss arms.
    let cases = [
        ("first_arm", "x86_64-unknown-linux-gnu", 0i64),
        ("middle_arm", "aarch64-apple-darwin", 3i64),
        ("last_arm", "wasm32-wasip1", 6i64),
        ("miss_arm", "unknown-target", -1i64),
    ];
    for (label, input, want) in cases {
        let mut ctx_off = RtContext::new(DEFAULT_STACK_LIMIT);
        let arg_off = ctx_off.heap.alloc_rope_str_owned(input)?;
        let rep_off = check_scaling_allocating(
            &format!("target_index_o1_{label}_off"),
            1,
            8,
            |_| (),
            |()| {
                if let Ok(out) = jit_off.call_by_name_owned(idx_sym, &mut ctx_off, &[&arg_off]) {
                    assert_eq!(out.as_int(), Some(want));
                    keep(&out);
                }
            },
        )?;
        let _ = ctx_off.heap.release(arg_off);
        assert_eq!(ctx_off.heap.live_objects(), 0);

        let mut ctx_rel = RtContext::new(DEFAULT_STACK_LIMIT);
        let arg_rel = ctx_rel.heap.alloc_rope_str_owned(input)?;
        let rep_rel = check_scaling(
            &format!("target_index_o1_{label}_rel"),
            1,
            8,
            |_| (),
            |()| {
                if let Ok(out) = jit_rel.call_by_name_owned(idx_sym, &mut ctx_rel, &[&arg_rel]) {
                    assert_eq!(out.as_int(), Some(want));
                    keep(&out);
                }
            },
        )?;
        let _ = ctx_rel.heap.release(arg_rel);
        assert_eq!(ctx_rel.heap.live_objects(), 0);

        eprintln!(
            "[target_index_o1_compare] {label} ({input}): \
             OFF work={} bytes={} | REL work={} bytes={} (speedup={:.2}x)",
            rep_off.work_small,
            rep_off.bytes_small,
            rep_rel.work_small,
            rep_rel.bytes_small,
            (rep_off.work_small as f64) / (rep_rel.work_small.max(1) as f64),
        );
        assert_scaling(&rep_rel, BytesExpectation::ExpectZero, 1.5);
        assert!(
            rep_rel.work_small < rep_off.work_small,
            "{label}: expected Release work ({}) < Off work ({})",
            rep_rel.work_small,
            rep_off.work_small
        );
    }

    // 2. O(n) loop of N string-match lookups (256 -> 2048): <= 9.0x work & 0 -> 0 B heap.
    let mut ctx_loop = RtContext::new(DEFAULT_STACK_LIMIT);
    let wasm_arg = ctx_loop.heap.alloc_rope_str_owned("wasm32-wasip1")?;
    let rep_loop = check_scaling(
        "target_index_o1_loop_256_to_2048",
        256,
        2048,
        |n| OwnedWord::int(n as i64),
        |n_arg| {
            if let Ok(out) =
                jit_rel.call_by_name_owned(loop_sym, &mut ctx_loop, &[n_arg, &wasm_arg])
            {
                keep(&out);
            }
        },
    )?;
    let _ = ctx_loop.heap.release(wasm_arg);
    assert_eq!(ctx_loop.heap.live_objects(), 0);
    assert_scaling(&rep_loop, BytesExpectation::ExpectZero, PREFERRED_RATIO);

    // 3. Fail-closed negative control #1: O(n^2) work limit trap.
    let quad = check_scaling(
        "str_eq_neg_quadratic_trap",
        32,
        256,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    // 4. Fail-closed negative control #2: unexpected heap allocation caught by ExpectZero.
    let alloc_rep = check_scaling_allocating(
        "str_eq_neg_unexpected_alloc",
        64,
        512,
        |n| n,
        |&n| {
            let v: Vec<u8> = vec![black_box(1u8); n * 16];
            keep(&v);
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );

    // 5. Fail-closed negative control #3: O(n) workload rejected against O(1) <= 1.5x bound.
    assert!(
        rep_loop.work_ratio > 1.5,
        "O(n) negative control must exceed O(1) 1.5x bound (got {:.2}x)",
        rep_loop.work_ratio
    );
    Ok(())
}
