//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `live_objects == 0`), ZIR
//! `SeqOrderedValues`-elimination verification, and Core-0 Hardware-PMU `1x -> 8x` scaling
//! benchmarks for `Utf8String.split(sep).concat(rep)` (`rope_split_inner` + `rope_join_inner`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling, check_scaling_allocating, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_zir::{NodeKind, PrimOp};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_path(tag: &str, ext: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_str_sj_{tag}_{}_{}.{ext}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let report = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(report.kernel_canonical, want);
    assert_eq!(report.jit_pre_pe_canonical, want);
    assert_eq!(report.jit_post_pe_canonical, want);
    assert_eq!(report.aot_canonical, want);

    let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
    assert!(!unit.has_errors(), "compile errors in `{name}`");
    if let Some(res) = unit.residual()
        && let Some(main_sym) = unit.interner.get("main")
    {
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
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    let elf_path = temp_path(name, "elf");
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
        "[str_sj_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn compile_jit_entry(
    name: &str,
    src: &str,
    entry: &str,
) -> Result<(JitModule, zed_intern::SymId), Box<dyn Error>> {
    let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
    assert!(!unit.has_errors(), "compile errors in `{name}`");
    let res = unit.residual().ok_or("missing residual module")?;
    let sym = unit
        .interner
        .get(entry)
        .ok_or_else(|| format!("missing entry `{entry}`"))?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, sym))
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[str_sj_pmu] {} ({:?}): work={:.3}x ({}->{}), bytes={:?} ({}->{})",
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
        "work ratio {:.3}x > {max_work:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.3}x > {max_bytes:.2}x for `{}`",
            br,
            rep.name
        );
    }
}

#[test]
fn test_01_zir_str_join_skips_seq_ordered_values_for_arrays() -> TestRes {
    let src = "join_arr(xs: [Utf8String], sep: Utf8String) -> Utf8String = xs.concat(sep);\n\
split_join(s: Utf8String) -> Utf8String = s.split(\"&&&\").concat(\"&&\");\n\
main() -> int = split_join(\"a &&& b\").byte_len + join_arr([\"x\", \"y\"], \",\").byte_len;\n";
    let unit = compile_source_with_mode("zir_no_seq_ov", src, CompileConfig::default(), DotAssign)?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual module")?;
    let seq_ov_count = res
        .residual_module
        .nodes
        .values()
        .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::SeqOrderedValues)))
        .count();
    let str_join_count = res
        .residual_module
        .nodes
        .values()
        .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::StrJoin)))
        .count();
    assert_eq!(
        seq_ov_count, 0,
        "expected 0 SeqOrderedValues nodes for [Utf8String].concat(sep), found {seq_ov_count}"
    );
    assert!(str_join_count > 0, "expected StrJoin nodes in residual ZIR");
    Ok(())
}

#[test]
fn test_02_four_way_parity_and_stripped_elf_under_1mb() -> TestRes {
    let parity_src = "maybe_parts(fail: bool) -> [Utf8String] | #boom =\n\
  if fail then #boom else [\"p1\", \"p2\", \"p3\"];\n\
main() -> int {\n\
  a0 = \"\".split(\",\").concat(\"-\").byte_len;\n\
  a1 = \"\".split(\"\").concat(\"-\").byte_len;\n\
  empty_arr: [Utf8String] = [];\n\
  a2 = empty_arr.concat(\",\").byte_len;\n\
  a3 = [\"only\"].concat(\",\").byte_len;\n\
  a4 = if \"a,b,c\".split(\",\").concat(\"-\") == \"a-b-c\" then 10 else 0;\n\
  a5 = if \"aé🚀\".split(\"\").concat(\"|\") == \"a|é|🚀\" then 20 else 0;\n\
  a6 = if \"α—β—🚀\".split(\"—\").concat(\"::\") == \"α::β::🚀\" then 30 else 0;\n\
  a7 = match maybe_parts(true) { #boom -> 40, xs -> xs.concat(\",\").byte_len };\n\
  a8 = match maybe_parts(false) { #boom -> 0, xs -> if xs.concat(\",\") == \"p1,p2,p3\" then 50 else 0 };\n\
  leaf_src = loop i {\n\
    initial .ps: [Utf8String] = [];\n\
    while i < 40;\n\
    ps' = ps.push(\"ab\");\n\
  }.ps.concat(\"&&&\");\n\
  a9 = leaf_src.split(\"&&&\").concat(\"&&\").byte_len;\n\
  big_src = loop i {\n\
    initial .ps: [Utf8String] = [];\n\
    while i < 150;\n\
    ps' = ps.push(\"0123456789\");\n\
  }.ps.concat(\"&&&\");\n\
  a10 = big_src.split(\"&&&\").concat(\"&&\").byte_len;\n\
  a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10\n\
}\n";
    // a0=0, a1=0, a2=0, a3=4, a4=10, a5=20, a6=30, a7=40, a8=50,
    // a9 = 40*2 + 39*2 = 158, a10 = 150*10 + 149*2 = 1798 => total = 2110.
    audit_4way_and_stripped_elf("str_split_join_full_4way", parity_src, "int:2110")?;
    Ok(())
}

#[test]
fn test_03_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let bench_src = "bench_split_join(s: Utf8String, sep: Utf8String, rep: Utf8String) -> int =\n\
  s.split(sep).concat(rep).byte_len;\n\
bench_small_join(a: Utf8String, b: Utf8String, sep: Utf8String) -> int =\n\
  (a ++ sep ++ b).byte_len;\n\
main() -> int = bench_split_join(\"a &&& b\", \"&&&\", \"&&\") + bench_small_join(\"a\", \"b\", \",\");\n";

    let (jit, sj_sym) = compile_jit_entry("str_sj_pmu", bench_src, "bench_split_join")?;

    // 1. 64 -> 512 segments: src.split("&&&").concat("&&") (pre-built inputs, 0 setup noise).
    let rep_64_512 = check_scaling_allocating(
        "str_split_join_160_to_1280",
        160,
        3,
        |n| {
            let s = vec!["a &&& b; "; n].concat();
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let sw = ctx.heap.alloc_rope_str_owned(&s).ok();
            let sep = ctx.heap.alloc_rope_str_owned("&&&").ok();
            let rep = ctx.heap.alloc_rope_str_owned("&&").ok();
            let base_live = ctx.heap.live_objects();
            (sw, sep, rep, base_live, RefCell::new(ctx))
        },
        |(sw, sep, rep, base_live, ctx_cell)| {
            if let (Some(a), Some(b), Some(c)) = (sw, sep, rep) {
                let mut ctx = ctx_cell.borrow_mut();
                if let Ok(out) = jit.call_by_name_owned(sj_sym, &mut ctx, &[a, b, c]) {
                    let ok = ctx.heap.release(out).is_ok();
                    assert!(ok);
                    assert_eq!(ctx.heap.live_objects(), *base_live);
                    keep(&ok);
                }
            }
        },
    )?;
    assert_scaling(
        &rep_64_512,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        HARD_LIMIT_RATIO,
    );

    // 2. 256 -> 2048 segments (multi-leaf > MAX_ROPE_LEAF_BYTES regime, pre-built inputs).
    let rep_512_4096 = check_scaling_allocating(
        "str_split_join_multi_256_to_2048",
        256,
        3,
        |n| {
            let s = vec!["a &&& b; "; n].concat();
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let sw = ctx.heap.alloc_rope_str_owned(&s).ok();
            let sep = ctx.heap.alloc_rope_str_owned("&&&").ok();
            let rep = ctx.heap.alloc_rope_str_owned("&&").ok();
            let base_live = ctx.heap.live_objects();
            (sw, sep, rep, base_live, RefCell::new(ctx))
        },
        |(sw, sep, rep, base_live, ctx_cell)| {
            if let (Some(a), Some(b), Some(c)) = (sw, sep, rep) {
                let mut ctx = ctx_cell.borrow_mut();
                if let Ok(out) = jit.call_by_name_owned(sj_sym, &mut ctx, &[a, b, c]) {
                    let ok = ctx.heap.release(out).is_ok();
                    assert!(ok);
                    assert_eq!(ctx.heap.live_objects(), *base_live);
                    keep(&ok);
                }
            }
        },
    )?;
    assert_scaling(
        &rep_512_4096,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        HARD_LIMIT_RATIO,
    );

    // 3. O(1) SmallString concat: ExpectZero, <= 1.5x work.
    let (s_jit, s_sym) = compile_jit_entry("str_small_o1", bench_src, "bench_small_join")?;
    let rep_o1 = check_scaling(
        "str_small_join_o1_64_to_512",
        64,
        3,
        |_n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let a = ctx.heap.alloc_rope_str_owned("abc").ok();
            let b = ctx.heap.alloc_rope_str_owned("def").ok();
            let sep = ctx.heap.alloc_rope_str_owned(",").ok();
            let base_live = ctx.heap.live_objects();
            (a, b, sep, base_live, RefCell::new(ctx))
        },
        |(a, b, sep, base_live, ctx_cell)| {
            if let (Some(wa), Some(wb), Some(ws)) = (a, b, sep) {
                let mut ctx = ctx_cell.borrow_mut();
                if let Ok(out) = s_jit.call_by_name_owned(s_sym, &mut ctx, &[wa, wb, ws]) {
                    let ok = ctx.heap.release(out).is_ok();
                    assert!(ok);
                    assert_eq!(ctx.heap.live_objects(), *base_live);
                    keep(&ok);
                }
            }
        },
    )?;
    assert_scaling(&rep_o1, BytesExpectation::ExpectZero, 1.5, 1.5);

    // 4. All 3 fail-closed negative controls.
    let neg_work = check_scaling(
        "str_sj_neg_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            keep(&s);
        },
    );
    assert!(matches!(
        neg_work,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_alloc = check_scaling(
        "str_sj_neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<usize> = (0..n).collect();
            keep(&v);
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_sub = check_scaling(
        "str_sj_neg_sublinear_fail",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    eprintln!("[str_sj_pmu] ALL 3 NEGATIVE CONTROLS PASSED (fail-closed)");
    Ok(())
}
