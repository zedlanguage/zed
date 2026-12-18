//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `live_objects == 0`), ZIR
//! `SeqOrderedValues`-elimination verification for known-`Array` collection ops, and Core-0
//! Hardware-PMU `1x -> 8x` scaling (`first`/`last` O(1) `ExpectZero`, `fold` O(N) `ExpectZero`,
//! `flatMap` O(N) `MustAllocate`) plus all 3 fail-closed negative controls.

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
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{NodeKind, PrimOp};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_path(tag: &str, ext: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_coll_da_{tag}_{}_{}.{ext}",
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
        "[coll_da_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn compile_jit_entries(
    name: &str,
    src: &str,
    entries: &[&str],
) -> Result<(JitModule, Vec<zed_intern::SymId>), Box<dyn Error>> {
    let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
    assert!(!unit.has_errors(), "compile errors in `{name}`");
    let res = unit.residual().ok_or("missing residual module")?;
    let mut syms = Vec::with_capacity(entries.len());
    for entry in entries {
        syms.push(
            unit.interner
                .get(entry)
                .ok_or_else(|| format!("missing entry `{entry}`"))?,
        );
    }
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    Ok((jit, syms))
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[coll_da_pmu] {} ({:?}): work={:.3}x ({}->{}), bytes={:?} ({}->{})",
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
fn test_01_zir_skips_seq_ordered_values_for_arrays_and_keeps_set_map_fallback() -> TestRes {
    let arr_src = "f_first(xs: [int]) -> int | #none = xs.first;\n\
f_last(xs: [int]) -> int | #none = xs.last;\n\
f_fold(xs: [int]) -> int = xs.fold(0, (a, x) -> a + x);\n\
f_foldr(xs: [int]) -> int = xs.foldr(0, (x, a) -> a + x);\n\
f_red1(xs: [int]) -> int | #empty = xs.reduce((a, x) -> a + x);\n\
f_red2(xs: [int]) -> int = xs.reduce((a, x) -> a + x, 0);\n\
f_fm(xs: [int]) -> [int] = xs.flatMap(x -> [x, x + 1]);\n\
f_find(xs: [int]) -> int | #none = xs.find(x -> x > 2);\n\
f_min(xs: [int]) -> int | #empty = xs.min;\n\
f_max(xs: [int]) -> int | #empty = xs.max;\n\
f_only(xs: [int]) -> int | #empty | #multiple = xs.only;\n\
f_sum(xs: [int]) -> int = xs.sum;\n\
f_to_arr(xs: [int]) -> [int] = xs.toArray;\n\
main() -> int = f_fold([1, 2, 3]) + f_foldr([1, 2, 3]) + f_red2([1, 2]) + f_fm([1]).len + f_sum([1, 2]) + f_to_arr([1]).len;\n";
    let unit = compile_source_with_mode(
        "zir_arr_direct",
        arr_src,
        CompileConfig::default(),
        DotAssign,
    )?;
    assert!(!unit.has_errors(), "array ZIR compile errors");
    let res = unit.residual().ok_or("missing residual module")?;
    let arr_seq_ov = res
        .residual_module
        .nodes
        .values()
        .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::SeqOrderedValues)))
        .count();
    assert_eq!(
        arr_seq_ov, 0,
        "expected 0 SeqOrderedValues nodes for known-Array ops, found {arr_seq_ov}"
    );

    let fallback_src = "s_fold(s: Set(int)) -> int = s.fold(0, (a, x) -> a + x);\n\
m_first(m: Map(int, int)) -> int | #none = m.first;\n\
s_arr(s: Set(int)) -> [int] = s.toArray;\n\
main() -> int = s_fold(Set(1, 2)) + s_arr(Set(3)).len;\n";
    let fb_unit = compile_source_with_mode(
        "zir_set_map_fb",
        fallback_src,
        CompileConfig::default(),
        DotAssign,
    )?;
    assert!(!fb_unit.has_errors(), "fallback ZIR compile errors");
    let fb_res = fb_unit.residual().ok_or("missing residual module")?;
    let fb_seq_ov = fb_res
        .residual_module
        .nodes
        .values()
        .filter(|n| matches!(n.kind, NodeKind::Prim(PrimOp::SeqOrderedValues)))
        .count();
    assert!(
        fb_seq_ov > 0,
        "expected > 0 SeqOrderedValues nodes for Set/Map fallback"
    );
    Ok(())
}

#[test]
fn test_02_four_way_parity_and_stripped_elf_under_1mb() -> TestRes {
    let parity_src = "maybe_arr(fail: bool) -> [int] | #none = if fail then #none else [10, 20, 30];\n\
main() -> int = {\n\
  xs = [1, 2, 3, 4];\n\
  emp: [int] = [];\n\
  fs = [1.5, 2.5, 3.0];\n\
  ss = [\"a\", \"bc\", \"def\"];\n\
  a0 = xs.first;\n\
  a1 = xs.last;\n\
  a2 = emp.first else #none -> 5;\n\
  a3 = emp.last else #none -> 6;\n\
  a4 = xs.fold(0, (a, x) -> a + x);\n\
  a5 = xs.foldr(0, (x, a) -> a + x);\n\
  a6 = xs.reduce((a, x) -> a + x);\n\
  a7 = emp.reduce((a, x) -> a + x) else #empty -> 7;\n\
  a8 = xs.reduce((a, x) -> a + x, 100);\n\
  a9 = xs.flatMap(x -> [x, x * 10]).sum;\n\
  a10 = xs.find(x -> x > 2) else #none -> 0;\n\
  a11 = xs.min;\n\
  a12 = xs.max;\n\
  a13 = [42].only;\n\
  a14 = emp.only else #empty -> 8, #multiple -> 0;\n\
  a15 = if fs.sum == 7.0 then 9 else 0;\n\
  a16 = ss.last.byte_len;\n\
  a17 = match maybe_arr(true) { #none -> 11, arr -> arr.sum };\n\
  a18 = match maybe_arr(false) { #none -> 0, arr -> arr.sum };\n\
  a19 = Set(1, 2, 3).fold(0, (a, x) -> a + x);\n\
  a20 = Map((1, 10), (2, 20)).fold(0, (a, x) -> a + x);\n\
  a21 = xs.toArray.sum;\n\
  a0 + a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + a17 + a18 + a19 + a20 + a21\n\
};\n";
    // 1+4+5+6+10+10+10+7+110+110+3+1+4+42+8+9+3+11+60+6+30+10 = 460
    audit_4way_and_stripped_elf("coll_direct_array_4way", parity_src, "int:460")?;
    Ok(())
}

#[test]
fn test_03_core0_pmu_scaling_and_negative_controls() -> TestRes {
    let bench_src = "make_arr(n: int) -> [int] = loop i {\n\
  initial .xs: [int] = [];\n\
  while i < n;\n\
  xs' = xs.push(i);\n\
}.xs;\n\
bench_first(xs: [int]) -> int = xs.first else #none -> -1;\n\
bench_last(xs: [int]) -> int = xs.last else #none -> -1;\n\
bench_fold(xs: [int]) -> int = xs.fold(0, (a, x) -> a + x);\n\
bench_flat_map(xs: [int]) -> int = xs.flatMap(x -> [x, x + 1]).len;\n\
main() -> int = bench_first([1, 2]) + bench_last([1, 2]) + bench_fold([1, 2]) + bench_flat_map([1, 2]);\n";

    let (jit, syms) = compile_jit_entries(
        "coll_da_pmu",
        bench_src,
        &[
            "make_arr",
            "bench_first",
            "bench_last",
            "bench_fold",
            "bench_flat_map",
        ],
    )?;
    let (mk_sym, first_sym, last_sym, fold_sym, fm_sym) =
        (syms[0], syms[1], syms[2], syms[3], syms[4]);

    let make_setup = |n: usize| {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let n_w = OwnedWord::int(n as i64);
        let arr = jit.call_by_name_owned(mk_sym, &mut ctx, &[&n_w]).ok();
        let base_live = ctx.heap.live_objects();
        (arr, base_live, RefCell::new(ctx))
    };

    // 1. xs.first: TRUE O(1) (<= 1.5x work, ExpectZero 0 B heap) across 64->512 & 512->4096.
    for (tag, base_n) in [("first_o1_64_to_512", 64), ("first_o1_512_to_4096", 512)] {
        let rep = check_scaling(tag, base_n, 3, make_setup, |(arr, base_live, ctx_cell)| {
            if let Some(a) = arr {
                let mut ctx = ctx_cell.borrow_mut();
                if let Ok(out) = jit.call_by_name_owned(first_sym, &mut ctx, &[a]) {
                    let ok = ctx.heap.release(out).is_ok();
                    assert!(ok);
                    assert_eq!(ctx.heap.live_objects(), *base_live);
                    keep(&ok);
                }
            }
        })?;
        assert_scaling(&rep, BytesExpectation::ExpectZero, 1.5, 1.5);
    }

    // 2. xs.last: TRUE O(1) (<= 1.5x work, ExpectZero 0 B heap) across 64->512 & 512->4096.
    for (tag, base_n) in [("last_o1_64_to_512", 64), ("last_o1_512_to_4096", 512)] {
        let rep = check_scaling(tag, base_n, 3, make_setup, |(arr, base_live, ctx_cell)| {
            if let Some(a) = arr {
                let mut ctx = ctx_cell.borrow_mut();
                if let Ok(out) = jit.call_by_name_owned(last_sym, &mut ctx, &[a]) {
                    let ok = ctx.heap.release(out).is_ok();
                    assert!(ok);
                    assert_eq!(ctx.heap.live_objects(), *base_live);
                    keep(&ok);
                }
            }
        })?;
        assert_scaling(&rep, BytesExpectation::ExpectZero, 1.5, 1.5);
    }

    // 3. xs.fold(0, (a, x) -> a + x): O(N) work (<= 9.0x) with ExpectZero 0 B heap!
    let rep_fold = check_scaling(
        "fold_zero_alloc_512_to_4096",
        512,
        3,
        make_setup,
        |(arr, base_live, ctx_cell)| {
            if let Some(a) = arr {
                let mut ctx = ctx_cell.borrow_mut();
                if let Ok(out) = jit.call_by_name_owned(fold_sym, &mut ctx, &[a]) {
                    let ok = ctx.heap.release(out).is_ok();
                    assert!(ok);
                    assert_eq!(ctx.heap.live_objects(), *base_live);
                    keep(&ok);
                }
            }
        },
    )?;
    assert_scaling(
        &rep_fold,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        1.5,
    );

    // 4. xs.flatMap(x -> [x, x + 1]): O(N) work & heap (<= 9.0x / < 10.5x, MustAllocate)
    // in the same geometric FlatI64 growth regime (512->4096, above FlatSlab small-class cutoff).
    let rep_fm = check_scaling_allocating(
        "flat_map_linear_512_to_4096",
        512,
        3,
        make_setup,
        |(arr, base_live, ctx_cell)| {
            if let Some(a) = arr {
                let mut ctx = ctx_cell.borrow_mut();
                if let Ok(out) = jit.call_by_name_owned(fm_sym, &mut ctx, &[a]) {
                    let ok = ctx.heap.release(out).is_ok();
                    assert!(ok);
                    assert_eq!(ctx.heap.live_objects(), *base_live);
                    keep(&ok);
                }
            }
        },
    )?;
    assert_scaling(
        &rep_fm,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        HARD_LIMIT_RATIO,
    );

    // 5. All 3 fail-closed negative controls.
    let neg_work = check_scaling(
        "coll_da_neg_quadratic_work",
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
        "coll_da_neg_unexpected_alloc",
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
        "coll_da_neg_sublinear_fail",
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
    eprintln!("[coll_da_pmu] ALL 3 NEGATIVE CONTROLS PASSED (fail-closed)");
    Ok(())
}
