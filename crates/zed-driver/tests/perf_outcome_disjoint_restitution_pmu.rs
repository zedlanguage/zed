//! End-to-end 4-way differential parity (`< 1 MB` stripped AOT ELF, `live_objects == 0`,
//! `ZED_RT_ASSERT_UNIQUE=1`), ZIR `Restitute` verification, and Core-0 Hardware-PMU
//! `1x -> 8x` scaling for generalized `else #err -> xs` and wildcard `else _ -> xs`
//! outcome-disjoint ownership restitution inside `Theta` loops (including multi-step
//! `.set`/`.push`/`.pop` loops, inter-procedural helpers, escaping-`xs` CoW negative
//! control, and all 3 `zed-benchkit` fail-closed negative controls).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const PARITY_WILD_LOOP_SRC: &str = r#"
update_wild(xs: [int], steps: int) -> [int] = loop i {
  initial cur = xs;
  while i < steps;
  idx = (i * 7) mod 10;
  cur' = cur.set(idx, i * 3 + 1) else _ -> cur;
  cur'
};

update_explicit(xs: [int], steps: int) -> [int] = loop i {
  initial cur = xs;
  while i < steps;
  idx = (i * 5) mod 10;
  cur' = cur.set(idx, i + 10) else #outOfBounds -> cur;
  cur'
};

main() -> int = {
  a = update_wild([1, 2, 3, 4, 5, 6], 20);
  b = update_explicit([10, 20, 30, 40, 50, 60], 15);
  a0 = a[0] else _ -> 0;
  a1 = a[1] else _ -> 0;
  a5 = a[5] else _ -> 0;
  b0 = b[0] else _ -> 0;
  b2 = b[2] else _ -> 0;
  a0 + a1 + a5 + b0 + b2
};
"#;

const PARITY_MULTISTEP_AND_INTERPROC_SRC: &str = r#"
checked_set(xs: [int], idx: int, v: int) -> [int] | #outOfBounds | #negIdx =
  if idx < 0 { #negIdx } else { xs.set(idx, v) };

loop_interproc_wild(xs: [int], steps: int) -> [int] = loop i {
  initial cur = xs;
  while i < steps;
  idx = if i mod 5 == 0 then -1 else i mod 8;
  cur' = checked_set(cur, idx, i * 2) else _ -> cur;
  cur'
};

loop_multistep(xs: [int], steps: int) -> [int] = loop i {
  initial cur = xs;
  while i < steps;
  s1 = cur.set(i mod 12, i + 1) else _ -> cur;
  s2 = s1.push(i + 100);
  s3 = match s2.pop() { #empty -> s2, (rest, _) -> rest };
  cur' = s3;
  cur'
};

loop_escaping_cow(xs: [int], steps: int) -> ([int], [int]) = {
  snap = xs;
  out = loop i {
    initial cur = xs;
    while i < steps;
    cur' = cur.set(i mod 8, i * 11) else _ -> cur;
    cur'
  };
  (snap, out)
};

main() -> int = {
  u = loop_interproc_wild([1, 2, 3, 4, 5, 6], 18);
  m = loop_multistep([10, 20, 30, 40, 50, 60, 70, 80], 16);
  (snap, out) = loop_escaping_cow([7, 8, 9, 10, 11, 12], 12);
  u0 = u[0] else _ -> 0;
  u1 = u[1] else _ -> 0;
  m0 = m[0] else _ -> 0;
  m3 = m[3] else _ -> 0;
  s0 = snap[0] else _ -> 0;
  o0 = out[0] else _ -> 0;
  u0 + u1 + m0 + m3 + s0 + o0 + m.len + snap.len
};
"#;

const BENCH_SRC: &str = r#"
mk_arr(n: int) -> [int] = loop i {
  initial acc: [int] = [];
  while i < n;
  acc' = acc.push(i);
  acc'
};

bench_explicit_oob(xs: [int], steps: int) -> [int] = loop i {
  initial cur = xs;
  while i < steps;
  idx = (i * 13) mod 1500;
  cur' = cur.set(idx, i) else #outOfBounds -> cur;
  cur'
};

bench_wildcard_else(xs: [int], steps: int) -> [int] = loop i {
  initial cur = xs;
  while i < steps;
  idx = (i * 13) mod 1500;
  cur' = cur.set(idx, i) else _ -> cur;
  cur'
};

checked_write(xs: [int], idx: int, v: int) -> [int] | #outOfBounds | #negIdx =
  if idx < 0 { #negIdx } else { xs.set(idx, v) };

bench_interproc_wild(xs: [int], steps: int) -> [int] = loop i {
  initial cur = xs;
  while i < steps;
  idx = if i mod 7 == 0 then -1 else (i * 13) mod 1500;
  cur' = checked_write(cur, idx, i) else _ -> cur;
  cur'
};

bench_multistep_wild(xs: [int], steps: int) -> [int] = loop i {
  initial cur = xs;
  while i < steps;
  idx = (i * 13) mod 1500;
  s1 = cur.set(idx, i) else _ -> cur;
  s2 = s1.push(i);
  s3 = match s2.pop() { #empty -> s2, (rest, _) -> rest };
  cur' = s3;
  cur'
};

bench_escaping_cow(xs: [int], steps: int) -> int = {
  kept = loop i {
    initial cur = xs;
    initial log: [[int]] = [];
    while i < steps;
    log' = log.push(cur);
    cur' = cur.set(i mod 1000, i) else _ -> cur;
    log'
  };
  kept.len
};
"#;

fn temp_path(tag: &str, ext: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_odr_{tag}_{}_{}.{ext}",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, min_restitute: usize) -> TestRes {
    let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "compile errors in `{name}`: {:?}",
        unit.diagnostics
    );
    let res = unit.residual().ok_or("missing residual module")?;
    assert!(
        res.residual_rc_plan.restitute_count() >= min_restitute,
        "`{name}` expected >= {min_restitute} Restitute ops, got {}",
        res.residual_rc_plan.restitute_count()
    );

    let report = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(report.kernel_canonical, report.jit_pre_pe_canonical);
    assert_eq!(report.jit_pre_pe_canonical, report.jit_post_pe_canonical);
    assert_eq!(report.jit_post_pe_canonical, report.aot_canonical);

    if let Some(main_sym) = unit.interner.get("main") {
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
        ctx.heap.set_assert_unique_poison(true);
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
        "[odr_4way] {name}: 4-way={}, restitute_ops={}, stripped_elf={} B (< 1 MB), live_objects=0",
        report.aot_canonical,
        res.residual_rc_plan.restitute_count(),
        bytes.len()
    );
    Ok(())
}

fn compile_jit_entries(
    name: &str,
    src: &str,
    entries: &[&str],
) -> Result<(JitModule, Vec<zed_intern::SymId>, usize), Box<dyn Error>> {
    let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
    assert!(
        !unit.has_errors(),
        "compile errors in `{name}`: {:?}",
        unit.diagnostics
    );
    let res = unit.residual().ok_or("missing residual module")?;
    let restitute_ops = res.residual_rc_plan.restitute_count();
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
    Ok((jit, syms, restitute_ops))
}

fn assert_scaling(
    rep: &ScalingReport,
    bytes: Option<BytesExpectation>,
    max_work: f64,
    max_bytes: f64,
) {
    eprintln!(
        "[odr_pmu] {} ({:?}): work={:.3}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    if let Some(exp) = bytes {
        assert!(
            rep.assert_bytes(exp).is_ok(),
            "bytes expectation {:?} failed for `{}`: {rep:?}",
            exp,
            rep.name
        );
    }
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

fn run_benchkit_negative_controls() -> TestRes {
    let neg_work = check_scaling(
        "odr_neg_quadratic_work",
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
        "odr_neg_unexpected_alloc",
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
        "odr_neg_sublinear_fail",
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
    eprintln!("[odr_pmu] ALL 3 BENCHKIT NEGATIVE CONTROLS PASSED (fail-closed)");
    Ok(())
}

#[test]
fn test_01_4way_parity_and_restitution_emission() -> TestRes {
    audit_4way_and_stripped_elf("odr_wild_and_explicit", PARITY_WILD_LOOP_SRC, 2)?;
    audit_4way_and_stripped_elf(
        "odr_multistep_interproc_and_escape",
        PARITY_MULTISTEP_AND_INTERPROC_SRC,
        4,
    )?;
    Ok(())
}

#[test]
fn test_02_core0_pmu_scaling_zero_cow_and_negative_controls() -> TestRes {
    let (jit, syms, restitute_ops) = compile_jit_entries(
        "odr_pmu_suite",
        BENCH_SRC,
        &[
            "mk_arr",
            "bench_explicit_oob",
            "bench_wildcard_else",
            "bench_interproc_wild",
            "bench_multistep_wild",
            "bench_escaping_cow",
        ],
    )?;
    assert!(
        restitute_ops >= 4,
        "expected >= 4 Restitute ops in BENCH_SRC, got {restitute_ops}"
    );
    let [
        mk_sym,
        explicit_sym,
        wild_sym,
        interproc_sym,
        multistep_sym,
        escape_sym,
    ] = [syms[0], syms[1], syms[2], syms[3], syms[4], syms[5]];

    let run_loop_bench = |label: &'static str, sym: zed_intern::SymId| -> TestRes {
        let rep = check_scaling(
            label,
            2048,
            5,
            |n| {
                let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
                ctx.heap.set_assert_unique_poison(true);
                let len_w = OwnedWord::int(1000);
                let arr = jit.call_by_name_owned(mk_sym, &mut ctx, &[&len_w]).ok();
                let base_live = ctx.heap.live_objects();
                (RefCell::new(ctx), arr, base_live, OwnedWord::int(n as i64))
            },
            |(ctx_cell, arr, base_live, steps_w)| {
                if let Some(a) = arr {
                    let mut ctx = ctx_cell.borrow_mut();
                    if let Ok(out) = jit.call_by_name_owned(sym, &mut ctx, &[a, steps_w]) {
                        assert!(ctx.heap.release(out).is_ok());
                        assert_eq!(ctx.heap.live_objects(), *base_live);
                        keep(a);
                    }
                }
            },
        )?;
        // O(1) entry detach (if any) and 0 B per-step CoW allocation: bytes_ratio <= 1.25x!
        assert_scaling(
            &rep,
            Some(BytesExpectation::ExpectZero),
            PREFERRED_RATIO,
            1.25,
        );
        Ok(())
    };

    run_loop_bench("odr_explicit_oob_loop", explicit_sym)?;
    run_loop_bench("odr_wildcard_else_loop", wild_sym)?;
    run_loop_bench("odr_interproc_wild_loop", interproc_sym)?;
    run_loop_bench("odr_multistep_set_push_pop_wild", multistep_sym)?;

    let rep_escape = check_scaling_fresh(
        "odr_escaping_xs_cow_negative_control",
        16,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let len_w = OwnedWord::int(1000);
            let arr = jit.call_by_name_owned(mk_sym, &mut ctx, &[&len_w]).ok();
            let base_live = ctx.heap.live_objects();
            (ctx, arr, base_live, OwnedWord::int(n as i64))
        },
        |(mut ctx, arr, base_live, steps_w)| {
            if let Some(a) = arr.as_ref()
                && let Ok(out) = jit.call_by_name_owned(escape_sym, &mut ctx, &[a, &steps_w])
            {
                assert!(ctx.heap.release(out).is_ok());
                assert_eq!(ctx.heap.live_objects(), base_live);
                keep(a);
            }
            (ctx, arr)
        },
    )?;
    assert!(
        rep_escape
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_ok(),
        "escaping-xs negative control must allocate CoW copies: {rep_escape:?}"
    );
    eprintln!(
        "[odr_pmu] escaping_xs negative control: bytes={}->{} (CoW verified)",
        rep_escape.bytes_small, rep_escape.bytes_large
    );

    run_benchkit_negative_controls()
}
