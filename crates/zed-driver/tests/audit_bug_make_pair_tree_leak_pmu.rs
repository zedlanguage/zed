//! P0 soundness regression, 4-way `< 1 MB` stripped ELF parity, and Core-0 hardware-PMU
//! `1x -> 8x` scaling tests for cross-representation `RcOp::TryReuse` (`NichedPtr <-> BoxedWord`
//! and mismatched niche sentinels) in `zed-codegen`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, build_aot,
    compile_source_with_mode, run_jit, run_tests_file_with_mode, verify_differential_with_mode,
};
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const PAIR_TREE_HEADER: &str = r#"
type PairTree = #leaf | (PairTree, PairTree);
local make_pair_tree(d: int[0..=10]) -> PairTree = if d == 0 { #leaf } else {
  (make_pair_tree(d - 1), make_pair_tree(d - 1))
};
local check_pair_tree(t: PairTree) -> int = match t {
  #leaf -> 1,
  (l, r) -> 1 + check_pair_tree(l) + check_pair_tree(r),
};
"#;

const STANDALONE_PAIR_TREE_D6: &str = r#"
type PairTree = #leaf | (PairTree, PairTree);
local make_pair_tree(d: int[0..=10]) -> PairTree = if d == 0 { #leaf } else {
  (make_pair_tree(d - 1), make_pair_tree(d - 1))
};
local check_pair_tree(t: PairTree) -> int = match t {
  #leaf -> 1,
  (l, r) -> 1 + check_pair_tree(l) + check_pair_tree(r),
};
main() -> int = check_pair_tree(make_pair_tree(6));
"#;

const MINIMAL_REPRO_D6: &str = r#"
type PairTree = #leaf | (PairTree, PairTree);
local make_pair_tree(d: int[0..=10]) -> PairTree = if d == 0 { #leaf } else {
  (make_pair_tree(d - 1), make_pair_tree(d - 1))
};
local check_pair_tree(t: PairTree) -> int = match t {
  #leaf -> 1,
  (l, r) -> 1 + check_pair_tree(l) + check_pair_tree(r),
};
local escaping_pair_loop(n: int) -> (int, int) = loop i {
  initial acc: (int, int) = (1, 2);
  while i < n;
  acc' = (acc[1], acc[0] + acc[1]);
  acc'
};
main() -> bool {
  a = check_pair_tree(make_pair_tree(6)) == 127;
  esc = escaping_pair_loop(6);
  a && esc[0] == 21 && esc[1] == 34
}
"#;

const MINIMAL_REPRO_D1: &str = r#"
type PairTree = #leaf | (PairTree, PairTree);
local make_pair_tree(d: int[0..=10]) -> PairTree = if d == 0 { #leaf } else {
  (make_pair_tree(d - 1), make_pair_tree(d - 1))
};
local check_pair_tree(t: PairTree) -> int = match t {
  #leaf -> 1,
  (l, r) -> 1 + check_pair_tree(l) + check_pair_tree(r),
};
local escaping_pair_loop(n: int) -> (int, int) = loop i {
  initial acc: (int, int) = (1, 2);
  while i < n;
  acc' = (acc[1], acc[0] + acc[1]);
  acc'
};
main() -> bool {
  a = check_pair_tree(make_pair_tree(1)) == 3;
  esc = escaping_pair_loop(6);
  a && esc[0] == 21 && esc[1] == 34
}
"#;

const REVERSE_MISMATCH_SOURCE: &str = r#"
type PairTree = #leaf | (PairTree, PairTree);
local make_pair_tree(d: int[0..=10]) -> PairTree = if d == 0 { #leaf } else {
  (make_pair_tree(d - 1), make_pair_tree(d - 1))
};
local check_pair_tree(t: PairTree) -> int = match t {
  #leaf -> 1,
  (l, r) -> 1 + check_pair_tree(l) + check_pair_tree(r),
};
local make_boxed_pair(x: int) -> (int, int) = (x, x + 1);
local sum_boxed_pair(p: (int, int)) -> int = p[0] + p[1];
main() -> bool {
  s = sum_boxed_pair(make_boxed_pair(10));
  t = check_pair_tree(make_pair_tree(4));
  s == 21 && t == 31
}
"#;

const MISMATCHED_SENTINEL_SOURCE: &str = r#"
type PairTreeA = #leafA | (PairTreeA, PairTreeA);
type PairTreeB = #leafB | (PairTreeB, PairTreeB);
local make_a(d: int[0..=10]) -> PairTreeA = if d == 0 { #leafA } else {
  (make_a(d - 1), make_a(d - 1))
};
local check_a(t: PairTreeA) -> int = match t {
  #leafA -> 1,
  (l, r) -> 1 + check_a(l) + check_a(r),
};
local make_b(d: int[0..=10]) -> PairTreeB = if d == 0 { #leafB } else {
  (make_b(d - 1), make_b(d - 1))
};
local check_b(t: PairTreeB) -> int = match t {
  #leafB -> 1,
  (l, r) -> 1 + check_b(l) + check_b(r),
};
main() -> bool {
  a = check_a(make_a(4)) == 31;
  b = check_b(make_b(4)) == 31;
  a && b
}
"#;

const NICHED_REUSE_AND_ATOM_SOURCE: &str = r#"
type MultiTree = #leaf | #alt | (MultiTree, MultiTree);
local make_multi(d: int[0..=6], alt: bool) -> MultiTree = if d == 0 {
  if alt { #alt } else { #leaf }
} else {
  (make_multi(d - 1, alt), make_multi(d - 1, !alt))
};
local swap_multi(t: MultiTree) -> MultiTree = match t {
  #leaf -> #leaf,
  #alt -> #alt,
  (l, r) -> (swap_multi(r), swap_multi(l)),
};
local count_multi(t: MultiTree) -> int = match t {
  #leaf -> 1,
  #alt -> 2,
  (l, r) -> count_multi(l) + count_multi(r),
};
local check_atom(t: MultiTree) -> bool = t is #_;
main() -> bool {
  t = swap_multi(make_multi(3, false));
  a = check_atom(#alt);
  b = !check_atom(t);
  a && b && count_multi(t) == 12
}
"#;

const PAIR_TREE_PMU_SOURCE: &str = r#"
type PairTree = #leaf | (PairTree, PairTree);
local make_pair_tree(d: int[0..=10]) -> PairTree = if d == 0 { #leaf } else {
  (make_pair_tree(d - 1), make_pair_tree(d - 1))
};
local check_pair_tree(t: PairTree) -> int = match t {
  #leaf -> 1,
  (l, r) -> 1 + check_pair_tree(l) + check_pair_tree(r),
};
bench_pair_tree_reps(n: int) -> int = loop i {
  initial acc = 0;
  while i < n;
  acc' = acc + check_pair_tree(make_pair_tree(5));
  acc'
};
main() -> int = bench_pair_tree_reps(4);
"#;

fn run_cfg(use_residual: bool, opt_level: OptLevel, enable_proof_opts: bool) -> RunConfig {
    RunConfig {
        use_residual,
        opt_level,
        enable_proof_opts,
        ..RunConfig::default()
    }
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .and_then(|p| p.parent())
        .map(PathBuf::from)
        .unwrap_or_else(|| PathBuf::from("."))
}

fn assert_all_modes_zero_leak(name: &str, src: &str, expected: &str) -> TestRes {
    let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
    for cfg in [
        run_cfg(false, OptLevel::Fast, false),
        run_cfg(true, OptLevel::Fast, true),
        run_cfg(false, OptLevel::Speed, true),
        run_cfg(true, OptLevel::Speed, true),
    ] {
        let out = run_jit(&unit, &cfg, None)?;
        assert_eq!(out.canonical, expected, "{name} cfg={cfg:?}");
        assert_eq!(out.live_objects, 0, "{name} leak cfg={cfg:?}");
    }
    Ok(())
}

#[test]
fn cross_repr_try_reuse_d1_sigsegv_d6_leak_reverse_and_sentinel_regressions() -> TestRes {
    for (depth, expected) in [(0, "int:1"), (1, "int:3"), (3, "int:15"), (6, "int:127")] {
        let src = format!(
            "{PAIR_TREE_HEADER}\nmain() -> int = check_pair_tree(make_pair_tree({depth}));"
        );
        assert_all_modes_zero_leak(&format!("standalone_d{depth}"), &src, expected)?;
    }
    assert_all_modes_zero_leak("repro_d1_was_sigsegv", MINIMAL_REPRO_D1, "bool:true")?;
    assert_all_modes_zero_leak("repro_d6_was_63_leak", MINIMAL_REPRO_D6, "bool:true")?;
    assert_all_modes_zero_leak(
        "reverse_boxed_to_niched",
        REVERSE_MISMATCH_SOURCE,
        "bool:true",
    )?;
    assert_all_modes_zero_leak(
        "mismatched_niche_sentinels",
        MISMATCHED_SENTINEL_SOURCE,
        "bool:true",
    )?;
    assert_all_modes_zero_leak(
        "niched_reuse_and_atom",
        NICHED_REUSE_AND_ATOM_SOURCE,
        "bool:true",
    )?;
    Ok(())
}

#[test]
fn part19_wave_opts_full_suite_proof_opts_zero_leaks() -> TestRes {
    let part19 = repo_root().join("zed/tests/part19_wave_opts_and_runtime_parity_test.zed");
    for cfg in [
        run_cfg(false, OptLevel::Fast, true),
        run_cfg(true, OptLevel::Fast, true),
        run_cfg(false, OptLevel::Speed, true),
        run_cfg(true, OptLevel::Speed, true),
    ] {
        let sum = run_tests_file_with_mode(&part19, &cfg, DotAssign)?;
        assert_eq!(sum.failed, 0, "part19 cfg={cfg:?} cases={:?}", sum.cases);
        assert_eq!(sum.passed, 7, "part19 expected 7/7 pass for cfg={cfg:?}");
    }
    Ok(())
}

#[test]
fn pair_tree_and_repro_4way_differential_and_stripped_elf_under_1mb() -> TestRes {
    for (name, src, expected) in [
        ("pair_tree_4way", STANDALONE_PAIR_TREE_D6, "int:127"),
        ("repro_d6_4way", MINIMAL_REPRO_D6, "bool:true"),
    ] {
        let diff = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
        assert_eq!(
            [
                diff.kernel_canonical.as_str(),
                diff.jit_pre_pe_canonical.as_str(),
                diff.jit_post_pe_canonical.as_str(),
                diff.aot_canonical.as_str(),
            ],
            [expected; 4]
        );
        assert!(diff.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

        let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
        let elf_p = std::env::temp_dir().join(format!("zed_{name}_{}.bin", std::process::id()));
        let _ = fs::remove_file(&elf_p);
        let mut bcfg = BuildConfig::new(elf_p.clone());
        bcfg.strip = true;
        let _ = build_aot(&unit, &bcfg)?;
        let bytes = fs::read(&elf_p)?;
        let _ = fs::remove_file(&elf_p);
        let audit = check_standalone_elf(
            &bytes,
            COMPILER_SYMBOL_DENYLIST,
            Some(MAX_STANDALONE_AOT_BYTES),
        )?;
        assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES && audit.debug_bytes == 0);
        assert!(extract_elf_rpaths(&bytes)?.is_empty());
        eprintln!(
            "[p0_4way] {name} canonical={} stripped_elf={} B debug_bytes={} live_objects=0",
            diff.aot_canonical, audit.total_bytes, audit.debug_bytes
        );
    }
    Ok(())
}

#[test]
fn pair_tree_core0_pmu_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let unit = compile_source_with_mode(
        "pair_tree_pmu",
        PAIR_TREE_PMU_SOURCE,
        CompileConfig::default(),
        DotAssign,
    )?;
    let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
    let jcfg = JitConfig {
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let fid = res
        .residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| unit.interner.resolve(f.name) == Some("bench_pair_tree_reps"))
        .map(|(id, _)| id)
        .ok_or("missing bench_pair_tree_reps")?;

    let mut ctx = RtContext::default();
    let rep = check_scaling(
        "bench_pair_tree_reps",
        8,
        64,
        |n| n,
        |&n| {
            let arg = OwnedWord::int(i64::try_from(n).unwrap_or(8));
            if let Ok(out) = jit.call_func_owned(fid, &mut ctx, &[&arg]) {
                let _ = (
                    black_box(out.as_ref(&ctx.heap).is_ok()),
                    ctx.heap.release(out),
                );
            }
            let _ = ctx.heap.release(arg);
        },
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    eprintln!(
        "[p0_pmu] {} {:?} {:.2}x ({}->{}) b={:?}",
        rep.name, rep.metric, rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_ratio
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 2.0 })?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} {:.2}x",
        rep.name,
        rep.work_ratio
    );

    let quad = check_scaling(
        "p0_neg_quad",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let alloc_rep = check_scaling(
        "p0_neg_alloc",
        64,
        512,
        |n| n,
        |&n| {
            black_box((0..n as u64).collect::<Vec<u64>>().len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
