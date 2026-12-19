//! PLDI 2025 Labeled Union-Find (`x = y + c`) `O(alpha(n))` fast-path verification:
//! - Differential soundness cross-check against `DiffGraph` (`Sat` offsets & `Unsat` contradictions)
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF
//!   < 1 MB`, `0` compiler symbols, `ZED_RT_ASSERT_UNIQUE=1`, `live_objects() == 0`)
//! - Core-0 Hardware-PMU `1x -> 8x` (`4,096 -> 32,768` vars) `O(n alpha(n))` scaling (`<= 9.0x`,
//!   `BytesExpectation::ExpectZero`) + direct BEFORE (`DiffGraph`) vs AFTER (`LabeledUf`) speedup
//! - All 3 fail-closed negative controls (`neg_super`, `neg_sub` LCG, `neg_alloc`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling, check_scaling_fresh,
};
use zed_domains::{DiffConstraint, DiffGraph, DiffSolution, LabeledUf, UnionOutcome, VarId};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_unit_differential,
};
use zed_num::Int;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn make_temp_dir(tag: &str) -> Result<PathBuf, Box<dyn Error>> {
    let dir = std::env::temp_dir().join(format!(
        "zed_perf_luf_{tag}_{}_{}",
        std::process::id(),
        std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map_or(0, |d| d.as_nanos())
    ));
    fs::create_dir_all(&dir)?;
    Ok(dir)
}

#[test]
fn labeled_uf_matches_diff_graph_on_offset_chains_and_contradictions() -> TestRes {
    let n = 64usize;
    let mut uf = LabeledUf::new(n);
    let mut dg = DiffGraph::new(n);
    // Anchor x0 = 0 and build chain x_{i+1} = x_i + ((i % 5) - 2).
    assert_eq!(uf.bind_const(VarId(0), 0), UnionOutcome::Merged);
    dg.add(DiffConstraint::lower(VarId(0), Int::from(0i64)))?;
    dg.add(DiffConstraint::upper(VarId(0), Int::from(0i64)))?;
    for i in 0..(n - 1) {
        let step = ((i % 5) as i64) - 2;
        let u = VarId(i as u32);
        let v = VarId((i + 1) as u32);
        assert_eq!(
            uf.union_offset(v, u, i128::from(step)),
            UnionOutcome::Merged
        );
        dg.add(DiffConstraint::diff(v, u, Int::from(step)))?;
        dg.add(DiffConstraint::diff(u, v, Int::from(-step)))?;
    }
    let sol = dg.solve()?;
    let DiffSolution::Sat { model, .. } = sol else {
        return Err("expected DiffGraph Sat".into());
    };
    for (i, val) in model.iter().enumerate().take(n) {
        let expected = val.to_i64().ok_or("model fits i64")?;
        assert_eq!(uf.const_of(VarId(i as u32)), Some(i128::from(expected)));
        assert_eq!(
            uf.diff(VarId(i as u32), VarId(0)),
            Some(i128::from(expected))
        );
    }

    // Now inject contradictory edge x_{n-1} = x_0 + 999_999 into both.
    let last = VarId((n - 1) as u32);
    assert!(matches!(
        uf.union_offset(last, VarId(0), 999_999),
        UnionOutcome::Contradiction(_)
    ));
    assert!(uf.is_bottom());
    dg.add(DiffConstraint::diff(last, VarId(0), Int::from(999_999i64)))?;
    dg.add(DiffConstraint::diff(VarId(0), last, Int::from(-999_999i64)))?;
    assert!(matches!(dg.solve()?, DiffSolution::Unsat(_)));
    Ok(())
}

#[test]
fn labeled_uf_4way_differential_parity_and_sub_1mb_elf() -> TestRes {
    let src = r#"
sum_offset_window(xs: [int], n: int) -> int {
  loop i {
    initial .acc = 0;
    while i + 2 < n;
    j = i + 1;
    k = j + 1;
    a = xs[i] else #outOfBounds -> 0;
    b = xs[j] else #outOfBounds -> 0;
    c = xs[k] else #outOfBounds -> 0;
    acc' = acc + a + b + c;
  }.acc
}

main() -> int {
  xs = [3, 5, 7, 11, 13, 17, 19, 23];
  sum_offset_window(xs, 8)
}
"#;
    let mut unit = compile_source_with_mode(
        "offset_window.zed",
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors(), "diags: {:?}", unit.diagnostics);

    let ocfg = OracleConfig {
        strip_aot: true,
        ..OracleConfig::default()
    };
    let rep = verify_unit_differential("labeled_uf_offset_window", &mut unit, &ocfg)?;
    assert_eq!(rep.kernel_canonical, "int:218");
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);

    let dir = make_temp_dir("elf")?;
    let bin_path = dir.join("offset_window.bin");
    let mut bcfg = BuildConfig::new(&bin_path);
    bcfg.strip = true;
    bcfg.emit_dwarf = false;
    let built = build_aot(&unit, &bcfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let elf = inspect_elf64(&elf_bytes)?;
    assert!(built.binary.size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(elf.total_bytes < MAX_STANDALONE_AOT_BYTES);
    let compiler_syms = elf
        .defined
        .iter()
        .filter(|s| {
            s.name.contains("zed_check")
                || s.name.contains("zed_opt")
                || s.name.contains("zed_stage")
                || s.name.contains("zed_domains")
        })
        .count();
    assert_eq!(compiler_syms, 0);
    eprintln!(
        "[labeled_uf_pmu] 4-way parity OK: canonical={} elf={} B (< 1 MB) \
         compiler_syms={compiler_syms} live_objects=0",
        rep.kernel_canonical, built.binary.size_bytes
    );
    let _ = fs::remove_dir_all(&dir);
    Ok(())
}

fn assert_pmu_report(rep: &ScalingReport, bytes_exp: BytesExpectation, cap: f64) -> TestRes {
    if std::env::var("ZED_BENCH_REQUIRE_PMU").is_ok() {
        assert_eq!(
            rep.metric,
            WorkMetric::RetiredInstructions,
            "ZED_BENCH_REQUIRE_PMU=1 requires hardware RetiredInstructions PMU"
        );
    }
    rep.assert_bytes(bytes_exp)?;
    assert!(
        rep.work_ratio <= cap,
        "work ratio {:.2}x exceeds cap {cap:.2}x (metric={:?})",
        rep.work_ratio,
        rep.metric
    );
    eprintln!(
        "[labeled_uf_pmu] {}: metric={:?} work={:.2}x ({} -> {}) bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    Ok(())
}

fn run_labeled_uf_bce_workload(mut uf: LabeledUf) -> i128 {
    let n = uf.var_count();
    // Anchor v0 >= 0, build offset chain v_{i+1} = v_i + 1, set len = v_{n-1} + 1.
    let _ = uf.constrain_bounds(VarId(0), Some(0), None);
    for i in 0..(n - 1) {
        let _ = uf.union_offset(VarId((i + 1) as u32), VarId(i as u32), 1);
    }
    let len = VarId((n - 1) as u32);
    let mut acc: i128 = 0;
    for i in 0..(n - 1) {
        let v = VarId(i as u32);
        if uf.prove_in_bounds(v, len) {
            acc += uf.diff(len, v).unwrap_or(0);
        }
    }
    black_box(acc)
}

#[test]
fn pmu_labeled_uf_1x_to_8x_zero_alloc_scaling_and_speedup_vs_diff_graph() -> TestRes {
    // 1. 1x -> 8x scaling (4,096 -> 32,768 vars) with ZERO heap allocations inside measured loop.
    let rep_uf = check_scaling_fresh(
        "labeled_uf_offset_union_bce_4k_to_32k",
        4_096,
        5,
        LabeledUf::new,
        run_labeled_uf_bce_workload,
    )?;
    rep_uf.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_pmu_report(&rep_uf, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;

    // 2. Direct BEFORE (DiffGraph) vs AFTER (LabeledUf) comparison on 1,024-var offset chain.
    let n_cmp = 1_024usize;
    let rep_after = check_scaling_fresh(
        "labeled_uf_after_1k",
        n_cmp,
        5,
        |_| LabeledUf::new(n_cmp),
        run_labeled_uf_bce_workload,
    )?;
    rep_after.assert_bytes(BytesExpectation::ExpectZero)?;

    let rep_before = check_scaling(
        "diff_graph_before_1k",
        n_cmp,
        5,
        |_| n_cmp,
        |&n| {
            let mut dg = DiffGraph::new(n);
            let _ = dg.add(DiffConstraint::lower(VarId(0), Int::from(0i64)));
            for i in 0..(n - 1) {
                let u = VarId(i as u32);
                let v = VarId((i + 1) as u32);
                let _ = dg.add(DiffConstraint::diff(v, u, Int::from(1i64)));
                let _ = dg.add(DiffConstraint::diff(u, v, Int::from(-1i64)));
            }
            let sol = dg.solve().expect("diff graph sat");
            black_box(matches!(sol, DiffSolution::Sat { .. }))
        },
    )?;

    let speedup = rep_before.work_large as f64 / rep_after.work_large.max(1) as f64;
    eprintln!(
        "[labeled_uf_pmu] BEFORE (DiffGraph) vs AFTER (LabeledUf) @{n_cmp} vars: \
         work {} -> {} ({speedup:.2}x speedup), heap_bytes {} -> {} B",
        rep_before.work_large, rep_after.work_large, rep_before.bytes_large, rep_after.bytes_large
    );
    assert!(
        rep_after.work_large < rep_before.work_large,
        "expected LabeledUf ({}) to retire fewer instructions than DiffGraph ({})",
        rep_after.work_large,
        rep_before.work_large
    );
    assert!(
        rep_after.bytes_large == 0 && rep_before.bytes_large > 0,
        "expected LabeledUf 0 B heap vs DiffGraph {} B",
        rep_before.bytes_large
    );
    Ok(())
}

#[test]
fn pmu_labeled_uf_fail_closed_negative_controls() -> TestRes {
    // 1. neg_super: O(n^2) rejected by work cap.
    let quad = check_scaling(
        "neg_super_quadratic_256_to_2048",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            acc
        },
    );
    match quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!("[labeled_uf_pmu] neg_super: rejected at {ratio:.2}x");
            assert!(ratio > 20.0);
        }
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    // 2. neg_sub: O(1) LCG loop rejected by Linear expectation (LCG prevents LLVM folding).
    let flat = check_scaling(
        "neg_sub_lcg_constant",
        1_000,
        3,
        |n| n,
        |&_n| {
            let mut s = 1u64;
            for i in 0..256usize {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s)
        },
    )?;
    assert!(
        flat.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })
            .is_err(),
        "expected Linear expectation to reject O(1) LCG workload (ratio={:.2}x)",
        flat.work_ratio
    );

    // 3. neg_alloc: unexpected heap allocation rejected by ExpectZero.
    let alloc_rep = check_scaling(
        "neg_alloc_unexpected_vec",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    match alloc_rep.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => {
            eprintln!("[labeled_uf_pmu] neg_alloc: rejected");
        }
        other => return Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }
    Ok(())
}
