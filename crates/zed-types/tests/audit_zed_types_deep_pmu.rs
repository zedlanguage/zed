//! Hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative controls
//! for the deep `crates/zed-types` audit:
//! - Arena hash-consing & structural interning (`O(n)`)
//! - Union & intersection normalization (`O(n log n)` / `<= 9.0x`)
//! - DNF emptiness & semantic subtyping over `n`-arm compound/scalar unions (`<= 9.0x`)
//! - `O(1)` zero-allocation fast-path classifiers (`carriers`, `full_carriers`,
//!   `contains_mu`, `mu_free_depth`, carrier-disjoint `is_subtype`)
//! - Fail-closed negative controls (quadratic work + unexpected allocation)

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, check_scaling_fresh, keep,
};
use zed_domains::Interval;
use zed_intern::Interner;
use zed_num::Int;
use zed_types::{TypeArena, TypeId, is_empty, is_subtype};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn assert_linear_scaling(report: &ScalingReport) -> TestRes {
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    let cap = if cfg!(debug_assertions) {
        HARD_LIMIT_RATIO
    } else {
        PREFERRED_RATIO
    };
    assert!(
        report.work_ratio <= cap,
        "{} work_ratio {:.2}x exceeded cap {:.1}x (preferred {:.1}x, hard {:.1}x)",
        report.name,
        report.work_ratio,
        cap,
        PREFERRED_RATIO,
        HARD_LIMIT_RATIO,
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = report.bytes_ratio.ok_or("expected bytes ratio")?;
    assert!(
        br <= PREFERRED_RATIO,
        "{} bytes_ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        br,
        PREFERRED_RATIO,
    );
    Ok(())
}

#[test]
fn pmu_arena_hash_consing_scales_linearly() -> TestRes {
    let report = check_scaling_fresh(
        "pmu_arena_hash_consing",
        256,
        RUNS,
        |n| {
            let mut interner = Interner::new();
            let syms: Vec<_> = (0..n).map(|i| interner.intern(&format!("k{i}"))).collect();
            (TypeArena::new(), syms)
        },
        |(mut arena, syms)| {
            let int_ty = arena.int_ty;
            let mut last = arena.never;
            for (i, &sym) in syms.iter().enumerate() {
                let lit = arena.int_singleton(Int::from(i as i64));
                let rec = arena.closed_record([(sym, lit)]);
                let tup = arena.tuple([rec, int_ty]);
                // Second interning hits the hash-cons table in O(1).
                let tup_hit = arena.tuple([rec, int_ty]);
                debug_assert_eq!(tup, tup_hit);
                last = tup_hit;
            }
            black_box(last)
        },
    )?;
    assert_linear_scaling(&report)
}

#[test]
fn pmu_union_inter_normalization_scales_linearly() -> TestRes {
    let report = check_scaling_fresh(
        "pmu_union_inter_normalization",
        256,
        RUNS,
        |n| {
            let mut interner = Interner::new();
            let mut arena = TypeArena::new();
            let mut atoms = Vec::with_capacity(n);
            let mut ints = Vec::with_capacity(n);
            for i in 0..n {
                let sym = interner.intern(&format!("tag_{i}"));
                atoms.push(arena.atom(sym));
                let lo = (i as i64) * 4;
                ints.push(arena.int_interval(Interval::from_i64(lo, lo + 1)));
            }
            (arena, atoms, ints)
        },
        |(mut arena, atoms, ints)| {
            let u_atoms = arena.union(atoms);
            let u_ints = arena.union(ints);
            let combined = arena.union([u_atoms, u_ints]);
            let narrowed = arena.inter([combined, arena.int_ty]);
            black_box((u_atoms, u_ints, narrowed))
        },
    )?;
    assert_linear_scaling(&report)
}

#[test]
fn pmu_dnf_emptiness_and_subtyping_scales_linearly() -> TestRes {
    struct DnfFixture {
        arena: TypeArena,
        sub: TypeId,
        sup: TypeId,
        diff: TypeId,
    }
    let report = check_scaling(
        "pmu_dnf_emptiness_subtyping",
        128,
        RUNS,
        |n| {
            let mut interner = Interner::new();
            let mut arena = TypeArena::new();
            let mut sub_arms = Vec::with_capacity(n);
            let mut sup_arms = Vec::with_capacity(n + 1);
            for i in 0..n {
                let sym = interner.intern(&format!("arm_{i}"));
                let arm = arena.atom(sym);
                sub_arms.push(arm);
                sup_arms.push(arm);
            }
            let extra = interner.intern("extra_arm");
            sup_arms.push(arena.atom(extra));
            let sub = arena.union(sub_arms);
            let sup = arena.union(sup_arms);
            let diff = arena.diff(sub, sup);
            DnfFixture {
                arena,
                sub,
                sup,
                diff,
            }
        },
        |fx| {
            let empty = is_empty(black_box(&fx.arena), fx.diff).unwrap_or(false);
            let sub_ok = is_subtype(black_box(&fx.arena), fx.sub, fx.sup).unwrap_or(false);
            assert!(empty && sub_ok);
            black_box((empty, sub_ok))
        },
    )?;
    assert_linear_scaling(&report)
}

#[test]
fn pmu_o1_fast_path_classifiers_constant_and_zero_alloc() -> TestRes {
    struct FastFixture {
        arena: TypeArena,
        lhs: TypeId,
        rhs: TypeId,
    }
    let report = check_scaling(
        "pmu_o1_fast_path_classifiers",
        256,
        RUNS,
        |n| {
            let mut interner = Interner::new();
            let mut arena = TypeArena::new();
            let mut lhs_arms = Vec::with_capacity(n);
            let mut rhs_arms = Vec::with_capacity(n);
            for i in 0..n {
                let s = interner.intern(&format!("a_{i}"));
                lhs_arms.push(arena.atom(s));
                let lo = (i as i64) * 3;
                rhs_arms.push(arena.int_interval(Interval::from_i64(lo, lo + 1)));
            }
            let lhs = arena.union(lhs_arms);
            let rhs = arena.union(rhs_arms);
            FastFixture { arena, lhs, rhs }
        },
        |fx| {
            // Execute 256 O(1) classifier + carrier-disjoint checks so PMU signal > noise.
            let mut acc = 0u64;
            for _ in 0..256 {
                let c1 = fx.arena.carriers(black_box(fx.lhs));
                let c2 = fx.arena.full_carriers(black_box(fx.rhs));
                let mu = fx.arena.contains_mu(black_box(fx.lhs));
                let fd = fx.arena.mu_free_depth(black_box(fx.rhs));
                let id_sub = is_subtype(&fx.arena, fx.lhs, fx.lhs).unwrap_or(false);
                let disj_sub = is_subtype(&fx.arena, fx.lhs, fx.rhs).unwrap_or(true);
                acc = acc
                    .wrapping_add(u64::from(c1.bits()))
                    .wrapping_add(u64::from(c2.bits()))
                    .wrapping_add(u64::from(mu))
                    .wrapping_add(u64::from(fd))
                    .wrapping_add(u64::from(id_sub))
                    .wrapping_add(u64::from(!disj_sub));
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_deep_types_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i as u64).wrapping_mul(j as u64)));
                }
            }
            keep(&acc);
            acc
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling(
        "neg_ctrl_deep_types_unexpected_alloc",
        32,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            let sum: u64 = v.iter().copied().sum();
            keep(&v);
            black_box(sum)
        },
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
