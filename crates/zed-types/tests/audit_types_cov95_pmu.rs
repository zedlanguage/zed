//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative
//! controls for the `crates/zed-types` pre-`v0.0.1` audit:
//! - Type interning & BiMap hash-consing (`O(n)`)
//! - Semantic subtyping & BiMap emptiness (`O(n)`)
//! - Union & intersection normalization (`<= 9.0x`)
//! - Facet registry & quantization descriptor operations (`O(n)`)
//! - `O(1)` zero-allocation BiMap / carrier fast paths (`<= 1.5x`, `ExpectZero`)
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
use zed_types::quant::{FixedSpec, QuantElem};
use zed_types::{FacetRegistry, TypeArena, TypeId, is_empty, is_subtype};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const RUNS: usize = 5;

fn assert_linear(report: &ScalingReport) -> TestRes {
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
        "{} work_ratio {:.2}x exceeded cap {:.1}x",
        report.name,
        report.work_ratio,
        cap,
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
fn pmu_bimap_interning_and_subtyping_scales_linearly() -> TestRes {
    let report = check_scaling_fresh(
        "pmu_bimap_interning_subtyping",
        256,
        RUNS,
        |n| (TypeArena::new(), n),
        |(mut arena, n)| {
            let mut count = 0u64;
            for i in 0..n {
                let lo = (i as i64) * 4;
                let k = arena.int_interval(Interval::from_i64(lo, lo + 2));
                let v = arena.int_interval(Interval::from_i64(lo + 100, lo + 102));
                let bm_tot = arena.bimap(k, v, true);
                let bm_par = arena.bimap(k, v, false);
                let inv = arena.bimap_inv(bm_tot).unwrap_or(arena.never);
                let sub = is_subtype(&arena, bm_tot, bm_par).unwrap_or(false);
                let empty = is_empty(&arena, inv).unwrap_or(true);
                count = count
                    .wrapping_add(u64::from(sub))
                    .wrapping_add(u64::from(!empty));
            }
            black_box(count)
        },
    )?;
    assert_linear(&report)
}

#[test]
fn pmu_union_inter_and_subtyping_scales_linearly() -> TestRes {
    let report = check_scaling_fresh(
        "pmu_union_inter_subtyping",
        256,
        RUNS,
        |n| {
            let mut arena = TypeArena::new();
            let mut interner = Interner::new();
            let mut arms = Vec::with_capacity(n);
            for i in 0..n {
                let tag = interner.intern(&format!("t_{i}"));
                let lit = arena.int_singleton(Int::from(i as i64));
                arms.push(arena.atom_payload(tag, lit));
            }
            (arena, arms)
        },
        |(mut arena, arms)| {
            let mid = arms.len() / 2;
            let left = arena.union(arms[..mid].iter().copied());
            let all = arena.union(arms);
            let inter = arena.inter([all, left]);
            let sub = is_subtype(&arena, inter, left).unwrap_or(false);
            black_box((inter, sub))
        },
    )?;
    assert_linear(&report)
}

#[test]
fn pmu_facet_and_quant_ops_scale_linearly() -> TestRes {
    let report = check_scaling_fresh(
        "pmu_facet_quant_ops",
        256,
        RUNS,
        |n| (FacetRegistry::with_prelude(), n),
        |(reg, n)| {
            let mut acc = 0u64;
            let mut out = Vec::with_capacity(n);
            for i in 0..n {
                let frac = ((i % 16) + 1) as u16;
                let spec = FixedSpec::signed(8, frac).expect("valid fixed spec");
                let info = QuantElem::I4.info();
                let ok = reg.id_by_name("pure").is_some();
                out.push((spec, info.bits_per_elem));
                acc = acc
                    .wrapping_add(u64::from(info.bits_per_elem))
                    .wrapping_add(u64::from(ok));
            }
            keep(&out);
            black_box(acc)
        },
    )?;
    assert_linear(&report)
}

#[test]
fn pmu_o1_zero_alloc_bimap_carrier_fast_path() -> TestRes {
    struct Fx {
        arena: TypeArena,
        bimap: TypeId,
        other: TypeId,
    }
    let report = check_scaling(
        "pmu_o1_bimap_fast_path",
        256,
        RUNS,
        |n| {
            let mut arena = TypeArena::new();
            let mut arms = Vec::with_capacity(n);
            for i in 0..n {
                let lo = (i as i64) * 3;
                arms.push(arena.int_interval(Interval::from_i64(lo, lo + 1)));
            }
            let u = arena.union(arms);
            let bimap = arena.bimap(u, arena.str_ty, false);
            let other = arena.int_ty;
            Fx {
                arena,
                bimap,
                other,
            }
        },
        |fx| {
            let mut acc = 0u64;
            for _ in 0..256 {
                let c = fx.arena.carriers(black_box(fx.bimap));
                let sub = is_subtype(&fx.arena, fx.bimap, fx.other).unwrap_or(true);
                let eq = is_subtype(&fx.arena, fx.bimap, fx.bimap).unwrap_or(false);
                acc = acc
                    .wrapping_add(u64::from(c.bits()))
                    .wrapping_add(u64::from(!sub))
                    .wrapping_add(u64::from(eq));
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
        "neg_ctrl_cov95_quadratic",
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
        "neg_ctrl_cov95_unexpected_alloc",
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
