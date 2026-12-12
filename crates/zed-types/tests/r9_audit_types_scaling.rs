//! Hardware-PMU `1x -> 8x` scaling benchmarks and fail-closed negative controls
//! for the adversarial audit complexity fixes in `crates/zed-types/src/`:
//! - T2 (`coll_lookup.rs`): `classify_lookup` over `F`-field record + `F`-atom union key
//! - T3/T4 (`record_ops.rs`, `union_project.rs`): DAG-memoized record/projection queries
//! - T5 (`mu_check.rs`, `mu_analysis.rs`): `validate_mu` + `is_fold_eligible` over deep `Mu`
//! - T8 (`arena_ops.rs`): `emit_int_union` associative span + finite-run coalescing
//! - Negative controls: quadratic work-limit failure and `ExpectZero` allocation failure

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling, check_scaling_fresh, keep,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_types::{
    CanonicalIntervalSet, ClosedInterval, LookupOutcome, TypeArena, TypeId, classify_lookup,
    interval_set_to_type, is_fold_eligible, project_record_field, record_field_type, record_fields,
    validate_mu,
};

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
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x exceeded preferred {:.1}x (hard cap {:.1}x)",
        report.name,
        report.work_ratio,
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
fn t2_classify_record_lookup_scales_linearly() -> TestRes {
    let report = check_scaling_fresh(
        "t2_classify_record_lookup",
        64,
        RUNS,
        |n| {
            let mut interner = Interner::new();
            let mut arena = TypeArena::new();
            let int_ty = arena.int_ty;
            let mut fields = Vec::with_capacity(n);
            let mut keys = Vec::with_capacity(n);
            for i in 0..n {
                let s = interner.intern(&format!("f{i}"));
                let val_ty = if i % 2 == 0 { int_ty } else { arena.str_ty };
                fields.push((s, val_ty));
                keys.push(arena.atom(s));
            }
            let rec = arena.closed_record(fields);
            let key_union = arena.union(keys);
            (arena, rec, key_union)
        },
        |(mut arena, rec, key_union)| {
            let out = classify_lookup(&mut arena, black_box(rec), black_box(key_union));
            assert!(matches!(out, LookupOutcome::Total(_)));
            black_box(out)
        },
    )?;
    assert_linear(&report)
}

#[test]
fn t3_t4_dag_memo_record_and_projection_scale_linearly() -> TestRes {
    let report = check_scaling_fresh(
        "t3_t4_dag_memo_record_projection",
        64,
        RUNS,
        |n| {
            let mut interner = Interner::new();
            let x = interner.intern("x");
            let y = interner.intern("y");
            let z = interner.intern("z");
            let mut arena = TypeArena::new();
            let (int_ty, str_ty) = (arena.int_ty, arena.str_ty);
            let mut dag = arena.record([(x, int_ty), (y, str_ty)]);
            for i in 0..n {
                let li = arena.int_singleton(Int::from(i as i64));
                let extra = arena.record([(x, int_ty), (y, str_ty), (z, li)]);
                dag = if i % 2 == 0 {
                    arena.union([dag, extra])
                } else {
                    arena.inter([dag, extra])
                };
            }
            (arena, dag, x)
        },
        |(mut arena, dag, x)| {
            let a = record_field_type(&mut arena, black_box(dag), x);
            let b = record_fields(&mut arena, black_box(dag));
            let c = project_record_field(&mut arena, black_box(dag), x);
            black_box((a, b, c))
        },
    )?;
    assert_linear(&report)
}

#[test]
fn t5_mu_validate_and_fold_eligible_scale_linearly() -> TestRes {
    struct MuFixture {
        arena: TypeArena,
        body: TypeId,
        mu_ty: TypeId,
    }
    let report = check_scaling(
        "t5_mu_validate_and_fold_eligible",
        128,
        RUNS,
        |n| {
            let mut arena = TypeArena::new();
            let int_ty = arena.int_ty;
            let nil = arena.tuple([]);
            let mut chain = arena.mu_var(0);
            for _ in 0..n {
                chain = arena.tuple([int_ty, chain]);
            }
            let body = arena.union([nil, chain]);
            let mu_ty = arena.mu(None, body).unwrap_or(arena.never);
            MuFixture { arena, body, mu_ty }
        },
        |fx| {
            let v = validate_mu(black_box(&fx.arena), fx.body);
            let f = is_fold_eligible(black_box(&fx.arena), fx.mu_ty);
            assert!(v.is_ok() && f);
            black_box((v.is_ok(), f))
        },
    )?;
    assert_linear(&report)
}

#[test]
fn t8_emit_int_union_coalescing_scales_nlogn() -> TestRes {
    let report = check_scaling_fresh(
        "t8_emit_int_union_coalescing",
        256,
        RUNS,
        |n| {
            let mut arena = TypeArena::new();
            let mut members = Vec::with_capacity(n * 2);
            for i in (0..n).rev() {
                let base = (i * 5) as i64;
                let lo = ClosedInterval {
                    lo: base,
                    hi: base + 1,
                };
                let sp_ty = interval_set_to_type(
                    &mut arena,
                    &CanonicalIntervalSet::from_intervals(vec![lo]),
                );
                let lit_ty = arena.int_singleton(Int::from(base + 2));
                members.push(sp_ty);
                members.push(lit_ty);
            }
            (arena, members)
        },
        |(mut arena, members)| black_box(arena.union(members)),
    )?;
    assert_linear(&report)
}

#[test]
fn negative_controls_quadratic_work_and_unexpected_alloc_fail_closed() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_types_quadratic",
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
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on O(n^2) loop, got {quad:?}"
    );

    let alloc_rep = check_scaling(
        "neg_ctrl_types_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let mut v = Vec::with_capacity(n);
            for i in 0..n {
                v.push(black_box(i as u64));
            }
            keep(&v);
            v.len()
        },
    )?;
    let alloc_check = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_check, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation under ExpectZero, got {alloc_check:?}"
    );
    Ok(())
}
