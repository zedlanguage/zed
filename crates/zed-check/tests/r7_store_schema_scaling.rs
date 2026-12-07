//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification for
//! `crates/zed-check/src/store_schema` (`R7-03b/persist-store`).
//!
//! Enforces:
//! 1. `validate_store_schema` over `64 -> 512` columns + composite unique indexes:
//!    `Linear`, `<= 9.0x` work & bytes (`MustAllocate`).
//! 2. `check_validated_migration` over `64 -> 512` columns + explicit migration steps:
//!    `Linear`, `<= 9.0x` work & bytes (`MustAllocate`).
//! 3. Steady-state `ValidatedStoreSchema` lookups (`column`, `is_primary_key`,
//!    `is_unique_column`, `unique_index`) scaling schema cardinality `64 -> 512`
//!    columns over `4_096` fixed lookups: `Sublinear` (`<= 1.5x` `O(1)` work),
//!    **`0 -> 0` B `ExpectZero`**.
//! 4. Negative controls proving quadratic scans (`WorkLimitExceeded`),
//!    unexpected allocations (`UnexpectedAllocation`), and linear scans under
//!    sublinear bounds (`SublinearLimitExceeded`) are caught.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_check::ports::PortCommitStrength;
use zed_check::store_schema::{
    MigrationMode, MigrationPlan, MigrationStep, MigrationTransformKind, StoreBackendKind,
    StoreColumnSpec, StoreFieldType, UniqueIndexSpec, VersionedStoreSchema,
    check_validated_migration, validate_store_schema,
};
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_types::TypeArena;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear(
    rep: &ScalingReport,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    eprintln!(
        "[r7_store_schema_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    if rep.work_ratio > max_work {
        return Err(format!("{} work {:.2}x > {max_work:.2}x", rep.name, rep.work_ratio).into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > max_bytes
    {
        return Err(format!("{} bytes {:.2}x > {max_bytes:.2}x", rep.name, br).into());
    }
    Ok(())
}

fn build_wide_schema(
    n_cols: usize,
    version: u64,
    interner: &mut Interner,
) -> (VersionedStoreSchema, Vec<SymId>, Vec<SymId>) {
    let span = Span::synthetic();
    let mut cols = Vec::with_capacity(n_cols);
    let mut col_syms = Vec::with_capacity(n_cols);
    let mut idx_syms = Vec::new();
    let mut idxs = Vec::new();

    let pk = interner.intern("col_0000");
    col_syms.push(pk);
    cols.push(StoreColumnSpec::new(pk, StoreFieldType::Int64, span).primary_key());

    for i in 1..n_cols {
        let sym = interner.intern(&format!("col_{i:04}"));
        col_syms.push(sym);
        let col = if i % 4 == 0 {
            StoreColumnSpec::new(sym, StoreFieldType::Int32, span).unique()
        } else if i % 4 == 1 {
            StoreColumnSpec::new(sym, StoreFieldType::Utf8String { max_len: Some(64) }, span)
                .nullable()
        } else if i % 4 == 2 {
            StoreColumnSpec::new(sym, StoreFieldType::Bytes { max_len: Some(32) }, span)
                .with_default()
        } else {
            StoreColumnSpec::new(sym, StoreFieldType::Int64, span)
        };
        cols.push(col);
        if i % 8 == 3 {
            let idx_name = interner.intern(&format!("idx_{i:04}"));
            idx_syms.push(idx_name);
            idxs.push(UniqueIndexSpec {
                name: idx_name,
                columns: vec![pk, sym],
                span,
            });
        }
    }

    let schema = VersionedStoreSchema {
        name: interner.intern("wide_store"),
        version,
        kind: StoreBackendKind::Postgres,
        commit_strength: PortCommitStrength::Transactional,
        schema_artifact: "db/wide_store.sql".to_owned(),
        columns: cols,
        unique_indexes: idxs,
        span,
    };
    (schema, col_syms, idx_syms)
}

const fn sp() -> Span {
    Span::synthetic()
}

#[test]
fn r7_store_schema_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. O(|cols| + |indexes|) pinned schema validation: 64 -> 512 cols.
    let rep_validate = check_scaling(
        "store_schema_validate_64_to_512",
        64,
        3,
        |n| {
            let mut interner = Interner::new();
            let arena = TypeArena::new();
            let (schema, _, _) = build_wide_schema(n, 1, &mut interner);
            (schema, arena, interner)
        },
        |(schema, arena, interner)| {
            let mut out = Vec::with_capacity(8);
            for _ in 0..8 {
                if let Ok(val) = validate_store_schema(schema, arena, interner) {
                    out.push(val);
                }
            }
            black_box(out)
        },
    )?;
    assert_linear(
        &rep_validate,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 2. O(|from| + |to| + |steps|) schema migration verification: 64 -> 512 cols.
    let rep_migrate = check_scaling(
        "store_schema_migration_verify_64_to_512",
        64,
        3,
        |n| {
            let mut interner = Interner::new();
            let arena = TypeArena::new();
            let (v1, col_syms, _) = build_wide_schema(n, 1, &mut interner);
            let mut v2 = v1.clone();
            v2.version = 2;
            let mut steps = Vec::new();
            let xform = interner.intern("widen_or_backfill");
            for (i, col) in v2.columns.iter_mut().enumerate().skip(1) {
                if i % 4 == 0 {
                    col.field_type = StoreFieldType::Int64;
                } else if i % 4 == 1 {
                    col.nullable = false;
                    steps.push(MigrationStep {
                        kind: MigrationTransformKind::CoalesceNull {
                            column: col_syms[i],
                            transform_name: xform,
                        },
                        span: sp(),
                    });
                }
            }
            let plan = MigrationPlan {
                from_version: 1,
                to_version: 2,
                steps,
                mode: MigrationMode::StrictLossless,
                span: sp(),
            };
            let vf = validate_store_schema(&v1, &arena, &interner).ok();
            let vt = validate_store_schema(&v2, &arena, &interner).ok();
            (vf, vt, plan, arena, interner)
        },
        |(vf, vt, plan, arena, interner)| {
            let mut out = Vec::with_capacity(8);
            if let (Some(from_v), Some(to_v)) = (vf.as_ref(), vt.as_ref()) {
                for _ in 0..8 {
                    if let Ok(rep) = check_validated_migration(from_v, to_v, plan, arena, interner)
                    {
                        out.push(rep);
                    }
                }
            }
            black_box(out)
        },
    )?;
    assert_linear(
        &rep_migrate,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 3. Steady-state ValidatedStoreSchema lookups scaling schema cardinality 64 -> 512 cols
    //    with fixed 4_096 lookups: O(1) Sublinear (<= 1.5x work), 0 -> 0 B ExpectZero.
    let rep_query = check_scaling(
        "store_schema_steady_query_o1_cardinality_64_to_512",
        64,
        3,
        |n_cols| {
            let mut interner = Interner::new();
            let arena = TypeArena::new();
            let (schema, col_syms, idx_syms) = build_wide_schema(n_cols, 1, &mut interner);
            let validated = validate_store_schema(&schema, &arena, &interner).ok();
            (validated, col_syms, idx_syms)
        },
        |(validated, col_syms, idx_syms)| {
            let mut hits = 0usize;
            if let Some(val) = validated.as_ref() {
                let c_len = col_syms.len();
                let i_len = idx_syms.len();
                for k in 0..4_096usize {
                    let c = col_syms[(k.wrapping_mul(131)) % c_len];
                    let ix = idx_syms[(k.wrapping_mul(37)) % i_len];
                    hits = hits
                        .wrapping_add(usize::from(val.column(c).is_some()))
                        .wrapping_add(usize::from(val.is_primary_key(c)))
                        .wrapping_add(usize::from(val.is_unique_column(c)))
                        .wrapping_add(usize::from(val.unique_index(ix).is_some()));
                }
            }
            black_box(hits)
        },
    )?;
    eprintln!(
        "[r7_store_schema_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep_query.name,
        rep_query.metric,
        rep_query.work_ratio,
        rep_query.work_small,
        rep_query.work_large,
        rep_query.bytes_ratio,
        rep_query.bytes_small,
        rep_query.bytes_large,
    );
    rep_query.assert_bytes(BytesExpectation::ExpectZero)?;
    rep_query.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    // 4. Negative controls: quadratic work, ExpectZero alloc, and Sublinear check.
    let neg_quad = check_scaling(
        "store_schema_neg_control_quadratic",
        128,
        2,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    if !matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })) {
        return Err(format!("expected WorkLimitExceeded, got {neg_quad:?}").into());
    }

    let neg_alloc = check_scaling(
        "store_schema_neg_control_expect_zero",
        64,
        2,
        |n| n,
        |&n| black_box(vec![42u64; n]),
    )?;
    if !matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ) {
        return Err("expected UnexpectedAllocation for ExpectZero negative control".into());
    }

    let neg_sub = check_scaling(
        "store_schema_neg_control_sublinear",
        512,
        2,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| {
            let mut sum = 0u64;
            for &x in xs {
                sum = sum.wrapping_add(black_box(x));
            }
            black_box(sum)
        },
    )?;
    if !matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ) {
        return Err("expected SublinearLimitExceeded for sublinear negative control".into());
    }
    Ok(())
}
