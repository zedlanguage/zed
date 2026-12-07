//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification for
//! `crates/zed-rt/src/persist_store` (`R7-03b/persist-store`).
//!
//! Enforces:
//! 1. `PersistTxn` commit (with BLAKE3 hash-chained WAL append + unique-index checks)
//!    & rollback cycle over `256 -> 2_048` txns: `Linear`, `<= 9.0x` work & bytes (`MustAllocate`).
//! 2. BLAKE3-paged snapshot checkpoint + reopen recovery over `256 -> 2_048` rows:
//!    `Linear`, `<= 9.0x` work & bytes (`MustAllocate`).
//! 3. Transactional schema migration over `256 -> 2_048` rows:
//!    `Linear`, `<= 9.0x` work & bytes (`MustAllocate`).
//! 4. Steady-state `PersistStore::get` lookups scaling table cardinality `512 -> 4_096`
//!    live rows over `4_096` fixed lookups: `Sublinear` (`<= 2.0x` `O(log N)` work),
//!    **`0 -> 0` B `ExpectZero`**.
//! 5. Zero-alloc Step-2 `onAbort(rollback)` over `64 -> 512` stores x `8` concurrent open txns
//!    (`512 -> 4_096` txns): `Linear`, `<= 9.0x` work, **`0 -> 0` B `ExpectZero`**.
//! 6. Negative controls proving quadratic work, unexpected allocations, and linear scans
//!    under sublinear limits are all caught.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_rt::persist_store::{
    MemoryJournal, PersistConfig, PersistError, PersistStore, PersistTxn, RuntimeMigrationPlan,
    RuntimeMigrationStep, UniqueIndexDef, ValueTransform, VersionedSchema,
};
use zed_rt::{
    CommitStrength, ResourceFinalizerRegistry, StoreColType, StoreColumn, StoreKind, StoreRow,
    StoreSchema, StoreValue,
};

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
        "[r7_persist_store_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn bench_schema(version: u64, widen_val: bool) -> Result<VersionedSchema, PersistError> {
    let val_ty = if widen_val {
        StoreColType::Int64
    } else {
        StoreColType::Int32
    };
    let mut cols = vec![
        StoreColumn::new("id", StoreColType::Int64).primary_key(),
        StoreColumn::new("val", val_ty),
        StoreColumn::new("tag", StoreColType::Int64).unique(),
    ];
    if widen_val {
        cols.push(StoreColumn::new("tier", StoreColType::Int64));
    }
    let base = StoreSchema::new(
        "bench_kv",
        StoreKind::Kv,
        CommitStrength::Transactional,
        cols,
    )?;
    VersionedSchema::new(
        version,
        base,
        vec![UniqueIndexDef::new(
            "idx_id_tag",
            vec!["id".to_owned(), "tag".to_owned()],
        )],
    )
}

fn make_row(i: i64) -> StoreRow {
    StoreRow::new()
        .with_col("id", StoreValue::Int(i))
        .with_col("val", StoreValue::Int(i * 3))
        .with_col("tag", StoreValue::Int(i * 7 + 1))
}

fn populate_store(n: usize) -> Result<(PersistStore, Vec<String>), PersistError> {
    let schema = bench_schema(1, false)?;
    let mut store = PersistStore::open_memory(schema, PersistConfig::default())?;
    let mut reg = ResourceFinalizerRegistry::new();
    let mut keys = Vec::with_capacity(n);
    let mut tx = PersistTxn::begin(&mut store, &mut reg)?;
    for i in 0..n {
        let key = format!("k{i:06}");
        tx.put(key.clone(), make_row(i as i64));
        keys.push(key);
    }
    let _ = tx.commit(&mut store, &mut reg)?;
    Ok((store, keys))
}

#[test]
fn r7_persist_store_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. PersistTxn commit (BLAKE3 WAL append + unique indexes) & rollback: 256 -> 2_048 txns.
    let rep_txn = check_scaling_fresh(
        "persist_store_txn_wal_commit_rollback_256_to_2048",
        256,
        3,
        |n| {
            let store = bench_schema(1, false)
                .and_then(|s| PersistStore::open_memory(s, PersistConfig::default()))
                .ok();
            let reg: ResourceFinalizerRegistry<PersistStore> = ResourceFinalizerRegistry::new();
            let keys: Vec<String> = (0..n).map(|i| format!("k{i:06}")).collect();
            let rows: Vec<StoreRow> = (0..n).map(|i| make_row(i as i64)).collect();
            (store, reg, keys, rows)
        },
        |(mut store_opt, mut reg, keys, rows)| {
            let mut gens = 0u64;
            if let Some(store) = store_opt.as_mut() {
                for (idx, (k, r)) in keys.into_iter().zip(rows).enumerate() {
                    if let Ok(mut tx) = PersistTxn::begin(store, &mut reg) {
                        tx.put(k, r);
                        if idx % 4 == 0 {
                            let _ = tx.rollback(store, &mut reg);
                        } else if let Ok(g) = tx.commit(store, &mut reg) {
                            gens = gens.wrapping_add(g);
                        }
                    }
                }
            }
            black_box((store_opt, reg, gens))
        },
    )?;
    // 1. PersistTxn commit (BTreeMap rows + O(1) unique indexes => <= 9.0x work & bytes).
    assert_linear(
        &rep_txn,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 2. BLAKE3 paged snapshot checkpoint + reopen recovery: 256 -> 2_048 rows.
    let rep_snap = check_scaling_fresh(
        "persist_store_blake3_checkpoint_and_reopen_256_to_2048",
        256,
        3,
        |n| {
            let schema = bench_schema(1, false).ok();
            let store = populate_store(n).ok().map(|(s, _)| s);
            (schema, store)
        },
        |(schema_opt, store_opt)| {
            let out = if let (Some(schema), Some(mut store)) = (schema_opt, store_opt)
                && let Ok(pages) = store.checkpoint()
                && let Ok(journal) = store.into_memory_journal()
                && let Ok(reopened) =
                    PersistStore::reopen_memory(journal, schema, PersistConfig::default())
            {
                Some((reopened, pages))
            } else {
                None
            };
            black_box(out)
        },
    )?;
    assert_linear(
        &rep_snap,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 3. Transactional schema migration over 256 -> 2_048 live rows.
    let rep_mig = check_scaling_fresh(
        "persist_store_schema_migration_256_to_2048",
        256,
        3,
        |n| {
            let store = populate_store(n).ok().map(|(s, _)| s);
            let target = bench_schema(2, true).ok();
            let plan = RuntimeMigrationPlan::empty()
                .with_step(RuntimeMigrationStep::BackfillColumn {
                    to: "tier".to_owned(),
                    default_value: StoreValue::Int(1),
                })
                .with_step(RuntimeMigrationStep::ConvertColumn {
                    from: "val".to_owned(),
                    to: "val".to_owned(),
                    transform: ValueTransform::Identity,
                });
            (store, target, plan)
        },
        |(store_opt, target_opt, plan)| {
            let out = if let (Some(mut store), Some(target)) = (store_opt, target_opt) {
                let rep = store.apply_migration(target, &plan).ok();
                Some((store, rep))
            } else {
                None
            };
            black_box(out)
        },
    )?;
    assert_linear(
        &rep_mig,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 4. Steady-state PersistStore::get lookups scaling table cardinality 512 -> 4_096 live rows
    //    with fixed 4_096 lookups: O(log N) Sublinear (<= 2.0x work), 0 -> 0 B ExpectZero.
    let rep_get = check_scaling(
        "persist_store_steady_get_ologn_cardinality_512_to_4096",
        512,
        3,
        |n_rows| populate_store(n_rows).ok(),
        |built| {
            let mut acc = 0usize;
            if let Some((store, keys)) = built.as_ref() {
                let klen = keys.len();
                for i in 0..4_096usize {
                    let idx = i.wrapping_mul(131) % klen;
                    if let Ok(row) = store.get(black_box(keys[idx].as_str())) {
                        acc = acc.wrapping_add(row.columns().len());
                    }
                }
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[r7_persist_store_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep_get.name,
        rep_get.metric,
        rep_get.work_ratio,
        rep_get.work_small,
        rep_get.work_large,
        rep_get.bytes_ratio,
        rep_get.bytes_small,
        rep_get.bytes_large,
    );
    rep_get.assert_bytes(BytesExpectation::ExpectZero)?;
    rep_get.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;

    // 5. Zero-alloc Step-2 onAbort(rollback) across 64 -> 512 stores x 8 concurrent open txns.
    let rep_abort = check_scaling_fresh(
        "persist_store_step2_on_abort_zero_alloc_512_to_4096",
        64,
        3,
        |n_scopes| {
            let mut scopes = Vec::with_capacity(n_scopes);
            if let Ok(schema) = bench_schema(1, false) {
                for _ in 0..n_scopes {
                    if let Ok(mut store) =
                        PersistStore::open_memory(schema.clone(), PersistConfig::default())
                    {
                        let mut reg: ResourceFinalizerRegistry<PersistStore> =
                            ResourceFinalizerRegistry::new();
                        let mut txns = Vec::with_capacity(8);
                        for _ in 0..8 {
                            if let Ok(tx) = PersistTxn::begin(&mut store, &mut reg) {
                                txns.push(tx);
                            }
                        }
                        scopes.push((store, reg, txns));
                    }
                }
            }
            scopes
        },
        |mut scopes| {
            let mut total = 0usize;
            for (store, reg, txns) in &mut scopes {
                total = total.wrapping_add(reg.release_all(store));
                black_box(txns.len());
            }
            black_box((scopes, total))
        },
    )?;
    assert_linear(
        &rep_abort,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        1.0,
    )?;

    // 6. Negative controls: quadratic work, ExpectZero alloc, and Sublinear limit.
    let neg_quad = check_scaling(
        "persist_store_neg_control_quadratic",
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
        "persist_store_neg_control_expect_zero",
        64,
        2,
        |n| n,
        |&n| black_box(vec![7u64; n]),
    )?;
    if !matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ) {
        return Err("expected UnexpectedAllocation for ExpectZero negative control".into());
    }

    let neg_sub = check_scaling(
        "persist_store_neg_control_sublinear",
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

fn prep_pipeline_inputs(n: usize) -> (Vec<String>, Vec<String>, Vec<StoreRow>) {
    let put = (0..n).map(|i| format!("p{i:06}")).collect();
    let del = (0..n.saturating_sub(2))
        .map(|i| format!("p{i:06}"))
        .collect();
    let rows = (0..n).map(|i| make_row((i as i64) + 1)).collect();
    (put, del, rows)
}

fn run_overlapping_pipeline(
    store: &mut PersistStore,
    reg: &mut ResourceFinalizerRegistry<PersistStore>,
    (put_keys, del_keys, rows): (Vec<String>, Vec<String>, Vec<StoreRow>),
) -> (u64, usize) {
    let mut gens = 0u64;
    if let Ok(mut cur_tx) = PersistTxn::begin(store, reg) {
        let mut del_it = del_keys.into_iter();
        for (i, (key, row)) in put_keys.into_iter().zip(rows).enumerate() {
            cur_tx.put(key, row);
            if i >= 2
                && let Some(del_key) = del_it.next()
            {
                cur_tx.delete(del_key);
            }
            if let Ok(next_tx) = PersistTxn::begin(store, reg) {
                if let Ok(g) = cur_tx.commit(store, reg) {
                    gens = gens.wrapping_add(g);
                }
                cur_tx = next_tx;
            }
        }
        let retained = store.stats().retained_mvcc_history;
        let _ = cur_tx.rollback(store, reg);
        return (gens, retained);
    }
    (gens, 0)
}

#[test]
fn persist_overlapping_txn_churn_64_to_512() -> TestRes {
    let rep = check_scaling_fresh(
        "persist_overlapping_txn_churn_64_to_512",
        64,
        3,
        |n| {
            let store = bench_schema(1, false)
                .and_then(|s| PersistStore::open_memory(s, PersistConfig::default()))
                .ok();
            let reg: ResourceFinalizerRegistry<PersistStore> = ResourceFinalizerRegistry::new();
            (store, reg, prep_pipeline_inputs(n))
        },
        |(mut store_opt, mut reg, inputs)| {
            let mut gens = 0u64;
            if let Some(store) = store_opt.as_mut() {
                let (g, retained) = run_overlapping_pipeline(store, &mut reg, inputs);
                assert!(g > 0 && retained <= 8);
                gens = g;
            }
            black_box((store_opt, reg, gens))
        },
    )?;
    assert_linear(
        &rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    let measure_retained = |n: usize, hold_snapshot: bool| -> Result<usize, PersistError> {
        let mut st = PersistStore::open_memory(bench_schema(1, false)?, PersistConfig::default())?;
        let mut reg = ResourceFinalizerRegistry::new();
        let held = if hold_snapshot {
            Some(PersistTxn::begin(&mut st, &mut reg)?)
        } else {
            None
        };
        let (gens, retained) = run_overlapping_pipeline(&mut st, &mut reg, prep_pipeline_inputs(n));
        assert!(gens > 0);
        if let Some(h) = held {
            h.rollback(&mut st, &mut reg)?;
        }
        Ok(retained)
    };
    let (h1, h8) = (measure_retained(64, false)?, measure_retained(512, false)?);
    assert!((h8 as f64) / (h1.max(1) as f64) <= 1.5);
    let (n1, n8) = (measure_retained(64, true)?, measure_retained(512, true)?);
    assert!((n8 as f64) / (n1.max(1) as f64) > 1.5);
    Ok(())
}

fn build_wal_journal(n_frames: usize) -> Option<(VersionedSchema, MemoryJournal)> {
    let schema = bench_schema(1, false).ok()?;
    let mut store = PersistStore::open_memory(schema.clone(), PersistConfig::default()).ok()?;
    let mut reg = ResourceFinalizerRegistry::new();
    for i in 0..n_frames {
        let mut tx = PersistTxn::begin(&mut store, &mut reg).ok()?;
        tx.put(format!("w{i:06}"), make_row((i as i64) + 1));
        let _ = tx.commit(&mut store, &mut reg).ok()?;
    }
    let journal = store.into_memory_journal().ok()?;
    Some((schema, journal))
}

#[test]
fn persist_recover_wal_64_to_512_frames() -> TestRes {
    let rep = check_scaling_fresh(
        "persist_recover_wal_64_to_512_frames",
        64,
        3,
        |n| (build_wal_journal(n), n),
        |(built, n)| {
            let mut gens = 0u64;
            let reopened = built.and_then(|(schema, journal)| {
                let st =
                    PersistStore::reopen_memory(journal, schema, PersistConfig::default()).ok()?;
                gens = st.generation();
                assert_eq!(gens, n as u64);
                Some(st)
            });
            assert!(gens > 0);
            black_box((reopened, gens))
        },
    )?;
    assert_linear(
        &rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;
    // Negative control: WAL replay MUST fail ExpectZero.
    assert!(matches!(
        rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
