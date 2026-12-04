//! Snapshot isolation (`F-20`), persistent AVL rotation stress, and fail-closed
//! `u64::MAX` generation-overflow regressions for [`Store`] and [`StoreTxn`]
//! (`R5-01a/port-audit`, `design/03-05 §5.2`, `design/06-04 §4.3 #27`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_rt::{
    CommitStrength, ResourceFinalizerRegistry, Store, StoreColType, StoreColumn, StoreError,
    StoreKind, StoreRow, StoreSchema, StoreTxn, StoreValue, TxnLifecycleState, Word, builtin_atom,
};

type TestRes = Result<(), Box<dyn Error>>;

fn kv_schema() -> Result<StoreSchema, StoreError> {
    StoreSchema::new(
        "kv_snap",
        StoreKind::Kv,
        CommitStrength::Transactional,
        vec![
            StoreColumn::new("id", StoreColType::Int64).primary_key(),
            StoreColumn::new("val", StoreColType::Utf8String { max_len: Some(64) }),
        ],
    )
}

fn row(id: i64, val: &str) -> StoreRow {
    StoreRow::new()
        .with_col("id", StoreValue::Int(id))
        .with_col("val", StoreValue::Utf8(val.to_owned()))
}

fn commit_put(
    store: &mut Store,
    reg: &mut ResourceFinalizerRegistry<Store>,
    key: &str,
    r: StoreRow,
) -> Result<u64, StoreError> {
    let mut tx = StoreTxn::begin(store, reg)?;
    tx.put(key, r);
    tx.commit(store, reg)
}

#[test]
fn f20_snapshot_isolation_zero_read_skew_and_write_conflict() -> TestRes {
    let mut store = Store::new(kv_schema()?);
    let mut reg: ResourceFinalizerRegistry<Store> = ResourceFinalizerRegistry::new();

    // Advance store to base_gen = 5 with k1 = "old".
    for g in 1..=5i64 {
        let val = if g == 5 { "old" } else { "warm" };
        assert_eq!(
            commit_put(&mut store, &mut reg, "k1", row(g, val))?,
            g as u64
        );
    }
    assert_eq!(store.generation(), 5);
    assert_eq!(store.snapshot_arena_nodes(), 1);

    // tx1 opens at base_gen = 5 and reads k1 ("old").
    let mut tx1 = StoreTxn::begin(&mut store, &mut reg)?;
    assert_eq!(tx1.base_gen(), 5);
    assert_eq!(
        tx1.get(&store, "k1")?.get("val"),
        Some(&StoreValue::Utf8("old".to_owned()))
    );
    assert!(matches!(
        tx1.get(&store, "k2"),
        Err(StoreError::NotFound { .. })
    ));

    // tx2 commits k2 = "new" and updates k1 = "updated" at gen = 6.
    let mut tx2 = StoreTxn::begin(&mut store, &mut reg)?;
    tx2.put("k2", row(2, "new"));
    tx2.put("k1", row(1, "updated"));
    assert_eq!(tx2.commit(&mut store, &mut reg)?, 6);
    assert_eq!(
        store.get("k1")?.get("val"),
        Some(&StoreValue::Utf8("updated".to_owned()))
    );
    assert_eq!(
        store.get("k2")?.get("val"),
        Some(&StoreValue::Utf8("new".to_owned()))
    );

    // Zero read-skew: tx1 MUST still see k2 as absent and k1 as "old" from gen = 5!
    assert!(matches!(
        tx1.get(&store, "k2"),
        Err(StoreError::NotFound { .. })
    ));
    assert_eq!(
        tx1.get(&store, "k1")?.get("val"),
        Some(&StoreValue::Utf8("old".to_owned()))
    );

    // Read-your-own-writes overlay: staged put & staged delete overlay the gen = 5 snapshot.
    tx1.put("k2", row(20, "staged"));
    assert_eq!(
        tx1.get(&store, "k2")?.get("val"),
        Some(&StoreValue::Utf8("staged".to_owned()))
    );
    tx1.delete("k1");
    assert!(matches!(
        tx1.get(&store, "k1"),
        Err(StoreError::NotFound { .. })
    ));

    // Committing tx1 writing conflicting keys MUST still fail with #collision!
    assert!(matches!(
        tx1.commit(&mut store, &mut reg),
        Err(StoreError::Collision { .. })
    ));
    assert_eq!(
        store.get("k1")?.get("val"),
        Some(&StoreValue::Utf8("updated".to_owned()))
    );
    assert_eq!(
        store.get("k2")?.get("val"),
        Some(&StoreValue::Utf8("new".to_owned()))
    );

    // Concurrent deletion isolation: tx4 pinned at gen = 6 still reads k1 after tx3 deletes k1.
    let mut tx4 = StoreTxn::begin(&mut store, &mut reg)?;
    let mut tx3 = StoreTxn::begin(&mut store, &mut reg)?;
    tx3.delete("k1");
    assert_eq!(tx3.commit(&mut store, &mut reg)?, 7);
    assert!(matches!(store.get("k1"), Err(StoreError::NotFound { .. })));
    assert_eq!(
        tx4.get(&store, "k1")?.get("val"),
        Some(&StoreValue::Utf8("updated".to_owned()))
    );
    // Disjoint write on tx4 succeeds cleanly at gen = 8!
    tx4.put("k3", row(3, "disjoint"));
    assert_eq!(tx4.commit(&mut store, &mut reg)?, 8);
    assert_eq!(
        store.get("k3")?.get("val"),
        Some(&StoreValue::Utf8("disjoint".to_owned()))
    );
    assert!(store.audit_unconsumed_txns().is_ok());
    Ok(())
}

#[test]
fn f20_avl_all_four_rotations_persistent_and_inplace_oracle_parity() -> TestRes {
    // 1. In-place mode (active_txn_count == 1): exercise LL, LR, RR, RL rotations + overwrites.
    let mut store_ip = Store::new(kv_schema()?);
    let mut reg_ip: ResourceFinalizerRegistry<Store> = ResourceFinalizerRegistry::new();
    let mut oracle_ip: BTreeMap<String, Option<StoreRow>> = BTreeMap::new();
    let patterns: [&[&str]; 4] = [
        &["k30", "k20", "k10"], // LL -> rotate_right
        &["k35", "k31", "k33"], // LR -> rotate_left + rotate_right
        &["k40", "k50", "k60"], // RR -> rotate_left
        &["k70", "k90", "k80"], // RL -> rotate_right + rotate_left
    ];
    let mut seq = 0i64;
    for batch in patterns {
        for &k in batch {
            seq += 1;
            let r = row(seq, k);
            commit_put(&mut store_ip, &mut reg_ip, k, r.clone())?;
            oracle_ip.insert(k.to_owned(), Some(r));
        }
    }
    // 12 distinct keys inserted in-place => exactly 12 arena nodes!
    assert_eq!(store_ip.snapshot_arena_nodes(), 12);
    // Overwriting an existing key in-place allocates 0 extra arena nodes!
    let updated = row(999, "k33_v2");
    commit_put(&mut store_ip, &mut reg_ip, "k33", updated.clone())?;
    oracle_ip.insert("k33".to_owned(), Some(updated));
    assert_eq!(store_ip.snapshot_arena_nodes(), 12);
    for (k, expected) in &oracle_ip {
        assert_eq!(store_ip.get(k).ok(), expected.as_ref());
    }

    // 2. Persistent mode (concurrent snapshots held open): exercise LL, LR, RR, RL rotations,
    //    updates, and deletes while verifying EVERY historical snapshot matches its BTreeMap!
    let mut store = Store::new(kv_schema()?);
    let mut reg: ResourceFinalizerRegistry<Store> = ResourceFinalizerRegistry::new();
    let mut oracle: BTreeMap<String, Option<StoreRow>> = BTreeMap::new();
    let mut pinned: Vec<(StoreTxn, BTreeMap<String, Option<StoreRow>>)> = Vec::new();

    // Capture gen = 0 empty snapshot.
    pinned.push((StoreTxn::begin(&mut store, &mut reg)?, oracle.clone()));

    let keys_order = [
        "m30", "m20", "m10", // LL
        "m35", "m31", "m33", // LR
        "m40", "m50", "m60", // RR
        "m70", "m90", "m80", // RL
        "m05", "m25", "m45", "m65", "m85", "m95", "m15", "m55", "m75", "m32", "m34", "m81",
    ];
    for (i, &k) in keys_order.iter().enumerate() {
        let r = row(i as i64, &format!("v{i}"));
        commit_put(&mut store, &mut reg, k, r.clone())?;
        oracle.insert(k.to_owned(), Some(r));
        pinned.push((StoreTxn::begin(&mut store, &mut reg)?, oracle.clone()));
    }
    // Overwrite and delete existing keys under persistent mode.
    let mut tx_mut = StoreTxn::begin(&mut store, &mut reg)?;
    let r_new = row(500, "m33_updated");
    tx_mut.put("m33", r_new.clone());
    tx_mut.delete("m10");
    tx_mut.commit(&mut store, &mut reg)?;
    oracle.insert("m33".to_owned(), Some(r_new));
    oracle.insert("m10".to_owned(), None);

    // Every single pinned historical snapshot MUST match its exact historical oracle!
    for (tx, expected_map) in &pinned {
        for &k in &keys_order {
            let want = expected_map.get(k).and_then(Option::as_ref);
            let got = tx.get(&store, k).ok();
            assert_eq!(got, want, "snapshot base_gen={} key={k}", tx.base_gen());
        }
    }
    // Verify latest store matches final oracle.
    for &k in &keys_order {
        let want = oracle.get(k).and_then(Option::as_ref);
        assert_eq!(store.get(k).ok(), want);
    }

    // Wrong-store lookup & post-abort lookup fail closed with TxnAlreadyConsumed!
    let other_store = Store::new(kv_schema()?);
    let first_id = pinned[0].0.txn_id();
    assert_eq!(
        pinned[0].0.get(&other_store, "m30"),
        Err(StoreError::TxnAlreadyConsumed { txn_id: first_id })
    );
    let released = reg.release_all(&mut store);
    assert_eq!(released, pinned.len());
    assert_eq!(
        pinned[0].0.get(&store, "m30"),
        Err(StoreError::TxnAlreadyConsumed { txn_id: first_id })
    );
    assert!(store.audit_unconsumed_txns().is_ok());
    Ok(())
}

#[test]
fn f20_generation_overflow_fails_closed_at_u64_max() -> TestRes {
    let schema = kv_schema()?;
    let mut store = Store::with_initial_generation(schema.clone(), u64::MAX - 1);
    let mut reg: ResourceFinalizerRegistry<Store> = ResourceFinalizerRegistry::new();
    assert_eq!(store.generation(), u64::MAX - 1);

    // Final valid transition reaches u64::MAX.
    let mut tx_ok = StoreTxn::begin(&mut store, &mut reg)?;
    tx_ok.put("k_last", row(1, "fits"));
    assert_eq!(tx_ok.commit(&mut store, &mut reg)?, u64::MAX);
    assert_eq!(store.generation(), u64::MAX);

    // Single-key Put, multi-key batch, and empty commit ALL fail closed at u64::MAX!
    let mut tx_single = StoreTxn::begin(&mut store, &mut reg)?;
    tx_single.put("k_over", row(2, "overflow"));
    let err_single = tx_single.commit(&mut store, &mut reg);
    assert_eq!(err_single, Err(StoreError::GenerationOverflow));
    assert_eq!(
        err_single.err().map(|e| e.to_atom_word()),
        Some(Word::atom(builtin_atom::INT_OVERFLOW))
    );

    let mut tx_batch = StoreTxn::begin(&mut store, &mut reg)?;
    tx_batch.put("k_a", row(3, "a"));
    tx_batch.put("k_b", row(4, "b"));
    assert_eq!(
        tx_batch.commit(&mut store, &mut reg),
        Err(StoreError::GenerationOverflow)
    );

    let tx_empty = StoreTxn::begin(&mut store, &mut reg)?;
    let empty_id = tx_empty.txn_id();
    assert_eq!(
        tx_empty.commit(&mut store, &mut reg),
        Err(StoreError::GenerationOverflow)
    );
    assert_eq!(
        store.txn_state(empty_id),
        Some(TxnLifecycleState::RolledBack)
    );
    assert_eq!(store.generation(), u64::MAX);
    assert_eq!(store.active_txn_count(), 0);
    assert!(store.audit_unconsumed_txns().is_ok());
    assert_eq!(
        store.get("k_last")?.get("val"),
        Some(&StoreValue::Utf8("fits".to_owned()))
    );
    assert!(matches!(
        store.get("k_over"),
        Err(StoreError::NotFound { .. })
    ));

    // Direct u64::MAX initial store also fails closed immediately.
    let mut store_max = Store::with_initial_generation(schema, u64::MAX);
    let mut reg_max: ResourceFinalizerRegistry<Store> = ResourceFinalizerRegistry::new();
    let mut tx = StoreTxn::begin(&mut store_max, &mut reg_max)?;
    tx.put("x", row(9, "no"));
    assert_eq!(
        tx.commit(&mut store_max, &mut reg_max),
        Err(StoreError::GenerationOverflow)
    );
    assert!(store_max.is_empty());
    Ok(())
}
