//! Linear [`StoreTxn`] carrying `mustConsume(by: [commit, rollback])` and
//! Step-2 `onAbort(rollback)` registration (`design/05-06 §4.1`, `R5-01a/resilience`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::iter_drop::{ResourceFinalizerRegistry, ResourceId};
use crate::port_types::ResourceConsumeContract;
use crate::store::{SnapshotRoot, Store};
use crate::store_schema::{StoreError, StoreRow};

/// Lifecycle state of one transaction allocated by [`Store`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TxnLifecycleState {
    /// Transaction is open and not yet consumed.
    Active,
    /// Transaction was explicitly consumed via [`StoreTxn::commit`].
    Committed,
    /// Transaction was explicitly consumed via [`StoreTxn::rollback`] (or failed commit).
    RolledBack,
    /// Transaction was unwound during Step-2 abnormal stop-release via `onAbort(rollback)`.
    Aborted,
}

/// Audit record reported when an open [`StoreTxn`] was never consumed by
/// `commit`, `rollback`, or Step-2 `onAbort(rollback)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UnconsumedTxnViolation {
    /// Leaked transaction identifier.
    pub txn_id: u64,
    /// Associated finalizer handle in [`ResourceFinalizerRegistry`].
    pub resource_id: ResourceId,
    /// Author's remediation message from `mustConsume(by: [commit, rollback], else: "...")`.
    pub else_msg: String,
}

/// Pending mutation buffered inside an open [`StoreTxn`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TxnWrite {
    /// Insert or replace the row at key.
    Put(StoreRow),
    /// Delete the row at key (leaves a generation tombstone for collision checks).
    Delete,
}

/// Linear transactional handle governed by
/// `with mustConsume(by: [commit, rollback], else: "...")` and `with onAbort(rollback)`.
///
/// Registers an `onAbort(rollback)` finalizer in [`ResourceFinalizerRegistry`]
/// on [`Self::begin`] and unregisters cleanly upon explicit [`Self::commit`] or
/// [`Self::rollback`]. Abnormal Step-2 shutdown (`release_all`) rolls back open
/// transactions with **zero heap allocations**. Dropping `StoreTxn` normally
/// without `commit` or `rollback` never commits staged writes and leaves the
/// transaction flagged as unconsumed in [`Store::audit_unconsumed_txns`].
#[derive(Debug)]
pub struct StoreTxn {
    store_id: u64,
    slot_idx: usize,
    txn_id: u64,
    base_gen: u64,
    snapshot_root: SnapshotRoot,
    resource_id: ResourceId,
    writes: BTreeMap<String, TxnWrite>,
    consumed: bool,
}

impl StoreTxn {
    /// Returns the normative `mustConsume` / `onAbort` linear resource contract
    /// for `StoreTxn` (`design/05-06 §4.1`).
    #[must_use]
    pub fn contract() -> ResourceConsumeContract {
        ResourceConsumeContract {
            type_name: "StoreTxn".to_owned(),
            consumers: vec!["commit".to_owned(), "rollback".to_owned()],
            else_msg:
                "StoreTxn must be explicitly consumed by `commit` or `rollback` before scope exit"
                    .to_owned(),
            on_abort: Some("rollback".to_owned()),
        }
    }

    /// Begins a new generation-stamped transaction and registers its Step-2
    /// `onAbort(rollback)` finalizer in `registry`.
    pub fn begin(
        store: &mut Store,
        registry: &mut ResourceFinalizerRegistry<Store>,
    ) -> Result<Self, StoreError> {
        Self::begin_with_deps(store, registry, &[])
    }

    /// Begins a transaction depending on parent resources `deps` (e.g. a parent
    /// store connection) so Step-2 `onAbort(rollback)` unwinds transactions before parents.
    pub fn begin_with_deps(
        store: &mut Store,
        registry: &mut ResourceFinalizerRegistry<Store>,
        deps: &[ResourceId],
    ) -> Result<Self, StoreError> {
        let store_id = store.store_id();
        let base_gen = store.generation();
        let snapshot_root = store.current_snapshot_root();
        let (slot_idx, txn_id) = store.alloc_txn_slot(snapshot_root);
        let resource_id =
            match registry.register("StoreTxn::onAbort(rollback)", deps, move |s: &mut Store| {
                s.on_abort_finalize(store_id, slot_idx, txn_id);
            }) {
                Ok(id) => id,
                Err(err) => {
                    let _ = store.mark_rolled_back(slot_idx, txn_id);
                    return Err(StoreError::ResourceRegistry(err));
                }
            };
        store.bind_txn_resource(slot_idx, resource_id);
        Ok(Self {
            store_id,
            slot_idx,
            txn_id,
            base_gen,
            snapshot_root,
            resource_id,
            writes: BTreeMap::new(),
            consumed: false,
        })
    }

    /// Unique identifier of the [`Store`] that created this transaction.
    #[must_use]
    pub const fn store_id(&self) -> u64 {
        self.store_id
    }

    /// Unique monotonically assigned transaction identifier.
    #[must_use]
    pub const fn txn_id(&self) -> u64 {
        self.txn_id
    }

    /// Store generation observed when this transaction began.
    #[must_use]
    pub const fn base_gen(&self) -> u64 {
        self.base_gen
    }

    /// Associated [`ResourceId`] registered in [`ResourceFinalizerRegistry`].
    #[must_use]
    pub const fn resource_id(&self) -> ResourceId {
        self.resource_id
    }

    /// Number of staged key mutations currently buffered in this transaction.
    #[must_use]
    pub fn pending_write_count(&self) -> usize {
        self.writes.len()
    }

    /// Stages an insert/update for `key` inside this transaction.
    pub fn put(&mut self, key: impl Into<String>, row: StoreRow) {
        self.writes.insert(key.into(), TxnWrite::Put(row));
    }

    /// Stages a delete for `key` inside this transaction.
    pub fn delete(&mut self, key: impl Into<String>) {
        self.writes.insert(key.into(), TxnWrite::Delete);
    }

    /// Reads `key` strictly from this transaction's staged writes overlaid on the
    /// immutable persistent snapshot pinned at [`Self::base_gen`] (zero read-skew).
    pub fn get<'a>(&'a self, store: &'a Store, key: &str) -> Result<&'a StoreRow, StoreError> {
        if !store.is_active_snapshot(
            self.store_id,
            self.slot_idx,
            self.txn_id,
            self.snapshot_root,
        ) {
            return Err(StoreError::TxnAlreadyConsumed {
                txn_id: self.txn_id,
            });
        }
        if let Some(op) = self.writes.get(key) {
            return match op {
                TxnWrite::Put(row) => Ok(row),
                TxnWrite::Delete => Err(StoreError::NotFound {
                    key: key.to_owned(),
                }),
            };
        }
        store.get_in_snapshot(self.snapshot_root, key)
    }

    /// Explicitly consumes this transaction via `commit`, applying all staged
    /// writes all-or-nothing atomically or rolling back cleanly on `#collision` / schema error.
    pub fn commit(
        mut self,
        store: &mut Store,
        registry: &mut ResourceFinalizerRegistry<Store>,
    ) -> Result<u64, StoreError> {
        if self.store_id != store.store_id() {
            return Err(StoreError::ContractMismatch {
                detail: format!(
                    "transaction {} belongs to store {}, not store {}",
                    self.txn_id,
                    self.store_id,
                    store.store_id()
                ),
            });
        }
        let writes = std::mem::take(&mut self.writes);
        self.consumed = true;
        let res = store.apply_commit_ops(self.slot_idx, self.txn_id, self.base_gen, writes);
        if registry.is_released(self.resource_id) == Some(false) {
            registry.release_one(self.resource_id, store)?;
        }
        res
    }

    /// Explicitly consumes this transaction via `rollback`, discarding all staged
    /// writes and unregistering its `onAbort` handle cleanly.
    pub fn rollback(
        mut self,
        store: &mut Store,
        registry: &mut ResourceFinalizerRegistry<Store>,
    ) -> Result<(), StoreError> {
        if self.store_id != store.store_id() {
            return Err(StoreError::ContractMismatch {
                detail: format!(
                    "transaction {} belongs to store {}, not store {}",
                    self.txn_id,
                    self.store_id,
                    store.store_id()
                ),
            });
        }
        self.writes.clear();
        self.consumed = true;
        let res = store.mark_rolled_back(self.slot_idx, self.txn_id);
        if registry.is_released(self.resource_id) == Some(false) {
            registry.release_one(self.resource_id, store)?;
        }
        res
    }
}

impl Drop for StoreTxn {
    fn drop(&mut self) {
        if !self.consumed {
            self.writes.clear();
        }
    }
}
