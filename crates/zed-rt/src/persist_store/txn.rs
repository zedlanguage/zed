//! Linear [`PersistTxn`] handle and bounded slot table with zero-allocation
//! Step-2 `onAbort(rollback)` unwinding via [`ResourceFinalizerRegistry`]
//! (`design/03-06 §6.8`, `R7-03b/persist-store`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::iter_drop::{ResourceFinalizerRegistry, ResourceId};
use crate::port_types::ResourceConsumeContract;
use crate::store_schema::{StoreError, StoreRow};
use crate::store_txn::{TxnLifecycleState, UnconsumedTxnViolation};

use super::PersistStore;
use super::error::PersistError;
use super::format::WalOp;

#[derive(Clone, Copy, Debug)]
struct PersistTxnSlot {
    txn_id: u64,
    base_gen: u64,
    state: TxnLifecycleState,
    resource_id: Option<ResourceId>,
}

/// Bounded free-list slot table keeping memory proportional to peak concurrent
/// transactions and pre-reserving `free_slots` for zero-alloc `rollback`/`onAbort`.
#[derive(Clone, Debug)]
pub(crate) struct PersistTxnSlots {
    slots: Vec<PersistTxnSlot>,
    free_slots: Vec<usize>,
    next_txn_id: u64,
    active_count: usize,
    committed_count: u64,
    rolled_back_count: u64,
    aborted_count: u64,
}

impl PersistTxnSlots {
    pub(crate) const fn new() -> Self {
        Self {
            slots: Vec::new(),
            free_slots: Vec::new(),
            next_txn_id: 0,
            active_count: 0,
            committed_count: 0,
            rolled_back_count: 0,
            aborted_count: 0,
        }
    }

    pub(crate) const fn slot_count(&self) -> usize {
        self.slots.len()
    }

    pub(crate) const fn active_count(&self) -> usize {
        self.active_count
    }

    pub(crate) const fn committed_count(&self) -> u64 {
        self.committed_count
    }

    pub(crate) const fn rolled_back_count(&self) -> u64 {
        self.rolled_back_count
    }

    pub(crate) const fn aborted_count(&self) -> u64 {
        self.aborted_count
    }

    pub(crate) fn oldest_active_base_gen(&self) -> Option<u64> {
        let mut oldest: Option<u64> = None;
        for slot in &self.slots {
            if slot.state == TxnLifecycleState::Active {
                oldest = Some(match oldest {
                    Some(cur) => cur.min(slot.base_gen),
                    None => slot.base_gen,
                });
            }
        }
        oldest
    }

    pub(crate) fn state_of(&self, txn_id: u64) -> Option<TxnLifecycleState> {
        self.slots
            .iter()
            .find(|s| s.txn_id == txn_id)
            .map(|s| s.state)
    }

    pub(crate) fn is_active(&self, slot_idx: usize, txn_id: u64, base_gen: u64) -> bool {
        self.slots.get(slot_idx).is_some_and(|slot| {
            slot.txn_id == txn_id
                && slot.base_gen == base_gen
                && slot.state == TxnLifecycleState::Active
        })
    }

    pub(crate) fn alloc(&mut self, base_gen: u64) -> (usize, u64) {
        let txn_id = self.next_txn_id;
        self.next_txn_id = self.next_txn_id.wrapping_add(1);
        let new_slot = PersistTxnSlot {
            txn_id,
            base_gen,
            state: TxnLifecycleState::Active,
            resource_id: None,
        };
        let slot_idx = if let Some(idx) = self.free_slots.pop() {
            self.slots[idx] = new_slot;
            idx
        } else {
            let idx = self.slots.len();
            self.slots.push(new_slot);
            if self.free_slots.capacity() < self.slots.len() {
                self.free_slots
                    .reserve(self.slots.len() - self.free_slots.len());
            }
            idx
        };
        self.active_count += 1;
        (slot_idx, txn_id)
    }

    pub(crate) fn bind_resource(&mut self, slot_idx: usize, resource_id: ResourceId) {
        if let Some(slot) = self.slots.get_mut(slot_idx) {
            slot.resource_id = Some(resource_id);
        }
    }

    pub(crate) fn check_active(&self, slot_idx: usize, txn_id: u64) -> Result<(), PersistError> {
        match self.slots.get(slot_idx) {
            Some(slot) if slot.txn_id == txn_id && slot.state == TxnLifecycleState::Active => {
                Ok(())
            }
            _ => Err(PersistError::Store(StoreError::TxnAlreadyConsumed {
                txn_id,
            })),
        }
    }

    pub(crate) fn mark_rolled_back(
        &mut self,
        slot_idx: usize,
        txn_id: u64,
    ) -> Result<(), PersistError> {
        self.check_active(slot_idx, txn_id)?;
        if let Some(slot) = self.slots.get_mut(slot_idx) {
            slot.state = TxnLifecycleState::RolledBack;
        }
        self.free_slots.push(slot_idx);
        self.active_count = self.active_count.saturating_sub(1);
        self.rolled_back_count = self.rolled_back_count.saturating_add(1);
        Ok(())
    }

    pub(crate) fn finish_commit(&mut self, slot_idx: usize, txn_id: u64) {
        if let Some(slot) = self.slots.get_mut(slot_idx)
            && slot.txn_id == txn_id
            && slot.state == TxnLifecycleState::Active
        {
            slot.state = TxnLifecycleState::Committed;
            self.free_slots.push(slot_idx);
        }
        self.active_count = self.active_count.saturating_sub(1);
        self.committed_count = self.committed_count.saturating_add(1);
    }

    pub(crate) fn on_abort(&mut self, slot_idx: usize, txn_id: u64) {
        if let Some(slot) = self.slots.get_mut(slot_idx)
            && slot.txn_id == txn_id
            && slot.state == TxnLifecycleState::Active
        {
            slot.state = TxnLifecycleState::Aborted;
            self.free_slots.push(slot_idx);
            self.active_count = self.active_count.saturating_sub(1);
            self.aborted_count = self.aborted_count.saturating_add(1);
        }
    }

    pub(crate) fn audit_unconsumed(&self) -> Result<(), Vec<UnconsumedTxnViolation>> {
        if self.active_count == 0 {
            return Ok(());
        }
        let contract = PersistTxn::contract();
        let mut violations = Vec::with_capacity(self.active_count);
        for slot in &self.slots {
            if slot.state == TxnLifecycleState::Active
                && let Some(resource_id) = slot.resource_id
            {
                violations.push(UnconsumedTxnViolation {
                    txn_id: slot.txn_id,
                    resource_id,
                    else_msg: contract.else_msg.clone(),
                });
            }
        }
        Err(violations)
    }
}

/// Linear persistent transaction handle governed by `mustConsume(by: [commit, rollback])`
/// and zero-alloc Step-2 `onAbort(rollback)`.
#[derive(Debug)]
pub struct PersistTxn {
    store_id: u64,
    slot_idx: usize,
    txn_id: u64,
    base_gen: u64,
    resource_id: ResourceId,
    writes: BTreeMap<String, WalOp>,
    consumed: bool,
}

impl PersistTxn {
    /// Returns the normative linear consumption contract for [`PersistTxn`].
    #[must_use]
    pub fn contract() -> ResourceConsumeContract {
        ResourceConsumeContract {
            type_name: "PersistTxn".to_owned(),
            consumers: vec!["commit".to_owned(), "rollback".to_owned()],
            else_msg:
                "PersistTxn must be explicitly consumed by `commit` or `rollback` before scope exit"
                    .to_owned(),
            on_abort: Some("rollback".to_owned()),
        }
    }

    /// Begins a new snapshot-isolated persistent transaction registered in `registry`.
    pub fn begin(
        store: &mut PersistStore,
        registry: &mut ResourceFinalizerRegistry<PersistStore>,
    ) -> Result<Self, PersistError> {
        Self::begin_with_deps(store, registry, &[])
    }

    /// Begins a transaction ordered ahead of parent `deps` during Step-2 `release_all`.
    pub fn begin_with_deps(
        store: &mut PersistStore,
        registry: &mut ResourceFinalizerRegistry<PersistStore>,
        deps: &[ResourceId],
    ) -> Result<Self, PersistError> {
        let store_id = store.store_id();
        let base_gen = store.generation();
        let (slot_idx, txn_id) = store.alloc_txn_slot(base_gen);
        let resource_id = match registry.register(
            "PersistTxn::onAbort(rollback)",
            deps,
            move |s: &mut PersistStore| {
                s.on_abort_finalize(store_id, slot_idx, txn_id);
            },
        ) {
            Ok(id) => id,
            Err(err) => {
                let _ = store.mark_rolled_back(slot_idx, txn_id);
                return Err(PersistError::ResourceRegistry(err));
            }
        };
        store.bind_txn_resource(slot_idx, resource_id);
        Ok(Self {
            store_id,
            slot_idx,
            txn_id,
            base_gen,
            resource_id,
            writes: BTreeMap::new(),
            consumed: false,
        })
    }

    /// Owning store identifier.
    #[must_use]
    pub const fn store_id(&self) -> u64 {
        self.store_id
    }

    /// Monotonically assigned transaction identifier.
    #[must_use]
    pub const fn txn_id(&self) -> u64 {
        self.txn_id
    }

    /// Store generation observed at transaction start.
    #[must_use]
    pub const fn base_gen(&self) -> u64 {
        self.base_gen
    }

    /// Finalizer resource handle inside [`ResourceFinalizerRegistry`].
    #[must_use]
    pub const fn resource_id(&self) -> ResourceId {
        self.resource_id
    }

    /// Number of staged key mutations buffered in this transaction.
    #[must_use]
    pub fn pending_write_count(&self) -> usize {
        self.writes.len()
    }

    /// Stages a row insert/update under primary key `key`.
    pub fn put(&mut self, key: impl Into<String>, row: StoreRow) {
        self.writes.insert(key.into(), WalOp::Put(row));
    }

    /// Stages a row deletion under primary key `key`.
    pub fn delete(&mut self, key: impl Into<String>) {
        self.writes.insert(key.into(), WalOp::Delete);
    }

    /// Reads `key` from staged writes overlaid on this transaction's MVCC snapshot (`base_gen`).
    pub fn get<'a>(
        &'a self,
        store: &'a PersistStore,
        key: &str,
    ) -> Result<&'a StoreRow, PersistError> {
        if !store.is_active_txn(self.store_id, self.slot_idx, self.txn_id, self.base_gen) {
            return Err(PersistError::Store(StoreError::TxnAlreadyConsumed {
                txn_id: self.txn_id,
            }));
        }
        if let Some(op) = self.writes.get(key) {
            return match op {
                WalOp::Put(row) => Ok(row),
                WalOp::Delete => Err(PersistError::Store(StoreError::NotFound {
                    key: key.to_owned(),
                })),
            };
        }
        store.get_at_generation(key, self.base_gen)
    }

    /// Atomically commits all staged writes to the WAL and live table, unregistering
    /// the finalizer handle cleanly. On any validation, unique collision, optimistic
    /// conflict, or WAL I/O failure, leaves the live table untouched and rolls back.
    pub fn commit(
        mut self,
        store: &mut PersistStore,
        registry: &mut ResourceFinalizerRegistry<PersistStore>,
    ) -> Result<u64, PersistError> {
        if self.store_id != store.store_id() {
            return Err(PersistError::Store(StoreError::ContractMismatch {
                detail: format!(
                    "transaction {} belongs to store {}, not store {}",
                    self.txn_id,
                    self.store_id,
                    store.store_id()
                ),
            }));
        }
        let writes = std::mem::take(&mut self.writes);
        self.consumed = true;
        let res = store.commit_txn_batch(self.slot_idx, self.txn_id, self.base_gen, writes);
        if registry.is_released(self.resource_id) == Some(false) {
            registry.release_one(self.resource_id, store)?;
        }
        res
    }

    /// Explicitly rolls back all staged writes and releases the transaction slot
    /// and finalizer handle with zero leaked state.
    pub fn rollback(
        mut self,
        store: &mut PersistStore,
        registry: &mut ResourceFinalizerRegistry<PersistStore>,
    ) -> Result<(), PersistError> {
        if self.store_id != store.store_id() {
            return Err(PersistError::Store(StoreError::ContractMismatch {
                detail: format!(
                    "transaction {} belongs to store {}, not store {}",
                    self.txn_id,
                    self.store_id,
                    store.store_id()
                ),
            }));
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

impl Drop for PersistTxn {
    fn drop(&mut self) {
        if !self.consumed {
            self.writes.clear();
        }
    }
}
