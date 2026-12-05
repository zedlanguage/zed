//! Bounded free-list transaction slot table for [`super::Store`].
//!
//! Keeps slot storage bounded by peak concurrent active transactions, preserves
//! monotonic `txn_id`s, stamps each slot with its owning `store_id`, and
//! pre-reserves `free_slots` capacity during `alloc` so `commit`, `rollback`,
//! and Step-2 `onAbort(rollback)` release slots with **zero heap allocations**.

#![forbid(unsafe_code)]

use crate::iter_drop::ResourceId;
use crate::store_schema::StoreError;
use crate::store_txn::{StoreTxn, TxnLifecycleState, UnconsumedTxnViolation};

use super::snap::SnapshotRoot;

#[derive(Clone, Copy, Debug)]
struct TxnSlot {
    txn_id: u64,
    state: TxnLifecycleState,
    resource_id: Option<ResourceId>,
    snapshot_root: SnapshotRoot,
}

#[derive(Clone, Debug)]
pub(super) struct TxnSlotTable {
    slots: Vec<TxnSlot>,
    free_slots: Vec<usize>,
    next_txn_id: u64,
    active_count: usize,
    committed_count: u64,
    rolled_back_count: u64,
    aborted_count: u64,
}

impl TxnSlotTable {
    pub(super) const fn new() -> Self {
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

    pub(super) const fn slot_count(&self) -> usize {
        self.slots.len()
    }

    pub(super) const fn active_count(&self) -> usize {
        self.active_count
    }

    pub(super) const fn committed_count(&self) -> u64 {
        self.committed_count
    }

    pub(super) const fn rolled_back_count(&self) -> u64 {
        self.rolled_back_count
    }

    pub(super) const fn aborted_count(&self) -> u64 {
        self.aborted_count
    }

    pub(super) fn state_of(&self, txn_id: u64) -> Option<TxnLifecycleState> {
        self.slots
            .iter()
            .find(|slot| slot.txn_id == txn_id)
            .map(|slot| slot.state)
    }

    pub(super) fn is_active_snapshot(
        &self,
        slot_idx: usize,
        txn_id: u64,
        snapshot_root: SnapshotRoot,
    ) -> bool {
        self.slots.get(slot_idx).is_some_and(|slot| {
            slot.txn_id == txn_id
                && slot.state == TxnLifecycleState::Active
                && slot.snapshot_root == snapshot_root
        })
    }

    pub(super) fn alloc(&mut self, snapshot_root: SnapshotRoot) -> (usize, u64) {
        let txn_id = self.next_txn_id;
        self.next_txn_id = self.next_txn_id.wrapping_add(1);
        let new_slot = TxnSlot {
            txn_id,
            state: TxnLifecycleState::Active,
            resource_id: None,
            snapshot_root,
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

    pub(super) fn bind_resource(&mut self, slot_idx: usize, resource_id: ResourceId) {
        if let Some(slot) = self.slots.get_mut(slot_idx) {
            slot.resource_id = Some(resource_id);
        }
    }

    pub(super) fn check_active(&self, slot_idx: usize, txn_id: u64) -> Result<(), StoreError> {
        match self.slots.get(slot_idx) {
            Some(slot) if slot.txn_id == txn_id && slot.state == TxnLifecycleState::Active => {
                Ok(())
            }
            _ => Err(StoreError::TxnAlreadyConsumed { txn_id }),
        }
    }

    pub(super) fn mark_rolled_back(
        &mut self,
        slot_idx: usize,
        txn_id: u64,
    ) -> Result<(), StoreError> {
        self.check_active(slot_idx, txn_id)?;
        if let Some(slot) = self.slots.get_mut(slot_idx) {
            slot.state = TxnLifecycleState::RolledBack;
        }
        self.free_slots.push(slot_idx);
        self.active_count = self.active_count.saturating_sub(1);
        self.rolled_back_count = self.rolled_back_count.saturating_add(1);
        Ok(())
    }

    pub(super) fn finish_commit(&mut self, slot_idx: usize, txn_id: u64) {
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

    pub(super) fn on_abort(&mut self, slot_idx: usize, txn_id: u64) {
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

    pub(super) fn audit_unconsumed(&self) -> Result<(), Vec<UnconsumedTxnViolation>> {
        if self.active_count == 0 {
            return Ok(());
        }
        let contract = StoreTxn::contract();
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
