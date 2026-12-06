//! Linear consume transitions, fallible C finalizer mapping, `held(by:)`
//! buffer hand-back / `dropsHeld()`, `#lost` invalidation, and scope-exit leak
//! auditing for [`super::FfiHandleRegistry`].

#![forbid(unsafe_code)]

use crate::heap::RtHeap;

use super::registry::FfiHandleRegistry;
use super::stop::compute_slot_digest;
use super::types::{
    ConsumeMode, ConsumeOutcome, FailureAtom, FfiHandleError, FinalizerReturnMapping,
    HandleConsumePolicy, HandleId, HandleKind, HandleLeakDiag, HandleState,
};

impl FfiHandleRegistry {
    /// Consumes a live handle through consumer `consumer_name` by executing a
    /// fallible C finalizer closure and mapping its return status code into a
    /// [`ConsumeOutcome`].
    ///
    /// Enforces generation match, liveness, zero active dependents, authorized
    /// `mustConsume(by:)` membership, `ConsumeMode::UnlessCode` retention, and
    /// deterministic [`crate::OwnedWord`] release on consumption.
    pub fn consume_with_finalizer<F>(
        &mut self,
        id: HandleId,
        consumer_name: &str,
        mode: ConsumeMode,
        mapping: &FinalizerReturnMapping,
        heap: Option<&mut RtHeap>,
        finalizer: F,
    ) -> Result<ConsumeOutcome, FfiHandleError>
    where
        F: FnOnce(&HandleKind) -> i64,
    {
        let idx = self.prepare_consume(id, consumer_name, heap.as_deref())?;
        let raw_code = finalizer(&self.slots[idx].kind);
        self.finish_consume(idx, id, mode, mapping, raw_code, heap)
    }

    fn prepare_consume(
        &self,
        id: HandleId,
        consumer_name: &str,
        heap: Option<&RtHeap>,
    ) -> Result<usize, FfiHandleError> {
        let idx = self.validate_live_for_consume(id, consumer_name)?;
        self.check_pinned_heap_present(idx, id, heap)?;
        Ok(idx)
    }

    fn finish_consume(
        &mut self,
        idx: usize,
        id: HandleId,
        mode: ConsumeMode,
        mapping: &FinalizerReturnMapping,
        raw_code: i64,
        heap: Option<&mut RtHeap>,
    ) -> Result<ConsumeOutcome, FfiHandleError> {
        let atom = mapping.map_code(raw_code);

        if let ConsumeMode::UnlessCode(keep_code) = mode
            && raw_code == keep_code
            && atom != FailureAtom::Ok
        {
            self.slots[idx].last_failure = Some(atom.clone());
            return Ok(ConsumeOutcome::FailedAtom {
                atom,
                raw_code,
                retained: true,
            });
        }

        let terminal_state = if atom == FailureAtom::Ok {
            HandleState::ConsumedOk
        } else {
            self.slots[idx].last_failure = Some(atom.clone());
            HandleState::ConsumedWithFailure
        };
        self.finalize_slot(idx, id, terminal_state, heap)?;

        if atom == FailureAtom::Ok {
            Ok(ConsumeOutcome::ConsumedOk { raw_code })
        } else {
            Ok(ConsumeOutcome::FailedAtom {
                atom,
                raw_code,
                retained: false,
            })
        }
    }

    /// Hands a `HeldBuffer` handle back to Zed ownership (`with handedBack()`),
    /// detaching it from its foreign holder and releasing any pinned [`crate::OwnedWord`].
    pub fn hand_back_held(
        &mut self,
        buffer_id: HandleId,
        expected_holder: HandleId,
        heap: Option<&mut RtHeap>,
    ) -> Result<(), FfiHandleError> {
        let idx = self.validate_live_slot(buffer_id)?;
        let matches_holder = matches!(
            self.slots[idx].kind,
            HandleKind::HeldBuffer { holder, .. } if holder == expected_holder
        );
        if !matches_holder {
            return Err(FfiHandleError::NotHeldByHolder {
                id: buffer_id,
                expected_holder,
            });
        }
        let blocking = self.slots[idx].active_dependents + self.slots[idx].active_held_children;
        if blocking > 0 {
            return Err(FfiHandleError::HasActiveDependents {
                id: buffer_id,
                active_dependents: blocking,
            });
        }
        self.finalize_slot(idx, buffer_id, HandleState::HandedBack, heap)
    }

    /// Cancels and releases all `HeldBuffer` handles currently pinned by `holder`
    /// (`with dropsHeld()`, e.g. `io_uring_unregister_buffers`) in `O(k)` time
    /// over `holder`'s intrusive child list, returning the count released.
    pub fn drop_held_for_holder(
        &mut self,
        holder: HandleId,
        mut heap: Option<&mut RtHeap>,
    ) -> Result<usize, FfiHandleError> {
        let holder_idx = self.validate_live_slot(holder)?;
        let mut cur = self.slots[holder_idx].first_held_child;
        while let Some(child_slot) = cur {
            let c = child_slot as usize;
            let cid = HandleId::new(child_slot, self.slots[c].generation);
            let blocking = self.slots[c].active_dependents + self.slots[c].active_held_children;
            if blocking > 0 {
                return Err(FfiHandleError::HasActiveDependents {
                    id: cid,
                    active_dependents: blocking,
                });
            }
            self.check_pinned_heap_present(c, cid, heap.as_deref())?;
            cur = self.slots[c].next_held_sibling;
        }
        let mut dropped = 0usize;
        while let Some(child_slot) = self.slots[holder_idx].first_held_child {
            let c = child_slot as usize;
            let cid = HandleId::new(child_slot, self.slots[c].generation);
            self.finalize_slot(c, cid, HandleState::HandedBack, heap.as_deref_mut())?;
            dropped += 1;
        }
        Ok(dropped)
    }

    /// Marks a live handle as [`HandleState::Lost`] after an isolated child crash
    /// or remote failure without invoking a dead C finalizer, while releasing any
    /// pinned [`crate::OwnedWord`] so `heap.live_objects() == 0` holds.
    pub fn mark_lost(
        &mut self,
        id: HandleId,
        heap: Option<&mut RtHeap>,
    ) -> Result<FailureAtom, FfiHandleError> {
        let idx = self.validate_live_slot(id)?;
        let blocking = self.slots[idx].active_dependents + self.slots[idx].active_held_children;
        if blocking > 0 {
            return Err(FfiHandleError::HasActiveDependents {
                id,
                active_dependents: blocking,
            });
        }
        self.check_pinned_heap_present(idx, id, heap.as_deref())?;
        self.slots[idx].last_failure = Some(FailureAtom::Lost);
        self.finalize_slot(idx, id, HandleState::Lost, heap)?;
        Ok(FailureAtom::Lost)
    }

    /// Audits that every registered handle was consumed cleanly before scope exit.
    ///
    /// Returns `Ok(())` iff `self.live_count == 0`, otherwise fails closed with
    /// deterministic [`HandleLeakDiag`] diagnostics sorted by [`HandleId`].
    pub fn audit_scope_exit(&self) -> Result<(), FfiHandleError> {
        if self.live_count == 0 {
            return Ok(());
        }
        let mut leaks = Vec::with_capacity(self.live_count);
        for (slot_idx, slot) in self.slots.iter().enumerate() {
            if slot.state != HandleState::Live {
                continue;
            }
            let id = HandleId::new(slot_idx as u32, slot.generation);
            let (label, is_must_consume, consumers, else_msg) = match &slot.policy {
                HandleConsumePolicy::AutoRelease { release_fn } => (
                    release_fn.clone(),
                    false,
                    Vec::new(),
                    format!("unreleased auto-release handle `{release_fn}`"),
                ),
                HandleConsumePolicy::MustConsume { contract } => (
                    contract.type_name.clone(),
                    true,
                    contract.consumers.clone(),
                    contract.else_msg.clone(),
                ),
            };
            leaks.push(HandleLeakDiag {
                id,
                label,
                is_must_consume,
                consumers,
                else_msg,
                digest: compute_slot_digest(id, slot),
            });
        }
        Err(FfiHandleError::LeakedHandles(leaks))
    }

    fn validate_live_for_consume(
        &self,
        id: HandleId,
        consumer_name: &str,
    ) -> Result<usize, FfiHandleError> {
        let idx = self.validate_live_slot(id)?;
        let slot = &self.slots[idx];
        let blocking = slot.active_dependents + slot.active_held_children;
        if blocking > 0 {
            return Err(FfiHandleError::HasActiveDependents {
                id,
                active_dependents: blocking,
            });
        }
        match &slot.policy {
            HandleConsumePolicy::AutoRelease { release_fn } => {
                if consumer_name != release_fn {
                    return Err(FfiHandleError::UnauthorizedConsumer {
                        id,
                        type_name: release_fn.clone(),
                        consumer: consumer_name.to_owned(),
                        else_msg: format!("call `{release_fn}` to release this handle"),
                    });
                }
            }
            HandleConsumePolicy::MustConsume { contract } => {
                if !contract.is_valid_consumer(consumer_name) {
                    return Err(FfiHandleError::UnauthorizedConsumer {
                        id,
                        type_name: contract.type_name.clone(),
                        consumer: consumer_name.to_owned(),
                        else_msg: contract.else_msg.clone(),
                    });
                }
            }
        }
        Ok(idx)
    }
}
