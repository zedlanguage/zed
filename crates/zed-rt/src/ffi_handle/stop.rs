//! Zero-allocation strictly iterative Step-2 DAG-postorder stop-release
//! unwinding (`design/05-06 §5.2`) and deterministic framed BLAKE3 digests
//! for [`super::FfiHandleRegistry`].

#![forbid(unsafe_code)]

use crate::heap::RtHeap;

use super::registry::{FfiHandleRegistry, HandleSlot};
use super::types::{
    FfiHandleError, HandleConsumePolicy, HandleId, HandleKind, HandleState, StopReleaseAction,
    StopReleaseEntry, StopReleaseReport,
};

/// Domain separator for framed BLAKE3 per-handle digests.
pub const FFI_HANDLE_HASH_DOMAIN: &str = "zed.rt.ffi_handle.item.v1";

/// Domain separator for framed BLAKE3 whole-registry state digests.
pub const FFI_REGISTRY_HASH_DOMAIN: &str = "zed.rt.ffi_handle.registry.v1";

impl FfiHandleRegistry {
    /// Executes Step-2 abnormal DAG-postorder stop-release into a caller-provided
    /// `report` buffer with **zero heap allocation** when `report` has capacity
    /// `>= self.live_count()` (`design/05-06 §5.2(2)`).
    ///
    /// Releases `keeps(...)` dependents strictly before their dependencies,
    /// invokes `on_hook(id, hook_name, kind)` for `AutoRelease` handles and
    /// `MustConsume` handles carrying `with onAbort(fn)`, releases pinned
    /// `HeldBuffer` DMA pages strictly **after** their owning holder's release
    /// runs (`design/05-06 §3.1`), records unabortable `MustConsume` leaks, and
    /// unpins every [`crate::OwnedWord`] so `heap.live_objects() == 0` holds.
    pub fn stop_release_into<F>(
        &mut self,
        report: &mut StopReleaseReport,
        mut heap: Option<&mut RtHeap>,
        mut on_hook: F,
    ) -> Result<(), FfiHandleError>
    where
        F: FnMut(HandleId, &str, &HandleKind) -> i64,
    {
        report.clear();
        if self.live_count == 0 {
            return Ok(());
        }

        self.prepare_stop_postorder();

        for &slot_idx in &self.stop_live_snapshot {
            let idx = slot_idx as usize;
            let id = HandleId::new(slot_idx, self.slots[idx].generation);
            self.check_pinned_heap_present(idx, id, heap.as_deref())?;
        }

        while let Some(slot_idx) = self.stop_ready_stack.pop() {
            let idx = slot_idx as usize;
            let id = HandleId::new(slot_idx, self.slots[idx].generation);
            let not_passed = self.slots[idx].not_passed_during_stop;
            let (action, raw_code) = dispatch_stop_hook(id, &self.slots[idx], &mut on_hook);
            if action == StopReleaseAction::UnabortableMustConsumeLeak {
                report.unabortable_leaks += 1;
            }
            if self.slots[idx].pinned_word.is_some() {
                report.pinned_words_released += 1;
            }

            let dep_len = self.slots[idx].keeps.len();
            for di in 0..dep_len {
                let dep_idx = self.slots[idx].keeps[di].slot as usize;
                self.stop_in_degree[dep_idx] -= 1;
                if self.stop_in_degree[dep_idx] == 0 {
                    self.stop_ready_stack.push(dep_idx as u32);
                }
            }
            // Per `design/05-06 §3.1`, unwait-ed `HeldBuffer` DMA pages are freed
            // strictly AFTER their owning holder's release (`cancelAll` + `ringExit`).
            let mut held_cur = self.slots[idx].first_held_child;
            while let Some(child_slot) = held_cur {
                let c = child_slot as usize;
                held_cur = self.slots[c].next_held_sibling;
                self.stop_in_degree[c] -= 1;
                if self.stop_in_degree[c] == 0 {
                    self.stop_ready_stack.push(child_slot);
                }
            }

            self.finalize_slot(idx, id, HandleState::StopReleased, heap.as_deref_mut())?;
            report.entries.push(StopReleaseEntry {
                id,
                action,
                raw_code,
                not_passed_during_stop: not_passed,
            });
        }

        // Defense-in-depth: `register_inner` enforces DAG acyclicity, so all live handles
        // must be released; if any residual cycle ever survived, release pinned words so
        // `heap.live_objects() == 0` holds and fail closed.
        self.drain_residual_stop_cycle(heap)?;
        Ok(())
    }

    fn drain_residual_stop_cycle(
        &mut self,
        mut heap: Option<&mut RtHeap>,
    ) -> Result<(), FfiHandleError> {
        if self.live_count == 0 {
            return Ok(());
        }
        let mut residual_id = None;
        for idx in 0..self.slots.len() {
            if self.slots[idx].state == HandleState::Live {
                let id = HandleId::new(idx as u32, self.slots[idx].generation);
                if residual_id.is_none() {
                    residual_id = Some(id);
                }
                let _ = self.finalize_slot(idx, id, HandleState::StopReleased, heap.as_deref_mut());
            }
        }
        let id = residual_id.unwrap_or(HandleId::new(0, 0));
        Err(FfiHandleError::DependencyCycle {
            holder: id,
            dependency: id,
        })
    }

    /// Convenience wrapper allocating a [`StopReleaseReport`] of exact live
    /// capacity and delegating to [`Self::stop_release_into`].
    pub fn stop_release_all<F>(
        &mut self,
        heap: Option<&mut RtHeap>,
        on_hook: F,
    ) -> Result<StopReleaseReport, FfiHandleError>
    where
        F: FnMut(HandleId, &str, &HandleKind) -> i64,
    {
        let mut report = StopReleaseReport::with_capacity(self.live_count);
        self.stop_release_into(&mut report, heap, on_hook)?;
        Ok(report)
    }

    fn prepare_stop_postorder(&mut self) {
        self.stop_ready_stack.clear();
        self.stop_live_snapshot.clear();
        self.stop_in_degree.clear();
        self.stop_in_degree.resize(self.slots.len(), 0);

        for (idx, slot) in self.slots.iter().enumerate() {
            if slot.state == HandleState::Live {
                self.stop_live_snapshot.push(idx as u32);
                let wait_holder = usize::from(matches!(slot.kind, HandleKind::HeldBuffer { .. }));
                self.stop_in_degree[idx] = slot.active_dependents + wait_holder;
            }
        }
        // Push ascending slot indices so stack pop processes higher slot IDs first
        // deterministically among independent ready leaves (matching `ResourceFinalizerRegistry`).
        for &slot_idx in &self.stop_live_snapshot {
            if self.stop_in_degree[slot_idx as usize] == 0 {
                self.stop_ready_stack.push(slot_idx);
            }
        }
    }
}

fn dispatch_stop_hook<F>(
    id: HandleId,
    slot: &HandleSlot,
    on_hook: &mut F,
) -> (StopReleaseAction, Option<i64>)
where
    F: FnMut(HandleId, &str, &HandleKind) -> i64,
{
    if matches!(slot.kind, HandleKind::HeldBuffer { .. }) {
        return (StopReleaseAction::HeldBufferDropped, None);
    }
    match &slot.policy {
        HandleConsumePolicy::AutoRelease { release_fn } => {
            let code = on_hook(id, release_fn, &slot.kind);
            (StopReleaseAction::AutoReleased, Some(code))
        }
        HandleConsumePolicy::MustConsume { contract } => {
            if let Some(abort_fn) = contract.abort_handler() {
                let code = on_hook(id, abort_fn, &slot.kind);
                (StopReleaseAction::AbortedWithHook, Some(code))
            } else {
                (StopReleaseAction::UnabortableMustConsumeLeak, None)
            }
        }
    }
}

/// Computes the deterministic framed BLAKE3 digest for one registered handle.
pub fn compute_handle_digest(
    registry: &FfiHandleRegistry,
    id: HandleId,
) -> Result<[u8; 32], FfiHandleError> {
    let idx = id.slot as usize;
    let Some(slot) = registry.slots.get(idx) else {
        return Err(FfiHandleError::UnknownHandle { id });
    };
    if slot.generation != id.generation {
        return Err(FfiHandleError::StaleGeneration {
            id,
            current_generation: slot.generation,
        });
    }
    Ok(compute_slot_digest(id, slot))
}

/// Computes a deterministic framed BLAKE3 digest of the entire registry state
/// (slot order, live/terminal states, contracts, and dependency edges).
#[must_use]
pub fn compute_registry_digest(registry: &FfiHandleRegistry) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key(FFI_REGISTRY_HASH_DOMAIN);
    write_u64(&mut h, registry.slots.len() as u64);
    write_u64(&mut h, registry.live_count as u64);
    write_u64(&mut h, registry.pinned_word_count as u64);
    for (idx, slot) in registry.slots.iter().enumerate() {
        let id = HandleId::new(idx as u32, slot.generation);
        let d = compute_slot_digest(id, slot);
        h.update(&d);
    }
    *h.finalize().as_bytes()
}

/// Formats a 32-byte BLAKE3 digest into canonical 64-character lowercase hex.
#[must_use]
pub fn digest_to_hex(digest: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(64);
    for &b in digest {
        out.push(HEX[(b >> 4) as usize] as char);
        out.push(HEX[(b & 0x0f) as usize] as char);
    }
    out
}

pub(crate) fn compute_slot_digest(id: HandleId, slot: &HandleSlot) -> [u8; 32] {
    let mut h = blake3::Hasher::new_derive_key(FFI_HANDLE_HASH_DOMAIN);
    write_u32(&mut h, id.slot);
    write_u32(&mut h, id.generation);
    h.update(&[
        slot.state.tag(),
        slot.kind.tag(),
        u8::from(slot.not_passed_during_stop),
    ]);
    match &slot.kind {
        HandleKind::OpaquePtr {
            raw_addr,
            type_tag,
            required_align,
        } => {
            write_u64(&mut h, *raw_addr);
            write_str(&mut h, type_tag);
            write_u32(&mut h, *required_align);
        }
        HandleKind::IntegerFd { raw_fd, min_valid } => {
            write_u64(&mut h, *raw_fd as u64);
            write_u64(&mut h, *min_valid as u64);
        }
        HandleKind::HeldBuffer {
            raw_addr,
            byte_len,
            align,
            holder,
        } => {
            write_u64(&mut h, *raw_addr);
            write_u64(&mut h, *byte_len);
            write_u32(&mut h, *align);
            write_u32(&mut h, holder.slot);
            write_u32(&mut h, holder.generation);
        }
        HandleKind::LibraryState { library, sub_state } => {
            write_str(&mut h, library);
            h.update(&[u8::from(sub_state.is_some())]);
            if let Some(sub) = sub_state {
                write_str(&mut h, sub);
            }
        }
    }
    match &slot.policy {
        HandleConsumePolicy::AutoRelease { release_fn } => {
            h.update(&[1]);
            write_str(&mut h, release_fn);
        }
        HandleConsumePolicy::MustConsume { contract } => {
            h.update(&[2]);
            write_str(&mut h, &contract.type_name);
            write_u64(&mut h, contract.consumers.len() as u64);
            for c in &contract.consumers {
                write_str(&mut h, c);
            }
            write_str(&mut h, &contract.else_msg);
            h.update(&[u8::from(contract.on_abort.is_some())]);
            if let Some(ab) = &contract.on_abort {
                write_str(&mut h, ab);
            }
        }
    }
    write_u64(&mut h, slot.keeps.len() as u64);
    for dep in &slot.keeps {
        write_u32(&mut h, dep.slot);
        write_u32(&mut h, dep.generation);
    }
    h.update(&[u8::from(slot.pinned_word.is_some())]);
    if let Some(atom) = &slot.last_failure {
        h.update(&[1, atom.tag()]);
        write_str(&mut h, atom.atom_name());
    } else {
        h.update(&[0]);
    }
    *h.finalize().as_bytes()
}

fn write_u32(h: &mut blake3::Hasher, v: u32) {
    h.update(&v.to_le_bytes());
}

fn write_u64(h: &mut blake3::Hasher, v: u64) {
    h.update(&v.to_le_bytes());
}

fn write_str(h: &mut blake3::Hasher, s: &str) {
    write_u64(h, s.len() as u64);
    h.update(s.as_bytes());
}
