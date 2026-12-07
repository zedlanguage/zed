//! Generation-checked `O(1)` handle slot table shared by retained-port adapters.
//!
//! Splits non-generic generation/free-list bookkeeping (`SlotTableCore`) from the
//! typed payload vector so multiple adapters incur zero monomorphization bloat while
//! preserving `O(1)` zero-allocation `get`/`get_mut`/`release` and fail-closed
//! unknown-handle and use-after-release detection.

#![forbid(unsafe_code)]

use super::types::{HandleId, RetainedPortError};

struct SlotTableCore {
    gens: Vec<u32>,
    occupied: Vec<bool>,
    free: Vec<u32>,
    live: usize,
}

impl SlotTableCore {
    const fn new() -> Self {
        Self {
            gens: Vec::new(),
            occupied: Vec::new(),
            free: Vec::new(),
            live: 0,
        }
    }

    fn alloc_slot(&mut self) -> Result<(usize, HandleId, bool), RetainedPortError> {
        if let Some(idx) = self.free.pop() {
            let slot_idx = idx as usize;
            let generation = self.gens[slot_idx];
            self.occupied[slot_idx] = true;
            self.live += 1;
            return Ok((slot_idx, pack_handle(generation, idx), true));
        }
        let Ok(idx) = u32::try_from(self.gens.len()) else {
            return Err(RetainedPortError::AdapterFailed(
                "handle table overflow".to_owned(),
            ));
        };
        let generation = 1u32;
        self.gens.push(generation);
        self.occupied.push(true);
        self.live += 1;
        Ok((idx as usize, pack_handle(generation, idx), false))
    }

    fn check_live(&self, id: HandleId) -> Result<usize, RetainedPortError> {
        let (req_gen, idx) = unpack_handle(id);
        if req_gen == 0 {
            return Err(RetainedPortError::UnknownHandle(id));
        }
        let slot_idx = idx as usize;
        let &slot_gen = self
            .gens
            .get(slot_idx)
            .ok_or(RetainedPortError::UnknownHandle(id))?;
        if self.occupied[slot_idx] && slot_gen == req_gen {
            Ok(slot_idx)
        } else if slot_gen > req_gen {
            Err(RetainedPortError::HandleAlreadyReleased(id))
        } else {
            Err(RetainedPortError::UnknownHandle(id))
        }
    }

    fn mark_released(&mut self, id: HandleId) -> Result<usize, RetainedPortError> {
        let slot_idx = self.check_live(id)?;
        let idx = slot_idx as u32;
        self.occupied[slot_idx] = false;
        self.gens[slot_idx] = self.gens[slot_idx].wrapping_add(1).max(1);
        self.free.push(idx);
        self.live = self.live.saturating_sub(1);
        Ok(slot_idx)
    }
}

/// Generation-checked `O(1)` handle slot table.
pub(super) struct HandleSlotTable<T> {
    core: SlotTableCore,
    values: Vec<Option<T>>,
}

impl<T> HandleSlotTable<T> {
    pub(super) const fn new() -> Self {
        Self {
            core: SlotTableCore::new(),
            values: Vec::new(),
        }
    }

    pub(super) fn alloc(&mut self, value: T) -> Result<HandleId, RetainedPortError> {
        let (slot_idx, id, reused) = self.core.alloc_slot()?;
        if reused {
            self.values[slot_idx] = Some(value);
        } else {
            self.values.push(Some(value));
        }
        Ok(id)
    }

    pub(super) fn get(&self, id: HandleId) -> Result<&T, RetainedPortError> {
        let slot_idx = self.core.check_live(id)?;
        self.values[slot_idx]
            .as_ref()
            .ok_or(RetainedPortError::HandleAlreadyReleased(id))
    }

    pub(super) fn get_mut(&mut self, id: HandleId) -> Result<&mut T, RetainedPortError> {
        let slot_idx = self.core.check_live(id)?;
        self.values[slot_idx]
            .as_mut()
            .ok_or(RetainedPortError::HandleAlreadyReleased(id))
    }

    pub(super) fn release(&mut self, id: HandleId) -> Result<T, RetainedPortError> {
        let slot_idx = self.core.mark_released(id)?;
        self.values[slot_idx]
            .take()
            .ok_or(RetainedPortError::HandleAlreadyReleased(id))
    }

    pub(super) const fn live_count(&self) -> usize {
        self.core.live
    }
}

const fn pack_handle(generation: u32, index: u32) -> HandleId {
    HandleId(((generation as u64) << 32) | (index as u64))
}

const fn unpack_handle(id: HandleId) -> (u32, u32) {
    ((id.0 >> 32) as u32, (id.0 & 0xFFFF_FFFF) as u32)
}
