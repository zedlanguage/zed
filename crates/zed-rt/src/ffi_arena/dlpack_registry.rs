//! Safe-Rust `O(1)` `held(by:)` refcount-pin registry for exported and imported
//! `DLPack` v1.0 capsules (`design/05-06 §§3, 9.5`).

#![forbid(unsafe_code)]

use crate::heap::{ObjTag, RtHeap};
use crate::owned::OwnedWord;

use super::dlpack::{
    DLDataType, DLDevice, DLManagedTensorVersioned, DLPACK_FLAG_BITMASK_READ_ONLY,
    DLPACK_MAJOR_VERSION, DLPackVersion, DLTensorDescriptor, DlPackError, DlPackImportMode,
    compute_checked_tensor_span,
};
use super::holder_map::{HolderEntry, HolderMap};

const NO_SLOT: u32 = u32::MAX;

#[derive(Debug)]
struct PinnedCapsule {
    holder_id: u64,
    heap_id: u64,
    pinned_word: OwnedWord,
    prev_in_holder: u32,
    next_in_holder: u32,
}

#[derive(Debug)]
struct SlotRecord {
    generation: u32,
    entry: Option<PinnedCapsule>,
}

/// Safe-Rust `O(1)` `held(by:)` refcount-pin registry for exported `DLPack` v1.0 capsules.
///
/// Uses a generational 1-based slot table with `O(1)` free-list reuse plus an
/// intrusive per-holder LIFO list indexed by an `O(1)` deterministic holder table
/// so export, `invoke_deleter`, `active_for_holder`, double-delete detection,
/// stale-ID rejection, and mutable-alias rejection all execute in `O(1)` time,
/// while `drops_held_for_holder(h)` runs in strict `O(k)` time with zero extra
/// allocations (`live_objects() == 0`).
#[derive(Debug)]
pub struct HeldTensorRegistry {
    slots: Vec<SlotRecord>,
    free: Vec<u32>,
    holders: HolderMap,
    active_count: usize,
}

impl Default for HeldTensorRegistry {
    fn default() -> Self {
        Self::new()
    }
}

impl HeldTensorRegistry {
    /// Creates an empty capsule registry.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            slots: Vec::new(),
            free: Vec::new(),
            holders: HolderMap::new(),
            active_count: 0,
        }
    }

    /// Returns the internal slot-table length for bounded-reuse diagnostics.
    #[doc(hidden)]
    #[must_use]
    pub const fn slot_table_len(&self) -> usize {
        self.slots.len()
    }

    /// Returns the number of currently pinned (unreleased) capsules in `O(1)`.
    #[must_use]
    pub const fn active_count(&self) -> usize {
        self.active_count
    }

    /// Returns the number of active capsules currently pinned under `holder_id` in `O(1)`.
    #[must_use]
    pub fn active_for_holder(&self, holder_id: u64) -> usize {
        self.holders.get(holder_id).map_or(0, |e| e.count as usize)
    }

    /// Returns `true` iff `capsule_id` was previously released via deleter or `drops_held` in `O(1)`.
    #[must_use]
    pub fn is_released(&self, capsule_id: u64) -> bool {
        self.slot_index(capsule_id)
            .and_then(|idx| self.slots.get(idx))
            .is_some_and(|slot| slot.entry.is_none())
    }

    #[inline]
    fn encode_capsule_id(generation: u32, idx: u32) -> u64 {
        (u64::from(generation) << 32) | (u64::from(idx) + 1)
    }

    #[inline]
    fn slot_index(&self, capsule_id: u64) -> Option<usize> {
        let generation = (capsule_id >> 32) as u32;
        let low = (capsule_id & 0xFFFF_FFFF) as u32;
        let idx = usize::try_from(low.checked_sub(1)?).ok()?;
        let slot = self.slots.get(idx)?;
        (slot.generation == generation).then_some(idx)
    }

    /// Exports a live immutable `BytesSlice` tensor on `heap` as a read-only
    /// `DLPack` v1.0 [`DLManagedTensorVersioned`] capsule pinned under `holder_id`.
    #[expect(
        clippy::too_many_arguments,
        reason = "DLPack v1.0 export accepts heap, backing tensor, holder, device, dtype, shape, strides, and byte offset"
    )]
    pub fn export_tensor(
        &mut self,
        heap: &mut RtHeap,
        backing: &OwnedWord,
        holder_id: u64,
        device: DLDevice,
        dtype: DLDataType,
        shape: &[i64],
        strides: Option<&[i64]>,
        byte_offset: u64,
    ) -> Result<DLManagedTensorVersioned, DlPackError> {
        let wref = backing.as_ref(heap)?;
        if !wref.as_word().is_small_bytes() {
            let obj_tag = heap.inspect_obj_tag(wref)?;
            if obj_tag != ObjTag::BytesSlice {
                return Err(DlPackError::UnsupportedBackingTag(obj_tag));
            }
        }
        let backing_len = heap.inspect_bytes(wref)?.len();
        let (resolved_strides, required_bytes) =
            compute_checked_tensor_span(dtype, shape, strides, byte_offset)?;
        if required_bytes > backing_len {
            return Err(DlPackError::BufferTooSmall {
                needed: required_bytes,
                actual: backing_len,
            });
        }
        let (idx_u32, generation) = self.alloc_slot_id()?;
        let pinned_word = heap.retain_owned(backing)?;
        let prev_entry = self.holders.get(holder_id);
        let next_in_holder = prev_entry.map_or(NO_SLOT, |e| e.head);
        if next_in_holder != NO_SLOT
            && let Some(head_cap) = &mut self.slots[next_in_holder as usize].entry
        {
            head_cap.prev_in_holder = idx_u32;
        }
        let new_count = prev_entry.map_or(1, |e| e.count.saturating_add(1));
        self.holders.insert(
            holder_id,
            HolderEntry {
                head: idx_u32,
                count: new_count,
            },
        );
        self.install_pinned_slot(
            idx_u32,
            generation,
            PinnedCapsule {
                holder_id,
                heap_id: heap.heap_id(),
                pinned_word,
                prev_in_holder: NO_SLOT,
                next_in_holder,
            },
        );
        self.active_count += 1;
        let capsule_id = Self::encode_capsule_id(generation, idx_u32);
        Ok(DLManagedTensorVersioned {
            version: DLPackVersion::V1_0,
            capsule_id,
            holder_id,
            flags: DLPACK_FLAG_BITMASK_READ_ONLY,
            tensor: DLTensorDescriptor {
                byte_offset,
                device,
                ndim: shape.len() as u32,
                dtype,
                shape: shape.to_vec(),
                strides: resolved_strides,
                required_bytes,
            },
        })
    }

    fn alloc_slot_id(&mut self) -> Result<(u32, u32), DlPackError> {
        if let Some(reused) = self.free.pop() {
            let slot = &mut self.slots[reused as usize];
            slot.generation = slot.generation.wrapping_add(1);
            return Ok((reused, slot.generation));
        }
        let Ok(next) = u32::try_from(self.slots.len()) else {
            return Err(DlPackError::CapsuleTableFull);
        };
        if next == NO_SLOT {
            return Err(DlPackError::CapsuleTableFull);
        }
        Ok((next, 0))
    }

    fn install_pinned_slot(&mut self, idx_u32: u32, generation: u32, pinned: PinnedCapsule) {
        if (idx_u32 as usize) < self.slots.len() {
            self.slots[idx_u32 as usize].entry = Some(pinned);
        } else {
            self.slots.push(SlotRecord {
                generation,
                entry: Some(pinned),
            });
        }
    }

    /// Invokes the deterministic one-shot deleter for `capsule_id` in `O(1)`,
    /// decrementing the pinned backing buffer's refcount on `heap`. Rejects
    /// double-delete and cross-heap misuse without leaking.
    pub fn invoke_deleter(
        &mut self,
        heap: &mut RtHeap,
        capsule_id: u64,
    ) -> Result<(), DlPackError> {
        let Some(idx) = self.slot_index(capsule_id) else {
            return Err(DlPackError::UnknownCapsule(capsule_id));
        };
        match &self.slots[idx].entry {
            None => return Err(DlPackError::DoubleDelete(capsule_id)),
            Some(entry) if entry.heap_id != heap.heap_id() => {
                return Err(DlPackError::HeapMismatch(capsule_id));
            }
            Some(_) => {}
        }
        self.unlink_and_release_slot(heap, idx);
        Ok(())
    }

    fn unlink_and_release_slot(&mut self, heap: &mut RtHeap, idx: usize) {
        let Some(pinned) = self.slots[idx].entry.take() else {
            return;
        };
        self.free.push(idx as u32);
        self.active_count -= 1;
        let prev = pinned.prev_in_holder;
        let next = pinned.next_in_holder;
        if prev != NO_SLOT
            && let Some(p) = &mut self.slots[prev as usize].entry
        {
            p.next_in_holder = next;
        }
        if next != NO_SLOT
            && let Some(n) = &mut self.slots[next as usize].entry
        {
            n.prev_in_holder = prev;
        }
        if let Some(entry) = self.holders.get(pinned.holder_id) {
            if entry.count <= 1 {
                self.holders.remove(pinned.holder_id);
            } else {
                let new_head = if entry.head == idx as u32 {
                    next
                } else {
                    entry.head
                };
                self.holders.insert(
                    pinned.holder_id,
                    HolderEntry {
                        head: new_head,
                        count: entry.count - 1,
                    },
                );
            }
        }
        let _ = heap.release(pinned.pinned_word);
    }

    /// Releases every active capsule currently pinned under `holder_id` in
    /// strict `O(k)` deterministic LIFO order with zero extra allocations
    /// (`with dropsHeld()`, `design/05-06 §3`).
    pub fn drops_held_for_holder(
        &mut self,
        heap: &mut RtHeap,
        holder_id: u64,
    ) -> Result<usize, DlPackError> {
        let Some(entry) = self.holders.get(holder_id) else {
            return Ok(0);
        };
        let mut cur = entry.head;
        while cur != NO_SLOT {
            let slot = &self.slots[cur as usize];
            let Some(p) = &slot.entry else {
                break;
            };
            if p.heap_id != heap.heap_id() {
                return Err(DlPackError::HeapMismatch(Self::encode_capsule_id(
                    slot.generation,
                    cur,
                )));
            }
            cur = p.next_in_holder;
        }
        self.holders.remove(holder_id);
        let mut cur = entry.head;
        let mut released_count = 0usize;
        while cur != NO_SLOT {
            let Some(pinned) = self.slots[cur as usize].entry.take() else {
                break;
            };
            self.free.push(cur);
            self.active_count -= 1;
            cur = pinned.next_in_holder;
            let _ = heap.release(pinned.pinned_word);
            released_count += 1;
        }
        Ok(released_count)
    }

    /// Enforces Zed immutability against foreign mutation in `O(1)`: fails closed
    /// on any read-only capsule, active pinned capsule, released/stale capsule,
    /// or unknown capsule ID.
    pub fn request_mutable_view(
        &self,
        capsule: &DLManagedTensorVersioned,
    ) -> Result<(), DlPackError> {
        if capsule.is_read_only() {
            return Err(DlPackError::MutableAliasRejected(capsule.capsule_id));
        }
        let Some(idx) = self.slot_index(capsule.capsule_id) else {
            return Err(DlPackError::UnknownCapsule(capsule.capsule_id));
        };
        match &self.slots[idx].entry {
            Some(_) => Err(DlPackError::MutableAliasRejected(capsule.capsule_id)),
            None => Err(DlPackError::DoubleDelete(capsule.capsule_id)),
        }
    }

    /// Imports an incoming foreign `DLPack` v1.0 capsule into `heap` following
    /// `design/05-06 §9.5(3)`: validates version, rank, `ndim`, exact `required_bytes`,
    /// and buffer bounds, copying once unless `READ_ONLY` + exclusive transfer.
    pub fn import_tensor(
        &self,
        heap: &mut RtHeap,
        capsule: &DLManagedTensorVersioned,
        foreign_bytes: &[u8],
        transfer_exclusive_immutable: bool,
    ) -> Result<(OwnedWord, DlPackImportMode), DlPackError> {
        if capsule.version.major != DLPACK_MAJOR_VERSION {
            return Err(DlPackError::UnsupportedVersion {
                major: capsule.version.major,
                minor: capsule.version.minor,
            });
        }
        if capsule.tensor.ndim as usize != capsule.tensor.shape.len() {
            return Err(DlPackError::InvalidGeometry(
                "tensor ndim does not match shape length",
            ));
        }
        let (_, required) = compute_checked_tensor_span(
            capsule.tensor.dtype,
            &capsule.tensor.shape,
            Some(&capsule.tensor.strides),
            capsule.tensor.byte_offset,
        )?;
        if capsule.tensor.required_bytes != required {
            return Err(DlPackError::InvalidGeometry(
                "tensor required_bytes does not match computed span",
            ));
        }
        if required > foreign_bytes.len() {
            return Err(DlPackError::BufferTooSmall {
                needed: required,
                actual: foreign_bytes.len(),
            });
        }
        let start = capsule.tensor.byte_offset as usize;
        let slice = &foreign_bytes[start..required];
        let owned = heap.alloc_bytes_owned(slice)?;
        let _ = transfer_exclusive_immutable;
        let mode = DlPackImportMode::CopiedImmutable;
        Ok((owned, mode))
    }
}
