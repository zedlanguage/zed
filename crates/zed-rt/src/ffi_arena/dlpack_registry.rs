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
enum CapsuleSlot {
    Active(PinnedCapsule),
    Released,
}

/// Safe-Rust `O(1)` `held(by:)` refcount-pin registry for exported `DLPack` v1.0 capsules.
///
/// Uses a dense 1-based slot table plus an intrusive per-holder LIFO list
/// indexed by an `O(1)` deterministic holder table so export, `invoke_deleter`,
/// `active_for_holder`, double-delete detection, and mutable-alias rejection all
/// execute in `O(1)` time, while `drops_held_for_holder(h)` runs in strict `O(k)`
/// time (`k` = active capsules for `h`) with zero extra allocations (`live_objects() == 0`).
#[derive(Debug)]
pub struct HeldTensorRegistry {
    slots: Vec<CapsuleSlot>,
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
            holders: HolderMap::new(),
            active_count: 0,
        }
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
            .is_some_and(|slot| matches!(slot, CapsuleSlot::Released))
    }

    #[inline]
    fn slot_index(&self, capsule_id: u64) -> Option<usize> {
        capsule_id
            .checked_sub(1)
            .and_then(|raw| usize::try_from(raw).ok())
            .filter(|&idx| idx < self.slots.len())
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
        let obj_tag = heap.inspect_obj_tag(wref)?;
        if obj_tag != ObjTag::BytesSlice {
            return Err(DlPackError::UnsupportedBackingTag(obj_tag));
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
        let pinned_word = heap.retain_owned(backing)?;
        let idx_u32 = self.slots.len() as u32;
        let prev_entry = self.holders.get(holder_id);
        let next_in_holder = prev_entry.map_or(NO_SLOT, |e| e.head);
        if next_in_holder != NO_SLOT
            && let CapsuleSlot::Active(head_cap) = &mut self.slots[next_in_holder as usize]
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
        self.slots.push(CapsuleSlot::Active(PinnedCapsule {
            holder_id,
            heap_id: heap.heap_id(),
            pinned_word,
            prev_in_holder: NO_SLOT,
            next_in_holder,
        }));
        self.active_count += 1;
        let capsule_id = u64::from(idx_u32) + 1;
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
        match &self.slots[idx] {
            CapsuleSlot::Released => return Err(DlPackError::DoubleDelete(capsule_id)),
            CapsuleSlot::Active(entry) if entry.heap_id != heap.heap_id() => {
                return Err(DlPackError::HeapMismatch(capsule_id));
            }
            CapsuleSlot::Active(_) => {}
        }
        self.unlink_and_release_slot(heap, idx);
        Ok(())
    }

    fn unlink_and_release_slot(&mut self, heap: &mut RtHeap, idx: usize) {
        let CapsuleSlot::Active(pinned) =
            std::mem::replace(&mut self.slots[idx], CapsuleSlot::Released)
        else {
            return;
        };
        self.active_count -= 1;
        let prev = pinned.prev_in_holder;
        let next = pinned.next_in_holder;
        if prev != NO_SLOT
            && let CapsuleSlot::Active(p) = &mut self.slots[prev as usize]
        {
            p.next_in_holder = next;
        }
        if next != NO_SLOT
            && let CapsuleSlot::Active(n) = &mut self.slots[next as usize]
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
            let CapsuleSlot::Active(p) = &self.slots[cur as usize] else {
                break;
            };
            if p.heap_id != heap.heap_id() {
                return Err(DlPackError::HeapMismatch(u64::from(cur) + 1));
            }
            cur = p.next_in_holder;
        }
        self.holders.remove(holder_id);
        let mut cur = entry.head;
        let mut released_count = 0usize;
        while cur != NO_SLOT {
            let CapsuleSlot::Active(pinned) =
                std::mem::replace(&mut self.slots[cur as usize], CapsuleSlot::Released)
            else {
                break;
            };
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
        match &self.slots[idx] {
            CapsuleSlot::Active(_) => Err(DlPackError::MutableAliasRejected(capsule.capsule_id)),
            CapsuleSlot::Released => Err(DlPackError::DoubleDelete(capsule.capsule_id)),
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
        let mode = if capsule.is_read_only() && transfer_exclusive_immutable {
            DlPackImportMode::ZeroCopyReadOnlyTransfer
        } else {
            DlPackImportMode::CopiedImmutable
        };
        Ok((owned, mode))
    }
}
