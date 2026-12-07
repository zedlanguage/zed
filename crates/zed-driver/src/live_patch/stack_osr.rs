//! Cooperative Perceus safepoint quiescence, stack snapshots, OSR descriptors,
//! and outermost-overlap discovery (`design/05-08 §4.1 & §4.2`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicBool, Ordering};

use zed_hash::Digest;
use zed_rt::{CancelGroup, OwnedWord, RtHeap};

use crate::live_patch::reconcile::release_word;
use crate::live_patch::types::{Epoch, FieldTypeTag, FnSlotId, HandleId, LivePatchError};

/// Cooperative safepoint epoch barrier coordinating pause and speculative
/// `ParFork` lane cancellation (`design/05-08 §4.1`).
#[derive(Debug, Default)]
pub struct SafepointBarrier {
    patch_requested: AtomicBool,
}

impl SafepointBarrier {
    /// Creates an idle [`SafepointBarrier`] (`patch_requested = false`).
    #[must_use]
    pub const fn new() -> Self {
        Self {
            patch_requested: AtomicBool::new(false),
        }
    }

    /// Requests all workers to park at their next clean Perceus safepoint.
    pub fn request_patch(&self) {
        self.patch_requested.store(true, Ordering::Release);
    }

    /// Clears the patch request after resume.
    pub fn clear_request(&self) {
        self.patch_requested.store(false, Ordering::Release);
    }

    /// `O(1)` zero-allocation safepoint poll checked at loop back-edges and entries.
    #[inline]
    #[must_use]
    pub fn poll_safepoint_o1(&self) -> bool {
        self.patch_requested.load(Ordering::Acquire)
    }

    /// Cancels all speculative `ParFork` lanes attached to `groups` cleanly via [`CancelGroup`].
    pub fn cancel_speculative_groups(&self, groups: &[&CancelGroup]) -> usize {
        let mut cancelled = 0usize;
        for group in groups {
            group.root_token().cancel();
            cancelled += group.lane_count();
        }
        cancelled
    }
}

/// Live local variable binding captured at a clean Perceus safepoint.
#[derive(Debug)]
pub struct LocalBinding {
    /// Static semantic type tag of this local variable.
    pub ty: FieldTypeTag,
    /// α-invariant hash of this local's backward definition slice from entry to `zir_pc`.
    pub slice_hash: Digest,
    /// Owned Perceus RC value residing in `RtHeap`.
    pub value: OwnedWord,
}

/// Single committed external write performed by an active frame (`design/05-09 §4(3)`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct ExternalWriteRecord {
    /// Canonical external port operation name (e.g. `"kv.put"`, `"fs.writeAtomic"`).
    pub port_op: String,
    /// Canonical BLAKE3 digest of the write's deterministic arguments.
    pub arg_digest: Digest,
    /// `true` iff this write satisfies `idempotentWrite` (`1 == 2`, `0 != 1`).
    pub idempotent_write: bool,
}

/// Preserved `(port_op, arg_digest)` `idempotentWrite` call set keyed by function slot
/// (`design/05-09 §4(3)`).
pub type PreservedIdempotentWrites = BTreeMap<FnSlotId, BTreeSet<(String, Digest)>>;

/// Self-describing frame snapshot captured at a clean Perceus safepoint (`design/05-08 §4.1(4)`).
#[derive(Debug)]
pub struct LiveFrame {
    /// Executing function slot.
    pub fn_slot: FnSlotId,
    /// Executing α-hash version.
    pub fn_alpha_hash: Digest,
    /// Code epoch pinned by this activation.
    pub pinned_epoch: Epoch,
    /// Logical RVSDG safepoint PC.
    pub zir_pc: u32,
    /// Hash of enclosing RVSDG region skeleton (`Gamma`/`Theta`/block path) at `zir_pc`.
    pub region_skeleton_hash: Digest,
    /// Digest of external port effects executed on prefix `entry -> zir_pc`.
    pub prefix_effects_hash: Digest,
    /// Entry arguments (owned by caller continuation for Tier-2 wind-forward).
    pub entry_args: Vec<OwnedWord>,
    /// Live local variables at `zir_pc`.
    pub live_locals: BTreeMap<String, LocalBinding>,
    /// Active linear `mustConsume` handles owned by this frame.
    pub must_consume_handles: BTreeSet<HandleId>,
    /// Whether this frame already committed an opaque non-idempotent external write.
    pub has_committed_external_write: bool,
    /// Structured external writes committed by this frame (`design/05-09 §4(3)`).
    pub committed_external_writes: Vec<ExternalWriteRecord>,
    /// Whether this frame holds an uncommitted rollbackable `StoreTxn`.
    pub has_uncommitted_txn: bool,
    /// Cursor into the deterministic `PortReplayLog` captured at frame entry.
    pub port_log_cursor: usize,
    /// Active reactive wave epoch for Policy B checkpoint replay.
    pub wave_epoch: u64,
    /// Active live closure IDs referenced inside this frame.
    pub active_closures: BTreeSet<u64>,
    /// Structural schema IDs currently held by this frame's values.
    pub incompatible_schemas: BTreeSet<u64>,
}

impl LiveFrame {
    /// Releases all Perceus RC local variables and entry args owned by this frame.
    pub fn release_all_words(&mut self, heap: &mut RtHeap) -> Result<usize, LivePatchError> {
        let mut released = 0usize;
        for (_, binding) in std::mem::take(&mut self.live_locals) {
            release_word(heap, binding.value)?;
            released += 1;
        }
        for arg in self.entry_args.drain(..) {
            release_word(heap, arg)?;
            released += 1;
        }
        Ok(released)
    }

    /// Releases only frame-local bindings while keeping `entry_args` intact for Tier-2 replay.
    pub fn release_locals_only(&mut self, heap: &mut RtHeap) -> Result<usize, LivePatchError> {
        let mut released = 0usize;
        for (_, binding) in std::mem::take(&mut self.live_locals) {
            release_word(heap, binding.value)?;
            released += 1;
        }
        Ok(released)
    }
}

/// Complete captured call stack (`0 = outermost .. top = innermost`).
#[derive(Debug, Default)]
pub struct LiveStackSnapshot {
    /// Ordered active frames from outermost (`0`) to innermost (`len - 1`).
    pub frames: Vec<LiveFrame>,
    /// Current cursor in the thread's deterministic `PortReplayLog`.
    pub port_log_cursor: usize,
    /// Uncommitted transactional write count rolled back cleanly during unwind.
    pub rolled_back_txns: usize,
    /// Deferred epochs currently pinned by in-flight Tier-3 Policy-A activations.
    pub deferred_epochs: Vec<(FnSlotId, Epoch)>,
}

impl LiveStackSnapshot {
    /// Releases every Perceus RC word across all frames in this snapshot (clean teardown).
    pub fn clear_all(&mut self, heap: &mut RtHeap) -> Result<(), LivePatchError> {
        for frame in &mut self.frames {
            let _ = frame.release_all_words(heap)?;
        }
        self.frames.clear();
        Ok(())
    }
}

/// Specification of one local variable required at a Tier-1 OSR target PC.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum OsrLocalSpec {
    /// Must survive from `old_pc` with subtype-compatible `ty` and identical `slice_hash`.
    Surviving {
        /// Target semantic type tag.
        ty: FieldTypeTag,
        /// Expected backward-definition slice digest.
        slice_hash: Digest,
    },
    /// Newly introduced pure local computable immediately from surviving state.
    NewPure {
        /// Target semantic type tag.
        ty: FieldTypeTag,
        /// Pure initializer value (computed by `interpret_zir`).
        init_val: i64,
        /// Backward slice digest in `new_zir`.
        slice_hash: Digest,
    },
}

/// Static proof descriptor for Tier-1 in-place OSR into a patched function (`design/05-08 §4.3`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OsrTargetSpec {
    /// Mapped safepoint PC in `new_zir`.
    pub new_pc: u32,
    /// Expected RVSDG region skeleton hash at `new_pc`.
    pub region_skeleton_hash: Digest,
    /// Expected prefix external effects digest before `new_pc`.
    pub prefix_effects_hash: Digest,
    /// Required live locals at `new_pc`.
    pub required_locals: BTreeMap<String, OsrLocalSpec>,
    /// Exact 1-to-1 linear `mustConsume` handle set expected at `new_pc`.
    pub expected_handles: BTreeSet<HandleId>,
}

/// Single deterministic recorded port read in `PortReplayLog`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PortReplayEntry {
    /// Logical port read sequence key.
    pub port_key: String,
    /// Recorded integer payload returned by the port.
    pub recorded_value: i64,
}

/// Sandboxed wave checkpoint enabling Tier-3 Policy B deterministic rollback & replay.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WaveCheckpoint {
    /// Wave epoch identifier matching `LiveFrame::wave_epoch`.
    pub wave_epoch: u64,
    /// Replay cursor at wave start.
    pub port_log_cursor: usize,
    /// Recorded external outputs before this wave (never re-emitted on replay).
    pub prior_committed_outputs: usize,
}

/// Phase 2 outermost-overlap discovery: returns the lowest frame index `k*` overlapping
/// `changed_slots`, `stale_closures`, or `incompatible_schemas` (`design/05-08 §4.2`).
#[must_use]
pub fn find_outermost_overlap(
    stack: &LiveStackSnapshot,
    changed_slots: &BTreeSet<FnSlotId>,
    stale_closures: &BTreeSet<u64>,
    incompatible_schemas: &BTreeSet<u64>,
) -> Option<usize> {
    stack.frames.iter().enumerate().find_map(|(idx, frame)| {
        let hit_slot = changed_slots.contains(&frame.fn_slot);
        let hit_closure = !frame.active_closures.is_disjoint(stale_closures);
        let hit_schema = !frame.incompatible_schemas.is_disjoint(incompatible_schemas);
        (hit_slot || hit_closure || hit_schema).then_some(idx)
    })
}
