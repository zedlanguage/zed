//! Sealed W^X [`WxCodePage`] descriptors unified onto [`crate::live_eval::LiveCodeTable`],
//! [`FnPatchSpec`], and [`LiveFnSlot`] data types (`design/05-08 §2.1`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_hash::Digest;
use zed_rt::PortCaps;

use crate::live_eval::{FnSlotId as EvalFnSlotId, LiveFnHandle, WxPageId};
use crate::live_patch::types::{CodeTier, Epoch, FnSlotId, HandleId, compute_code_page_digest};

/// Authoritative backing descriptor for a sealed [`WxCodePage`] entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WxPageBacking {
    /// Real immutable RX Cranelift `JitModule` page owned by [`crate::live_eval::LiveCodeTable`].
    LiveEval {
        /// Bound slot inside the embedded `live_eval::LiveCodeTable`.
        eval_slot: EvalFnSlotId,
        /// Unique monotonic [`WxPageId`] of the mapped RX page.
        page_id: WxPageId,
        /// Copyable native handle for `O(1)` verified execution.
        handle: LiveFnHandle,
        /// Publication epoch inside `live_eval::LiveCodeTable` for QSBR pinning.
        eval_epoch: u64,
    },
    /// Abstract digest-only slot (when callers supply raw [`FnPatchSpec`] without Zed source/ZIR).
    AbstractSpec,
}

/// Sealed immutable RX code page descriptor unified onto [`crate::live_eval::LiveCodeTable`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WxCodePage {
    /// Owning logical function slot.
    pub slot: FnSlotId,
    /// Strictly monotonic per-slot version number.
    pub version: u64,
    /// Epoch at which this code page was published.
    pub published_epoch: Epoch,
    /// BLAKE3 integrity digest of this compiled page.
    pub code_digest: Digest,
    /// Compiled code footprint in bytes (for telemetry).
    pub code_bytes: usize,
    /// True once W^X sealing transitioned private RW memory to immutable RX.
    pub sealed_rx: bool,
    /// Real `live_eval::LiveCodeTable` W^X backing handle (or abstract spec).
    pub backing: WxPageBacking,
}

impl WxCodePage {
    /// Wraps a real sealed W^X [`LiveFnHandle`] published in `live_eval::LiveCodeTable`.
    #[must_use]
    pub(crate) fn from_live_handle(
        slot: FnSlotId,
        version: u64,
        epoch: Epoch,
        handle: LiveFnHandle,
        code_bytes: usize,
    ) -> Self {
        Self {
            slot,
            version,
            published_epoch: epoch,
            code_digest: compute_code_page_digest(slot, version, handle.alpha_hash()),
            code_bytes: code_bytes.max(16),
            sealed_rx: true,
            backing: WxPageBacking::LiveEval {
                eval_slot: handle.slot(),
                page_id: handle.page_id(),
                handle,
                eval_epoch: handle.epoch(),
            },
        }
    }

    /// Creates a non-executable descriptor for raw digest-only [`FnPatchSpec`] callers.
    #[must_use]
    pub(crate) fn from_abstract_spec(
        slot: FnSlotId,
        version: u64,
        epoch: Epoch,
        alpha_hash: Digest,
        code_bytes: usize,
    ) -> Self {
        Self {
            slot,
            version,
            published_epoch: epoch,
            code_digest: compute_code_page_digest(slot, version, alpha_hash),
            code_bytes: code_bytes.max(16),
            sealed_rx: true,
            backing: WxPageBacking::AbstractSpec,
        }
    }

    /// Returns `true` iff this page is backed by a real mapped Cranelift W^X `JitModule`.
    #[inline]
    #[must_use]
    pub const fn is_executable(&self) -> bool {
        matches!(self.backing, WxPageBacking::LiveEval { .. })
    }

    /// Returns the bound `live_eval::FnSlotId` when backed by a real W^X page.
    #[inline]
    #[must_use]
    pub const fn eval_slot(&self) -> Option<EvalFnSlotId> {
        match self.backing {
            WxPageBacking::LiveEval { eval_slot, .. } => Some(eval_slot),
            WxPageBacking::AbstractSpec => None,
        }
    }

    /// Returns the real [`WxPageId`] when backed by `live_eval::LiveCodeTable`.
    #[inline]
    #[must_use]
    pub const fn wx_page_id(&self) -> Option<WxPageId> {
        match self.backing {
            WxPageBacking::LiveEval { page_id, .. } => Some(page_id),
            WxPageBacking::AbstractSpec => None,
        }
    }

    /// Returns the copyable native [`LiveFnHandle`] when backed by `live_eval::LiveCodeTable`.
    #[inline]
    #[must_use]
    pub const fn live_handle(&self) -> Option<LiveFnHandle> {
        match self.backing {
            WxPageBacking::LiveEval { handle, .. } => Some(handle),
            WxPageBacking::AbstractSpec => None,
        }
    }
}

/// Input specification describing one candidate function definition or edit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FnPatchSpec {
    /// Logical function name.
    pub name: String,
    /// Canonical type + layout + effects + capability signature digest.
    pub sig_hash: Digest,
    /// α-invariant BLAKE3 ZIR body digest.
    pub alpha_hash: Digest,
    /// Verified ZIR artifact digest (must be non-zero unless tampered).
    pub verified_zir_digest: Digest,
    /// Requested execution tier (`InterpretedZir` or `NativeCodePage`).
    pub tier: CodeTier,
    /// Required port capabilities for this function.
    pub required_caps: PortCaps,
    /// Whether this function performs external port reads.
    pub reads_external: bool,
    /// Whether this function commits irreversible external writes.
    pub writes_external: bool,
    /// Estimated compiled code size in bytes.
    pub code_bytes: usize,
    /// Direct callees referenced by this function (by slot ID).
    pub callees: Vec<FnSlotId>,
}

/// Atomic versioned entry backing a stable logical [`FnSlotId`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LiveFnSlot {
    /// Logical slot identifier.
    pub slot: FnSlotId,
    /// Function name.
    pub name: String,
    /// Strictly monotonic per-slot version.
    pub version: u64,
    /// Canonical signature + layout + effect + capability hash.
    pub sig_hash: Digest,
    /// α-invariant ZIR body hash.
    pub alpha_hash: Digest,
    /// Current execution tier.
    pub tier: CodeTier,
    /// Verified ZIR digest.
    pub zir_digest: Digest,
    /// Sealed immutable RX code page when promoted to native.
    pub code_page: Option<WxCodePage>,
    /// Publication epoch for QSBR reclamation.
    pub epoch: Epoch,
    /// True after `live_remove_fn` tombstones this slot.
    pub tombstoned: bool,
    /// Required port capabilities enforced on splice and interface-cone recompile.
    pub required_caps: PortCaps,
    /// Whether this function reads external ports.
    pub reads_external: bool,
    /// Whether this function writes irreversible external ports.
    pub writes_external: bool,
    /// Direct callees of this function.
    pub callees: Vec<FnSlotId>,
    /// Reverse-dependency set of direct callers (for `O(|dirty_cone|)` propagation).
    pub callers: BTreeSet<FnSlotId>,
    /// Dependent `PeSpecialize` / `MixResidual` instance IDs.
    pub dependent_specializations: BTreeSet<u64>,
    /// Dependent `RetainedPort` handle IDs.
    pub dependent_retained_ports: BTreeSet<HandleId>,
    /// Bound executable slot in the embedded `live_eval::LiveCodeTable` (when compiled from Zed/ZIR).
    pub eval_slot: Option<EvalFnSlotId>,
    /// `true` when this slot executes `#secret` / `@cryptosafe` code (strictly constant-time native).
    pub uses_secret_or_cryptosafe: bool,
}

/// Retired code page waiting for all epochs `<= retired_at` to drain.
#[derive(Clone, Debug)]
pub(crate) struct RetiredPage {
    pub(crate) retired_at: Epoch,
    pub(crate) _page: WxCodePage,
}
