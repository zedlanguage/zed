//! W^X epoch-reclaimed [`LiveCodeTable`], dynamic function add/replace/remove,
//! QSBR epoch drain, and adaptive break-even tier promotion (`design/05-08 §2.1`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, VecDeque};

use zed_hash::{Digest, FastHashSet};
use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext};

use crate::live_eval::cap::{
    EpochPin, ExecutionTier, FnSlotId, LivePatchCap, LiveTableConfig, WxPageId,
};
use crate::live_eval::interp::eval_zir_artifact;
use crate::live_eval::types::{
    LiveEvalError, LiveSlotSnapshot, LiveTableStats, VerifiedZirArtifact, runtime_err,
};
use crate::live_eval::verify::reverify_artifact_for_cap;
use crate::live_eval::wx_page::{LiveFnHandle, WxCodePage};

struct LiveFnSlot {
    version: u64,
    sig_hash: Digest,
    alpha_hash: Digest,
    tier: ExecutionTier,
    zir_handle: Box<VerifiedZirArtifact>,
    code_page: Option<Box<WxCodePage>>,
    epoch: u64,
    invocations: u64,
    jit_threshold: u64,
    allow_native_promotion: bool,
    removed: bool,
}

struct RetiredCodePage {
    retire_epoch: u64,
    page: Option<Box<WxCodePage>>,
    _zir: Option<Box<VerifiedZirArtifact>>,
}

/// Indirect `FnSlotId` function table owning immutable W^X [`WxCodePage`]s with
/// strict QSBR epoch reclamation, dynamic add/replace/remove, and adaptive
/// `InterpretedZir -> NativeCodePage` tier promotion (`design/05-08 §2.1`).
pub struct LiveCodeTable {
    slots: Vec<LiveFnSlot>,
    next_page_id: u64,
    resident_pages: FastHashSet<WxPageId>,
    current_epoch: u64,
    pinned_epochs: BTreeMap<u64, u32>,
    retired_pages: VecDeque<RetiredCodePage>,
    retired_page_count: usize,
    reclaimed_pages: u64,
    promotions: u64,
    config: LiveTableConfig,
}

impl LiveCodeTable {
    /// Creates an empty [`LiveCodeTable`] configured by `config`.
    #[must_use]
    pub fn new(config: LiveTableConfig) -> Self {
        Self {
            slots: Vec::new(),
            next_page_id: 1,
            resident_pages: FastHashSet::default(),
            current_epoch: 0,
            pinned_epochs: BTreeMap::new(),
            retired_pages: VecDeque::new(),
            retired_page_count: 0,
            reclaimed_pages: 0,
            promotions: 0,
            config,
        }
    }

    /// Returns the active table configuration.
    #[inline]
    #[must_use]
    pub const fn config(&self) -> LiveTableConfig {
        self.config
    }

    /// Dynamically registers a verified function in `initial_tier` and returns
    /// its stable logical [`FnSlotId`].
    pub fn live_add_fn(
        &mut self,
        cap: &LivePatchCap,
        artifact: VerifiedZirArtifact,
        initial_tier: ExecutionTier,
    ) -> Result<FnSlotId, LiveEvalError> {
        let (slot, _) = self.add_slot_inner(cap, artifact, initial_tier)?;
        Ok(slot)
    }

    /// Compiles and registers a verified function directly into a sealed W^X
    /// `NativeCodePage`, returning a [`LiveFnHandle`].
    pub(crate) fn add_native_with_handle(
        &mut self,
        cap: &LivePatchCap,
        artifact: VerifiedZirArtifact,
    ) -> Result<LiveFnHandle, LiveEvalError> {
        let sig_hash = artifact.sig_hash;
        let alpha_hash = artifact.alpha_hash;
        let epoch = self.current_epoch;
        let (slot, page_id) = self.add_slot_inner(cap, artifact, ExecutionTier::NativeCodePage)?;
        Ok(LiveFnHandle {
            slot,
            version: 1,
            page_id: page_id.unwrap_or(WxPageId(0)),
            sig_hash,
            alpha_hash,
            tier: ExecutionTier::NativeCodePage,
            epoch,
        })
    }

    fn alloc_page_id(&mut self) -> WxPageId {
        let id = WxPageId(self.next_page_id);
        self.next_page_id = self.next_page_id.saturating_add(1);
        id
    }

    fn compile_native_page(
        &mut self,
        artifact: &VerifiedZirArtifact,
        epoch: u64,
    ) -> Result<(WxPageId, Box<WxCodePage>), LiveEvalError> {
        let pid = self.alloc_page_id();
        let compiled = WxCodePage::compile_from_artifact(
            pid,
            artifact,
            self.config.opt_level,
            self.config.enable_proof_opts,
            self.config.stack_limit,
            epoch,
        )?;
        self.resident_pages.insert(pid);
        Ok((pid, Box::new(compiled)))
    }

    fn add_slot_inner(
        &mut self,
        cap: &LivePatchCap,
        artifact: VerifiedZirArtifact,
        initial_tier: ExecutionTier,
    ) -> Result<(FnSlotId, Option<WxPageId>), LiveEvalError> {
        cap.validate_table_mutation()?;
        if initial_tier == ExecutionTier::NativeCodePage {
            cap.validate_native()?;
        }
        reverify_artifact_for_cap(cap.eval_cap(), &artifact)?;
        let slot_idx = u32::try_from(self.slots.len()).map_err(runtime_err)?;
        let slot_id = FnSlotId(slot_idx);
        let epoch = self.current_epoch;
        let sig_hash = artifact.sig_hash;
        let alpha_hash = artifact.alpha_hash;
        let (page_id, page) = match initial_tier {
            ExecutionTier::InterpretedZir => (None, None),
            ExecutionTier::NativeCodePage => {
                let (pid, compiled) = self.compile_native_page(&artifact, epoch)?;
                (Some(pid), Some(compiled))
            }
        };
        self.slots.push(LiveFnSlot {
            version: 1,
            sig_hash,
            alpha_hash,
            tier: initial_tier,
            zir_handle: Box::new(artifact),
            code_page: page,
            epoch,
            invocations: 0,
            jit_threshold: self.config.effective_jit_threshold(),
            allow_native_promotion: cap.allow_native_codegen,
            removed: false,
        });
        Ok((slot_id, page_id))
    }

    /// Atomically replaces `slot` with a freshly verified version and moves the
    /// superseded code page + ZIR into the QSBR epoch retirement queue (`O(1)`
    /// independent of total slot count).
    pub fn live_replace_fn(
        &mut self,
        cap: &LivePatchCap,
        slot: FnSlotId,
        artifact: VerifiedZirArtifact,
        target_tier: Option<ExecutionTier>,
    ) -> Result<u64, LiveEvalError> {
        cap.validate_table_mutation()?;
        let idx = slot.0 as usize;
        let cur_tier = {
            let entry = self
                .slots
                .get(idx)
                .ok_or(LiveEvalError::SlotNotFound { slot })?;
            if entry.removed {
                return Err(LiveEvalError::FnRemoved { slot });
            }
            entry.tier
        };
        let next_tier = target_tier.unwrap_or(cur_tier);
        if next_tier == ExecutionTier::NativeCodePage {
            cap.validate_native()?;
        }
        reverify_artifact_for_cap(cap.eval_cap(), &artifact)?;

        let next_epoch = self.current_epoch.saturating_add(1);
        let next_page = match next_tier {
            ExecutionTier::InterpretedZir => None,
            ExecutionTier::NativeCodePage => {
                Some(self.compile_native_page(&artifact, next_epoch)?.1)
            }
        };

        let next_sig = artifact.sig_hash;
        let next_alpha = artifact.alpha_hash;
        let next_zir = Box::new(artifact);
        self.current_epoch = next_epoch;

        let entry = &mut self.slots[idx];
        let old_page = std::mem::replace(&mut entry.code_page, next_page);
        let old_zir = std::mem::replace(&mut entry.zir_handle, next_zir);
        entry.version = entry.version.saturating_add(1);
        entry.sig_hash = next_sig;
        entry.alpha_hash = next_alpha;
        entry.tier = next_tier;
        entry.epoch = next_epoch;
        entry.invocations = 0;
        entry.allow_native_promotion = cap.allow_native_codegen;
        let new_ver = entry.version;

        if old_page.is_some() {
            self.retired_page_count = self.retired_page_count.saturating_add(1);
        }
        self.retired_pages.push_back(RetiredCodePage {
            retire_epoch: next_epoch,
            page: old_page,
            _zir: Some(old_zir),
        });
        Ok(new_ver)
    }

    /// Tombstones `slot` (`#fnRemoved` on all subsequent invocations or
    /// replacements) and queues its W^X code page for epoch reclamation.
    pub fn live_remove_fn(
        &mut self,
        cap: &LivePatchCap,
        slot: FnSlotId,
    ) -> Result<(), LiveEvalError> {
        cap.validate_table_mutation()?;
        let next_epoch = self.current_epoch.saturating_add(1);
        let entry = self
            .slots
            .get_mut(slot.0 as usize)
            .ok_or(LiveEvalError::SlotNotFound { slot })?;
        if entry.removed {
            return Err(LiveEvalError::FnRemoved { slot });
        }
        entry.removed = true;
        entry.epoch = next_epoch;
        let old_page = entry.code_page.take();
        self.current_epoch = next_epoch;
        if old_page.is_some() {
            self.retired_page_count = self.retired_page_count.saturating_add(1);
            self.retired_pages.push_back(RetiredCodePage {
                retire_epoch: next_epoch,
                page: old_page,
                _zir: None,
            });
        }
        Ok(())
    }

    /// Invokes `slot` in `O(1)` slot lookup time, automatically promoting
    /// `InterpretedZir -> NativeCodePage` once invocations reach $N_{\text{jit}}^*$
    /// (strictly authorized by `allow_native_promotion` captured from `LivePatchCap`).
    pub fn live_invoke(&mut self, slot: FnSlotId, args: &[Value]) -> Result<Value, LiveEvalError> {
        let idx = slot.0 as usize;
        let needs_promote = {
            let entry = self
                .slots
                .get_mut(idx)
                .ok_or(LiveEvalError::SlotNotFound { slot })?;
            if entry.removed {
                return Err(LiveEvalError::FnRemoved { slot });
            }
            if args.len() != entry.zir_handle.param_count {
                return Err(LiveEvalError::ArityMismatch {
                    expected: entry.zir_handle.param_count,
                    got: args.len(),
                });
            }
            entry.invocations = entry.invocations.saturating_add(1);
            entry.allow_native_promotion
                && entry.tier == ExecutionTier::InterpretedZir
                && entry.invocations >= entry.jit_threshold
        };
        if needs_promote {
            let pid = self.alloc_page_id();
            let epoch = self.current_epoch;
            let opt = self.config.opt_level;
            let proof = self.config.enable_proof_opts;
            let stack_lim = self.config.stack_limit;
            let page = WxCodePage::compile_from_artifact(
                pid,
                &self.slots[idx].zir_handle,
                opt,
                proof,
                stack_lim,
                epoch,
            )?;
            self.slots[idx].code_page = Some(Box::new(page));
            self.slots[idx].tier = ExecutionTier::NativeCodePage;
            self.resident_pages.insert(pid);
            self.promotions = self.promotions.saturating_add(1);
        }
        let entry = &self.slots[idx];
        match (&entry.code_page, entry.tier) {
            (Some(page), ExecutionTier::NativeCodePage) => page.invoke_values(args),
            _ => eval_zir_artifact(
                &entry.zir_handle,
                args,
                self.config.eval_limits,
                self.config.stack_limit,
            ),
        }
    }

    fn require_native_page(&self, slot: FnSlotId) -> Result<&WxCodePage, LiveEvalError> {
        let entry = self
            .slots
            .get(slot.0 as usize)
            .ok_or(LiveEvalError::SlotNotFound { slot })?;
        if entry.removed {
            return Err(LiveEvalError::FnRemoved { slot });
        }
        let Some(page) = entry.code_page.as_deref() else {
            return Err(runtime_err(format!(
                "{slot} is not compiled to NativeCodePage"
            )));
        };
        Ok(page)
    }

    /// Invokes a previously returned [`LiveFnHandle`] directly against its active
    /// sealed W^X code page in `O(1)` time.
    pub fn invoke_handle(
        &self,
        handle: &LiveFnHandle,
        args: &[Value],
    ) -> Result<Value, LiveEvalError> {
        self.require_native_page(handle.slot)?.invoke_values(args)
    }

    /// Strictly `O(1)`, zero-allocation scalar `i64 -> i64` invocation on a
    /// resident `NativeCodePage` slot (for pinned PMU `ExpectZero` scaling).
    pub fn live_invoke_i64_zero_alloc(
        &self,
        slot: FnSlotId,
        rt: &mut RtContext,
        arg: &OwnedWord,
    ) -> Result<i64, LiveEvalError> {
        self.require_native_page(slot)?
            .invoke_i64_zero_alloc(rt, arg)
    }

    /// Returns an `O(1)` immutable snapshot of `slot`'s metadata.
    pub fn slot_snapshot(&self, slot: FnSlotId) -> Result<LiveSlotSnapshot, LiveEvalError> {
        let entry = self
            .slots
            .get(slot.0 as usize)
            .ok_or(LiveEvalError::SlotNotFound { slot })?;
        Ok(LiveSlotSnapshot {
            slot,
            version: entry.version,
            sig_hash: entry.sig_hash,
            alpha_hash: entry.alpha_hash,
            tier: entry.tier,
            epoch: entry.epoch,
            invocations: entry.invocations,
            jit_threshold: entry.jit_threshold,
            removed: entry.removed,
        })
    }

    /// Returns the active [`WxPageId`] of `slot` when compiled to `NativeCodePage`.
    #[must_use]
    pub fn slot_page_id(&self, slot: FnSlotId) -> Option<WxPageId> {
        self.slots
            .get(slot.0 as usize)
            .and_then(|s| s.code_page.as_ref())
            .map(|p| p.page_id())
    }

    /// Returns `true` iff `page_id` is still resident (either active in a slot or
    /// queued awaiting QSBR epoch drain); returns `false` once unmapped and dropped.
    #[inline]
    #[must_use]
    pub fn is_page_resident(&self, page_id: WxPageId) -> bool {
        self.resident_pages.contains(&page_id)
    }

    /// Pins the current table epoch so in-flight readers keep older W^X pages alive.
    pub fn pin_epoch(&mut self) -> EpochPin {
        let ep = self.current_epoch;
        let count = self.pinned_epochs.entry(ep).or_insert(0);
        *count = count.saturating_add(1);
        EpochPin(ep)
    }

    /// Releases a previously acquired [`EpochPin`]. Returns `true` if a matching pin existed.
    pub fn unpin_epoch(&mut self, pin: EpochPin) -> bool {
        let Some(count) = self.pinned_epochs.get_mut(&pin.0) else {
            return false;
        };
        if *count <= 1 {
            self.pinned_epochs.remove(&pin.0);
        } else {
            *count -= 1;
        }
        true
    }

    /// Drains and drops all retired W^X code pages and old ZIR artifacts whose
    /// retirement epoch is strictly safe with respect to all active [`EpochPin`]s.
    /// Returns the number of W^X code pages unmapped and dropped.
    pub fn drain_epochs(&mut self) -> usize {
        let min_pinned = self.pinned_epochs.keys().next().copied();
        let mut drained_pages = 0usize;
        while let Some(front) = self.retired_pages.front() {
            let safe = min_pinned.is_none_or(|min_ep| front.retire_epoch <= min_ep);
            if !safe {
                break;
            }
            if let Some(retired) = self.retired_pages.pop_front() {
                if let Some(page) = retired.page {
                    self.resident_pages.remove(&page.page_id());
                    drop(page);
                    self.retired_page_count = self.retired_page_count.saturating_sub(1);
                    drained_pages += 1;
                    self.reclaimed_pages = self.reclaimed_pages.saturating_add(1);
                }
                drop(retired._zir);
            }
        }
        drained_pages
    }

    /// Returns the number of superseded W^X code pages currently awaiting epoch drain.
    #[inline]
    #[must_use]
    pub const fn retired_code_pages(&self) -> usize {
        self.retired_page_count
    }

    /// Returns the cumulative count of retired code pages reclaimed and dropped.
    #[inline]
    #[must_use]
    pub const fn reclaimed_code_pages(&self) -> u64 {
        self.reclaimed_pages
    }

    /// Returns aggregate [`LiveTableStats`] telemetry across all slots and epochs.
    #[must_use]
    pub fn stats(&self) -> LiveTableStats {
        let mut active_slots = 0usize;
        let mut removed_slots = 0usize;
        let mut live_code_pages = 0usize;
        for slot in &self.slots {
            if slot.removed {
                removed_slots += 1;
            } else {
                active_slots += 1;
            }
            if slot.code_page.is_some() {
                live_code_pages += 1;
            }
        }
        let active_epoch_pins: usize = self.pinned_epochs.values().map(|&c| c as usize).sum();
        LiveTableStats {
            active_slots,
            removed_slots,
            live_code_pages,
            retired_code_pages: self.retired_page_count,
            reclaimed_code_pages: self.reclaimed_pages,
            promotions: self.promotions,
            current_epoch: self.current_epoch,
            active_epoch_pins,
        }
    }
}
