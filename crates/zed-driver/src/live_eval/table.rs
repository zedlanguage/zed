//! W^X epoch-reclaimed [`LiveCodeTable`], dynamic function add/replace/remove,
//! QSBR epoch drain, and adaptive break-even tier promotion (`design/05-08 §2.1`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet, VecDeque};

use zed_hash::{Digest, FastHashSet};
use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext};
use zed_stage::StageLimits;
use zed_zir::NodeId;

use crate::live_eval::cap::{ExecutionTier, FnSlotId, LivePatchCap, LiveTableConfig, WxPageId};
use crate::live_eval::interp::eval_zir_artifact_with_topo;
use crate::live_eval::interp_topo::compute_module_topo_orders;
use crate::live_eval::types::{LiveEvalError, VerifiedZirArtifact, runtime_err};
use crate::live_eval::verify::reverify_artifact_for_cap;
use crate::live_eval::wx_page::{LiveFnHandle, WxCodePage};

mod promote;

use self::promote::{min_stage_limits, resolve_effective_tier, revoked_grant_err};

struct LiveFnSlot {
    version: u64,
    sig_hash: Digest,
    alpha_hash: Digest,
    tier: ExecutionTier,
    zir_handle: Box<VerifiedZirArtifact>,
    topo: Vec<Vec<NodeId>>,
    limits: StageLimits,
    code_page: Option<Box<WxCodePage>>,
    epoch: u64,
    invocations: u64,
    jit_threshold: u64,
    allow_native_promotion: bool,
    patch_grant_id: u64,
    eval_grant_id: u64,
    revoked_by_grant: Option<u64>,
    removed: bool,
}

struct RetiredCodePage {
    retire_epoch: u64,
    page: Option<Box<WxCodePage>>,
    _zir: Option<Box<VerifiedZirArtifact>>,
    patch_grant_id: u64,
    eval_grant_id: u64,
    prev_allow_native: bool,
    prev_limits: StageLimits,
    revoked_by_grant: Option<u64>,
}

/// Indirect `FnSlotId` function table owning immutable W^X [`WxCodePage`]s with
/// strict QSBR epoch reclamation, dynamic add/replace/remove, and adaptive
/// `InterpretedZir -> NativeCodePage` tier promotion (`design/05-08 §2.1`).
pub struct LiveCodeTable {
    slots: Vec<LiveFnSlot>,
    next_page_id: u64,
    resident_pages: FastHashSet<WxPageId>,
    revoked_grants: BTreeSet<u64>,
    current_epoch: u64,
    pinned_epochs: BTreeMap<u64, u32>,
    retired_pages: VecDeque<RetiredCodePage>,
    retired_page_count: usize,
    reclaimed_pages: u64,
    promotions: u64,
    promotion_failures: u64,
    config: LiveTableConfig,
    #[cfg(test)]
    force_promote_fail: bool,
}

impl LiveCodeTable {
    /// Creates an empty [`LiveCodeTable`] configured by `config`.
    #[must_use]
    pub fn new(config: LiveTableConfig) -> Self {
        Self {
            slots: Vec::new(),
            next_page_id: 1,
            resident_pages: FastHashSet::default(),
            revoked_grants: BTreeSet::new(),
            current_epoch: 0,
            pinned_epochs: BTreeMap::new(),
            retired_pages: VecDeque::new(),
            retired_page_count: 0,
            reclaimed_pages: 0,
            promotions: 0,
            promotion_failures: 0,
            config,
            #[cfg(test)]
            force_promote_fail: false,
        }
    }

    /// Revokes `grant_id` inside this table so cloned capability copies and all
    /// live/promoted/retired slots authorized by `grant_id` fail closed immediately.
    pub fn revoke_grant(&mut self, grant_id: u64) {
        self.revoke_slots_for_grant(grant_id);
    }

    fn check_cap_not_revoked(&self, cap: &LivePatchCap) -> Result<(), LiveEvalError> {
        if self.revoked_grants.contains(&cap.grant_id)
            || self.revoked_grants.contains(&cap.eval_cap.grant_id)
        {
            return Err(LiveEvalError::CapDenied {
                reason: format!("capability grant #{} was revoked in table", cap.grant_id),
            });
        }
        Ok(())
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
        self.check_cap_not_revoked(cap)?;
        cap.validate_table_mutation()?;
        reverify_artifact_for_cap(cap.eval_cap(), &artifact)?;
        let effective_tier = resolve_effective_tier(&artifact, initial_tier, cap)?;
        let slot_idx = u32::try_from(self.slots.len()).map_err(runtime_err)?;
        let slot_id = FnSlotId(slot_idx);
        let epoch = self.current_epoch;
        let sig_hash = artifact.sig_hash;
        let alpha_hash = artifact.alpha_hash;
        let topo = compute_module_topo_orders(&artifact.module);
        let limits = min_stage_limits(self.config.eval_limits, cap.eval_cap().max_limits);
        let (page_id, page) = match effective_tier {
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
            tier: effective_tier,
            zir_handle: Box::new(artifact),
            topo,
            limits,
            code_page: page,
            epoch,
            invocations: 0,
            jit_threshold: self.config.effective_jit_threshold(),
            allow_native_promotion: cap.allow_native_codegen,
            patch_grant_id: cap.grant_id,
            eval_grant_id: cap.eval_cap.grant_id,
            revoked_by_grant: None,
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
        self.check_cap_not_revoked(cap)?;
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
        reverify_artifact_for_cap(cap.eval_cap(), &artifact)?;
        let next_tier = resolve_effective_tier(&artifact, target_tier.unwrap_or(cur_tier), cap)?;

        let next_epoch = self.current_epoch.saturating_add(1);
        let next_page = match next_tier {
            ExecutionTier::InterpretedZir => None,
            ExecutionTier::NativeCodePage => {
                Some(self.compile_native_page(&artifact, next_epoch)?.1)
            }
        };

        let next_sig = artifact.sig_hash;
        let next_alpha = artifact.alpha_hash;
        let next_topo = compute_module_topo_orders(&artifact.module);
        let next_limits = min_stage_limits(self.config.eval_limits, cap.eval_cap().max_limits);
        let next_zir = Box::new(artifact);
        self.current_epoch = next_epoch;

        let entry = &mut self.slots[idx];
        let old_patch_gid = entry.patch_grant_id;
        let old_eval_gid = entry.eval_grant_id;
        let old_allow_native = entry.allow_native_promotion;
        let old_limits = entry.limits;
        let old_revoked = entry.revoked_by_grant;
        let old_page = std::mem::replace(&mut entry.code_page, next_page);
        let old_zir = std::mem::replace(&mut entry.zir_handle, next_zir);
        entry.version = entry.version.saturating_add(1);
        entry.sig_hash = next_sig;
        entry.alpha_hash = next_alpha;
        entry.tier = next_tier;
        entry.topo = next_topo;
        entry.limits = next_limits;
        entry.epoch = next_epoch;
        entry.invocations = 0;
        entry.allow_native_promotion = cap.allow_native_codegen;
        entry.patch_grant_id = cap.grant_id;
        entry.eval_grant_id = cap.eval_cap.grant_id;
        entry.revoked_by_grant = None;
        let new_ver = entry.version;

        if old_page.is_some() {
            self.retired_page_count = self.retired_page_count.saturating_add(1);
        }
        self.retired_pages.push_back(RetiredCodePage {
            retire_epoch: next_epoch,
            page: old_page,
            _zir: Some(old_zir),
            patch_grant_id: old_patch_gid,
            eval_grant_id: old_eval_gid,
            prev_allow_native: old_allow_native,
            prev_limits: old_limits,
            revoked_by_grant: old_revoked,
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
        self.check_cap_not_revoked(cap)?;
        cap.validate_table_mutation()?;
        let next_epoch = self.current_epoch.saturating_add(1);
        let entry = self
            .slots
            .get_mut(slot.0 as usize)
            .ok_or(LiveEvalError::SlotNotFound { slot })?;
        if entry.removed {
            return Err(LiveEvalError::FnRemoved { slot });
        }
        let old_patch_gid = entry.patch_grant_id;
        let old_eval_gid = entry.eval_grant_id;
        let old_allow_native = entry.allow_native_promotion;
        let old_limits = entry.limits;
        let old_revoked = entry.revoked_by_grant;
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
                patch_grant_id: old_patch_gid,
                eval_grant_id: old_eval_gid,
                prev_allow_native: old_allow_native,
                prev_limits: old_limits,
                revoked_by_grant: old_revoked,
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
            if let Some(gid) = entry.revoked_by_grant {
                return Err(revoked_grant_err(gid));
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
            let _ = self.try_promote_slot(idx);
        }
        let entry = &self.slots[idx];
        match (&entry.code_page, entry.tier) {
            (Some(page), ExecutionTier::NativeCodePage) => page.invoke_values(args),
            _ => {
                if entry.zir_handle.uses_secret_or_cryptosafe {
                    return Err(LiveEvalError::CapDenied {
                        reason: "constant-time: interpreted tier forbidden for #secret/@cryptosafe"
                            .to_owned(),
                    });
                }
                eval_zir_artifact_with_topo(
                    &entry.zir_handle,
                    &entry.topo,
                    args,
                    entry.limits,
                    self.config.stack_limit,
                )
            }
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
        if let Some(gid) = entry.revoked_by_grant {
            return Err(revoked_grant_err(gid));
        }
        let Some(page) = entry.code_page.as_deref() else {
            return Err(runtime_err(format!(
                "{slot} is not compiled to NativeCodePage"
            )));
        };
        Ok(page)
    }

    fn require_handle_page(&self, handle: &LiveFnHandle) -> Result<&WxCodePage, LiveEvalError> {
        let entry = self
            .slots
            .get(handle.slot.0 as usize)
            .ok_or(LiveEvalError::SlotNotFound { slot: handle.slot })?;
        if entry.removed {
            return Err(LiveEvalError::FnRemoved { slot: handle.slot });
        }
        if let Some(gid) = entry.revoked_by_grant {
            return Err(revoked_grant_err(gid));
        }
        if handle.sig_hash != entry.sig_hash || handle.version != entry.version {
            return Err(LiveEvalError::StaleHandle {
                slot: handle.slot,
                handle_version: handle.version,
                current_version: entry.version,
            });
        }
        let Some(page) = entry.code_page.as_deref() else {
            return Err(runtime_err(format!(
                "{} is not compiled to NativeCodePage",
                handle.slot
            )));
        };
        Ok(page)
    }

    /// Invokes a previously returned [`LiveFnHandle`] directly against its active
    /// sealed W^X code page in `O(1)` time, rejecting stale version/signature handles.
    pub fn invoke_handle(
        &self,
        handle: &LiveFnHandle,
        args: &[Value],
    ) -> Result<Value, LiveEvalError> {
        self.require_handle_page(handle)?.invoke_values(args)
    }

    pub(crate) fn invoke_handle_i64_zero_alloc(
        &self,
        handle: &LiveFnHandle,
        rt: &mut RtContext,
        arg: &OwnedWord,
    ) -> Result<i64, LiveEvalError> {
        self.require_handle_page(handle)?
            .invoke_i64_zero_alloc(rt, arg)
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
}

#[cfg(test)]
mod audit_tests;
