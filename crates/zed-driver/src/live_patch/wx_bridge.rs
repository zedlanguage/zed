//! Unified bridge binding [`super::LiveCodeTable`] directly onto real sealed W^X
//! executable [`crate::live_eval::LiveCodeTable`] JIT code pages (`design/05-08 §2.1`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use zed_stage::rt_compile::InputTaint;
use zed_syntax::SyntaxMode;

use crate::live_eval::verify::compile_verified_artifact_with_mode;
use crate::live_eval::{
    ExecutionTier, FnSlotId as EvalFnSlotId, LiveCodeTable as EvalLiveCodeTable, LiveEvalError,
    LiveFnHandle, LiveTableConfig, VerifiedZirArtifact, WxPageId, compile_zir_to_native,
};
use crate::live_patch::code_table::{
    FnPatchSpec, LiveCodeTable, LiveFnSlot, RetiredPage, WxCodePage,
};
use crate::live_patch::diff::ReactiveDiffPlan;
use crate::live_patch::txn::{PatchUndo, verify_patch_authority};
use crate::live_patch::types::{CodeTier, Epoch, FnSlotId, LivePatchCap, LivePatchError};

/// Recorded mutation on the embedded `live_eval::LiveCodeTable` for LIFO rollback.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[expect(
    clippy::enum_variant_names,
    reason = "undo ops explicitly name the slot action"
)]
pub(crate) enum EvalUndoOp {
    AddedSlot {
        eval_slot: EvalFnSlotId,
    },
    ReplacedSlot {
        eval_slot: EvalFnSlotId,
        prev_table_epoch: u64,
        prev_slot_epoch: u64,
    },
    RemovedSlot {
        eval_slot: EvalFnSlotId,
        prev_table_epoch: u64,
        prev_slot_epoch: u64,
        had_page: bool,
    },
}

/// Replays `ops` in strict reverse LIFO order on `eval_table` during transactional abort.
pub(crate) fn rollback_eval_ops(eval_table: &mut EvalLiveCodeTable, ops: Vec<EvalUndoOp>) {
    for op in ops.into_iter().rev() {
        match op {
            EvalUndoOp::AddedSlot { eval_slot } => eval_table.rollback_last_add(eval_slot),
            EvalUndoOp::ReplacedSlot {
                eval_slot,
                prev_table_epoch,
                prev_slot_epoch,
            } => eval_table.rollback_last_replace(eval_slot, prev_table_epoch, prev_slot_epoch),
            EvalUndoOp::RemovedSlot {
                eval_slot,
                prev_table_epoch,
                prev_slot_epoch,
                had_page,
            } => eval_table.rollback_last_remove(
                eval_slot,
                prev_table_epoch,
                prev_slot_epoch,
                had_page,
            ),
        }
    }
}

/// Exhaustively translates a [`LiveEvalError`] into a [`LivePatchError`].
pub(crate) fn map_eval_err(name: &str, err: LiveEvalError) -> LivePatchError {
    match err {
        LiveEvalError::CapDenied { reason } => LivePatchError::CapabilityDenied { reason },
        LiveEvalError::InvalidZir { reason } => LivePatchError::InvalidZir {
            name: name.to_owned(),
            reason,
        },
        LiveEvalError::CompileFailed { rendered, .. } => LivePatchError::CompileError(rendered),
        LiveEvalError::FnRemoved { slot } => LivePatchError::FunctionRemoved(FnSlotId(slot.0)),
        LiveEvalError::SlotNotFound { slot } => LivePatchError::UnknownSlot(FnSlotId(slot.0)),
        LiveEvalError::HeapLeak { live_objects } => {
            LivePatchError::HeapError(format!("Perceus heap leak ({live_objects} live object(s))"))
        }
        LiveEvalError::ArityMismatch { .. }
        | LiveEvalError::EvalLimitExceeded { .. }
        | LiveEvalError::CodegenFailed { .. }
        | LiveEvalError::RuntimeError { .. }
        | LiveEvalError::StaleHandle { .. } => LivePatchError::NativeExecution(err.to_string()),
    }
}

fn check_secret_slot_policy(
    cap: &LivePatchCap,
    name: &str,
    uses_secret: bool,
    tier: CodeTier,
) -> Result<(), LivePatchError> {
    if !uses_secret {
        return Ok(());
    }
    if cap.source_taint == InputTaint::Untrusted || !cap.allow_secret_access {
        return Err(LivePatchError::CapabilityDenied {
            reason: format!(
                "secret/@cryptosafe slot `{name}` requires clean secret-authorized LivePatchCap"
            ),
        });
    }
    if tier == CodeTier::InterpretedZir {
        return Err(LivePatchError::CapabilityDenied {
            reason: format!(
                "constant-time: #secret/@cryptosafe slot `{name}` forbids InterpretedZir tier"
            ),
        });
    }
    Ok(())
}

/// Converts a `live_patch::CodeTier` into a `live_eval::ExecutionTier`.
#[inline]
pub(crate) const fn to_eval_tier(tier: CodeTier) -> ExecutionTier {
    match tier {
        CodeTier::InterpretedZir => ExecutionTier::InterpretedZir,
        CodeTier::NativeCodePage => ExecutionTier::NativeCodePage,
    }
}

impl LiveCodeTable {
    /// Creates an empty [`LiveCodeTable`] backed by a real `live_eval::LiveCodeTable`
    /// configured with `config`.
    #[must_use]
    pub fn new_with_config(config: LiveTableConfig) -> Self {
        Self {
            next_slot_id: 0,
            current_epoch: 0,
            slots: BTreeMap::new(),
            by_name: BTreeMap::new(),
            pinned_epochs: BTreeMap::new(),
            retired_pages: Vec::new(),
            eval_table: EvalLiveCodeTable::new(config),
            patch_epoch_to_eval_epoch: BTreeMap::new(),
            eval_pins: BTreeMap::new(),
        }
    }

    /// Borrows the underlying executable W^X [`crate::live_eval::LiveCodeTable`] for
    /// read-only telemetry (`stats()`, `retired_code_pages()`, `is_page_resident()`).
    #[inline]
    #[must_use]
    pub const fn eval_table(&self) -> &EvalLiveCodeTable {
        &self.eval_table
    }

    /// Returns the real [`WxPageId`] currently installed for `slot`, if backed by a
    /// live sealed W^X `JitModule` page.
    #[must_use]
    pub fn slot_wx_page_id(&self, slot: FnSlotId) -> Option<WxPageId> {
        self.slots
            .get(&slot)
            .filter(|s| !s.tombstoned)
            .and_then(|s| s.code_page.as_ref())
            .and_then(WxCodePage::wx_page_id)
    }

    /// Returns `true` iff `page_id` is still mapped in the underlying W^X table.
    #[inline]
    #[must_use]
    pub fn is_wx_page_resident(&self, page_id: WxPageId) -> bool {
        self.eval_table.is_page_resident(page_id)
    }

    /// Returns the number of real superseded W^X `JitModule` pages awaiting epoch drain.
    #[inline]
    #[must_use]
    pub const fn eval_retired_code_pages(&self) -> usize {
        self.eval_table.retired_code_pages()
    }

    /// Returns the cumulative count of real W^X `JitModule` pages reclaimed and dropped.
    #[inline]
    #[must_use]
    pub const fn eval_reclaimed_code_pages(&self) -> u64 {
        self.eval_table.reclaimed_code_pages()
    }

    /// Borrows the verified ZIR artifact backing a live executable `slot`.
    #[must_use]
    pub fn slot_artifact(&self, slot: FnSlotId) -> Option<&VerifiedZirArtifact> {
        let entry = self.slots.get(&slot).filter(|s| !s.tombstoned)?;
        let eval_slot = entry.eval_slot?;
        self.eval_table.slot_artifact(eval_slot)
    }

    /// Compiles and installs a real verified ZIR function into `self.eval_table`
    /// (`compile_zir_to_native` / `LiveCodeTable::live_add_fn`) and binds it to a
    /// new logical [`FnSlotId`].
    pub fn live_add_verified_fn(
        &mut self,
        cap: &LivePatchCap,
        spec: FnPatchSpec,
        artifact: VerifiedZirArtifact,
    ) -> Result<FnSlotId, LivePatchError> {
        self.live_add_verified_fn_with_undo(cap, spec, artifact, None)
    }

    pub(crate) fn live_add_verified_fn_with_undo(
        &mut self,
        cap: &LivePatchCap,
        spec: FnPatchSpec,
        artifact: VerifiedZirArtifact,
        mut undo: Option<&mut PatchUndo>,
    ) -> Result<FnSlotId, LivePatchError> {
        verify_patch_authority(cap, &spec)?;
        if self.by_name.contains_key(&spec.name) {
            return Err(LivePatchError::DuplicateSlot { name: spec.name });
        }
        let uses_secret = artifact.uses_secret_or_cryptosafe();
        check_secret_slot_policy(cap, &spec.name, uses_secret, spec.tier)?;
        let slot = FnSlotId(self.next_slot_id);
        let next_patch_epoch = Epoch(self.current_epoch + 1);
        let (eval_slot, eval_epoch, code_page) =
            self.install_new_eval_slot(cap, slot, next_patch_epoch, &spec, artifact)?;
        if let Some(u) = undo.as_deref_mut() {
            u.eval_ops.push(EvalUndoOp::AddedSlot { eval_slot });
            u.added_epoch_mappings.push(next_patch_epoch);
            u.record_added_slot(slot, spec.name.clone());
        }
        self.next_slot_id += 1;
        self.current_epoch = next_patch_epoch.0;
        self.patch_epoch_to_eval_epoch
            .insert(next_patch_epoch, eval_epoch);
        for &callee in &spec.callees {
            if self.slots.contains_key(&callee) {
                if let Some(u) = undo.as_deref_mut() {
                    u.record_slot(self, callee);
                }
                if let Some(target) = self.slots.get_mut(&callee) {
                    target.callers.insert(slot);
                }
            }
        }
        let entry = LiveFnSlot {
            slot,
            name: spec.name.clone(),
            version: 1,
            sig_hash: spec.sig_hash,
            alpha_hash: spec.alpha_hash,
            tier: spec.tier,
            zir_digest: spec.verified_zir_digest,
            code_page,
            epoch: next_patch_epoch,
            tombstoned: false,
            required_caps: spec.required_caps,
            reads_external: spec.reads_external,
            writes_external: spec.writes_external,
            callees: spec.callees,
            callers: BTreeSet::new(),
            dependent_specializations: BTreeSet::new(),
            dependent_retained_ports: BTreeSet::new(),
            eval_slot: Some(eval_slot),
            uses_secret_or_cryptosafe: uses_secret,
        };
        self.by_name.insert(spec.name, slot);
        self.slots.insert(slot, entry);
        Ok(slot)
    }

    fn install_new_eval_slot(
        &mut self,
        cap: &LivePatchCap,
        slot: FnSlotId,
        patch_epoch: Epoch,
        spec: &FnPatchSpec,
        artifact: VerifiedZirArtifact,
    ) -> Result<(EvalFnSlotId, u64, Option<WxCodePage>), LivePatchError> {
        let eval_cap = cap.to_eval_patch_cap();
        match spec.tier {
            CodeTier::NativeCodePage => {
                let handle = match compile_zir_to_native(&eval_cap, &artifact, &mut self.eval_table)
                {
                    Ok(h) => h,
                    Err(e) => return Err(map_eval_err(&spec.name, e)),
                };
                let page =
                    WxCodePage::from_live_handle(slot, 1, patch_epoch, handle, spec.code_bytes);
                Ok((handle.slot(), handle.epoch(), Some(page)))
            }
            CodeTier::InterpretedZir => {
                let es = match self.eval_table.live_add_fn(
                    &eval_cap,
                    artifact,
                    ExecutionTier::InterpretedZir,
                ) {
                    Ok(s) => s,
                    Err(e) => return Err(map_eval_err(&spec.name, e)),
                };
                Ok((es, self.eval_table.stats().current_epoch, None))
            }
        }
    }

    /// Compiles a single named Zed function from `src` under `mode` (`Legacy` or `DotAssign`)
    /// straight into a real sealed W^X native page in `self.eval_table`.
    pub fn live_add_source_fn(
        &mut self,
        cap: &LivePatchCap,
        src: &str,
        entry_name: &str,
        mode: SyntaxMode,
    ) -> Result<FnSlotId, LivePatchError> {
        let eval_cap = cap.to_eval_patch_cap();
        let artifact =
            compile_verified_artifact_with_mode(eval_cap.eval_cap(), src, Some(entry_name), mode)
                .map_err(|e| map_eval_err(entry_name, e))?;
        let required_caps = port_caps_from_names(artifact.used_ports())?;
        let (reads_external, writes_external) =
            super::zir_extract::classify_module_port_effects(artifact.module());
        let spec = FnPatchSpec {
            name: artifact.entry_name().to_owned(),
            sig_hash: artifact.sig_hash(),
            alpha_hash: artifact.alpha_hash(),
            verified_zir_digest: artifact.alpha_hash(),
            tier: CodeTier::NativeCodePage,
            required_caps,
            reads_external,
            writes_external,
            code_bytes: artifact.module().nodes.len() * 16 + 64,
            callees: Vec::new(),
        };
        self.live_add_verified_fn(cap, spec, artifact)
    }

    /// Swaps `slot` onto a newly compiled W^X page inside `self.eval_table`, recording
    /// undo metadata for exact rollback and moving the superseded page to epoch retirement.
    pub(crate) fn swap_slot_with_artifact(
        &mut self,
        cap: &LivePatchCap,
        slot: FnSlotId,
        spec: &FnPatchSpec,
        artifact: VerifiedZirArtifact,
        plan: &mut ReactiveDiffPlan,
        mut undo: Option<&mut PatchUndo>,
    ) -> Result<Vec<FnSlotId>, LivePatchError> {
        let cur = self.resolve_callable(slot)?;
        let existing_eval_slot = cur.eval_slot;
        let uses_secret = artifact.uses_secret_or_cryptosafe() || cur.uses_secret_or_cryptosafe;
        check_secret_slot_policy(cap, &spec.name, uses_secret, spec.tier)?;
        if let Some(u) = undo.as_deref_mut() {
            u.record_slot(self, slot);
        }
        let (eval_slot, new_eval_epoch, maybe_handle) = self.replace_or_add_eval_slot(
            cap,
            existing_eval_slot,
            &spec.name,
            spec.tier,
            artifact,
            undo.as_deref_mut(),
        )?;
        self.set_slot_callees_with_undo(slot, spec.callees.clone(), undo.as_deref_mut());
        let retired_at = Epoch(self.current_epoch);
        self.current_epoch += 1;
        let epoch = Epoch(self.current_epoch);
        if let Some(u) = undo {
            u.added_epoch_mappings.push(epoch);
        }
        self.patch_epoch_to_eval_epoch.insert(epoch, new_eval_epoch);
        let Some(entry) = self.slots.get_mut(&slot) else {
            return Ok(Vec::new());
        };
        let next_ver = entry.version + 1;
        let next_page = maybe_handle
            .map(|h| WxCodePage::from_live_handle(slot, next_ver, epoch, h, spec.code_bytes));
        if let Some(old_page) = std::mem::replace(&mut entry.code_page, next_page) {
            self.retired_pages.push(RetiredPage {
                retired_at,
                _page: old_page,
            });
        }
        entry.version = next_ver;
        entry.sig_hash = spec.sig_hash;
        entry.alpha_hash = spec.alpha_hash;
        entry.tier = spec.tier;
        entry.zir_digest = spec.verified_zir_digest;
        entry.epoch = epoch;
        entry.required_caps = spec.required_caps.clone();
        entry.reads_external = spec.reads_external;
        entry.writes_external = spec.writes_external;
        entry.eval_slot = Some(eval_slot);
        entry.uses_secret_or_cryptosafe = uses_secret;
        plan.changed_slots.insert(slot);
        plan.invalidated_specializations
            .extend(entry.dependent_specializations.iter().copied());
        plan.invalidated_retained_ports
            .extend(entry.dependent_retained_ports.iter().copied());
        Ok(entry.callers.iter().copied().collect())
    }

    fn replace_or_add_eval_slot(
        &mut self,
        cap: &LivePatchCap,
        existing: Option<EvalFnSlotId>,
        name: &str,
        tier: CodeTier,
        artifact: VerifiedZirArtifact,
        undo: Option<&mut PatchUndo>,
    ) -> Result<(EvalFnSlotId, u64, Option<LiveFnHandle>), LivePatchError> {
        let eval_cap = cap.to_eval_patch_cap();
        let target_tier = to_eval_tier(tier);
        let prev_table_epoch = self.eval_table.stats().current_epoch;
        if let Some(es) = existing {
            let prev_slot_epoch = self
                .eval_table
                .slot_snapshot(es)
                .map_or(prev_table_epoch, |s| s.epoch);
            if let Err(e) =
                self.eval_table
                    .live_replace_fn(&eval_cap, es, artifact, Some(target_tier))
            {
                return Err(map_eval_err(name, e));
            }
            if let Some(u) = undo {
                u.eval_ops.push(EvalUndoOp::ReplacedSlot {
                    eval_slot: es,
                    prev_table_epoch,
                    prev_slot_epoch,
                });
            }
            let handle = self.eval_table.live_handle_for_slot(es);
            return Ok((es, self.eval_table.stats().current_epoch, handle));
        }
        let es = match self
            .eval_table
            .live_add_fn(&eval_cap, artifact, target_tier)
        {
            Ok(s) => s,
            Err(e) => return Err(map_eval_err(name, e)),
        };
        if let Some(u) = undo {
            u.eval_ops.push(EvalUndoOp::AddedSlot { eval_slot: es });
        }
        let handle = self.eval_table.live_handle_for_slot(es);
        Ok((es, self.eval_table.stats().current_epoch, handle))
    }

    pub(crate) fn live_remove_eval_slot_with_undo(
        &mut self,
        cap: &LivePatchCap,
        eval_slot: EvalFnSlotId,
        undo: Option<&mut PatchUndo>,
    ) -> Result<(), LivePatchError> {
        let eval_cap = cap.to_eval_patch_cap();
        let prev_table_epoch = self.eval_table.stats().current_epoch;
        let prev_slot_epoch = self
            .eval_table
            .slot_snapshot(eval_slot)
            .map_or(prev_table_epoch, |s| s.epoch);
        let had_page = self.eval_table.slot_page_id(eval_slot).is_some();
        self.eval_table
            .live_remove_fn(&eval_cap, eval_slot)
            .map_err(|e| map_eval_err("remove_slot", e))?;
        if let Some(u) = undo {
            u.eval_ops.push(EvalUndoOp::RemovedSlot {
                eval_slot,
                prev_table_epoch,
                prev_slot_epoch,
                had_page,
            });
        }
        Ok(())
    }
}

pub(super) fn port_caps_from_names<'a>(
    ports: impl IntoIterator<Item = &'a String>,
) -> Result<zed_rt::PortCaps, LivePatchError> {
    let mut required_caps = zed_rt::PortCaps::deny_all();
    for port in ports {
        match port.as_str() {
            "stdin" => required_caps.stdin = true,
            "stdout" => required_caps.stdout = true,
            "stderr" => required_caps.stderr = true,
            "clock" => required_caps.clock = true,
            "log" => required_caps.log = true,
            other => {
                return Err(LivePatchError::CapabilityDenied {
                    reason: format!("unmapped port `{other}`"),
                });
            }
        }
    }
    Ok(required_caps)
}
