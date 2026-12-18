//! Arena-owned `O(N)` shared-`JitModule` batch registration for [`super::LiveCodeTable`]
//! (zero `Arc`/`Rc`; deterministic manual refcount in `LiveCodeTable::shared_units`).

#![forbid(unsafe_code)]

use zed_hash::Digest;
use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext};
use zed_zir::{FuncId, NodeId, ZirType};

use crate::live_eval::cap::{ExecutionTier, FnSlotId, LivePatchCap, WxPageId};
use crate::live_eval::interp_topo::compute_module_topo_orders;
use crate::live_eval::types::{LiveEvalError, VerifiedZirArtifact, runtime_err};
use crate::live_eval::verify::reverify_artifact_for_cap;
use crate::live_eval::wx_page::{LiveFnHandle, WxCodePage, extract_param_types};

use super::promote::{min_stage_limits, resolve_effective_tier, revoked_grant_err};
use super::{LiveCodeTable, LiveFnSlot};

/// One shared verified unit & compiled W^X page owned by [`LiveCodeTable`]'s arena.
pub(super) struct SharedUnitEntry {
    pub(super) artifact: Box<VerifiedZirArtifact>,
    pub(super) topo: Vec<Vec<NodeId>>,
    pub(super) code_page: Option<Box<WxCodePage>>,
    pub(super) live_refs: usize,
}

/// Lightweight `O(1)` per-slot binding into [`LiveCodeTable::shared_units`].
#[derive(Clone)]
pub(super) struct SharedSlotBinding {
    pub(super) unit_idx: usize,
    pub(super) page_id: Option<WxPageId>,
    pub(super) entry_func: FuncId,
    pub(super) param_count: usize,
    pub(super) param_types: Vec<ZirType>,
}

/// Per-function registration descriptor for [`LiveCodeTable::live_add_shared_unit`].
#[derive(Clone, Copy, Debug)]
pub(crate) struct SharedUnitRegSpec {
    pub(crate) func_id: FuncId,
    pub(crate) sig_hash: Digest,
    pub(crate) tier: ExecutionTier,
}

impl LiveCodeTable {
    /// Registers all `specs` from a single verified unit in `O(N)` total time:
    /// verifies invariants, computes topological order, and compiles Cranelift
    /// W^X machine code **once**, then installs `N` lightweight `O(1)` slots.
    pub(crate) fn live_add_shared_unit(
        &mut self,
        cap: &LivePatchCap,
        first_artifact: VerifiedZirArtifact,
        specs: &[SharedUnitRegSpec],
    ) -> Result<Vec<(FnSlotId, Option<LiveFnHandle>)>, LiveEvalError> {
        self.check_cap_not_revoked(cap)?;
        cap.validate_table_mutation()?;
        if specs.is_empty() {
            return Ok(Vec::new());
        }
        reverify_artifact_for_cap(cap.eval_cap(), &first_artifact)?;
        let mut resolved_tiers = Vec::with_capacity(specs.len());
        let mut needs_native = false;
        for spec in specs {
            let eff = resolve_effective_tier(&first_artifact, spec.tier, cap)?;
            if eff == ExecutionTier::NativeCodePage {
                needs_native = true;
            }
            resolved_tiers.push(eff);
        }
        let epoch = self.current_epoch;
        let shared_page = if needs_native {
            Some(self.compile_native_page(&first_artifact, epoch)?.1)
        } else {
            None
        };
        let topo = compute_module_topo_orders(&first_artifact.module);
        let alpha_hash = first_artifact.alpha_hash;
        let limits = min_stage_limits(self.config.eval_limits, cap.eval_cap().max_limits);
        let unit_idx = self.shared_units.len();
        self.shared_units.push(SharedUnitEntry {
            artifact: Box::new(first_artifact),
            topo,
            code_page: shared_page,
            live_refs: specs.len(),
        });
        self.push_shared_slots(
            unit_idx,
            cap,
            specs,
            &resolved_tiers,
            alpha_hash,
            limits,
            epoch,
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "internal helper separating shared-unit compile from O(1) per-slot installation"
    )]
    fn push_shared_slots(
        &mut self,
        unit_idx: usize,
        cap: &LivePatchCap,
        specs: &[SharedUnitRegSpec],
        tiers: &[ExecutionTier],
        alpha_hash: Digest,
        limits: zed_stage::StageLimits,
        epoch: u64,
    ) -> Result<Vec<(FnSlotId, Option<LiveFnHandle>)>, LiveEvalError> {
        let mut out = Vec::with_capacity(specs.len());
        for (spec, &eff_tier) in specs.iter().zip(tiers.iter()) {
            let slot_idx = u32::try_from(self.slots.len()).map_err(runtime_err)?;
            let slot_id = FnSlotId(slot_idx);
            let param_types =
                extract_param_types(&self.shared_units[unit_idx].artifact, spec.func_id);
            let param_count = param_types.len();
            let (page_id, handle) = if eff_tier == ExecutionTier::NativeCodePage {
                let pid = self.alloc_page_id();
                self.resident_pages.insert(pid);
                let h = LiveFnHandle {
                    slot: slot_id,
                    version: 1,
                    page_id: pid,
                    sig_hash: spec.sig_hash,
                    alpha_hash,
                    tier: ExecutionTier::NativeCodePage,
                    epoch,
                };
                (Some(pid), Some(h))
            } else {
                (None, None)
            };
            self.slots.push(LiveFnSlot {
                version: 1,
                sig_hash: spec.sig_hash,
                alpha_hash,
                tier: eff_tier,
                zir_handle: None,
                topo: Vec::new(),
                shared: Some(SharedSlotBinding {
                    unit_idx,
                    page_id,
                    entry_func: spec.func_id,
                    param_count,
                    param_types,
                }),
                limits,
                code_page: None,
                epoch,
                invocations: 0,
                jit_threshold: self.config.effective_jit_threshold(),
                allow_native_promotion: cap.allow_native_codegen,
                patch_grant_id: cap.grant_id,
                eval_grant_id: cap.eval_cap.grant_id,
                revoked_by_grant: None,
                removed: false,
            });
            out.push((slot_id, handle));
        }
        Ok(out)
    }

    pub(super) fn slot_artifact_ref<'a>(
        &'a self,
        entry: &'a LiveFnSlot,
    ) -> Option<&'a VerifiedZirArtifact> {
        if let Some(z) = entry.zir_handle.as_deref() {
            return Some(z);
        }
        entry
            .shared
            .as_ref()
            .and_then(|b| self.shared_units.get(b.unit_idx))
            .map(|u| u.artifact.as_ref())
    }

    pub(super) fn slot_page_id_of(entry: &LiveFnSlot) -> Option<WxPageId> {
        if let Some(p) = entry.code_page.as_ref() {
            return Some(p.page_id());
        }
        entry.shared.as_ref().and_then(|b| b.page_id)
    }

    pub(super) fn release_shared_ref(&mut self, unit_idx: usize) {
        if let Some(unit) = self.shared_units.get_mut(unit_idx) {
            unit.live_refs = unit.live_refs.saturating_sub(1);
            if unit.live_refs == 0
                && let Some(page) = unit.code_page.take()
            {
                self.resident_pages.remove(&page.page_id());
                drop(page);
            }
        }
    }

    fn resolve_native_slot(
        &self,
        slot: FnSlotId,
    ) -> Result<(&WxCodePage, Option<&SharedSlotBinding>), LiveEvalError> {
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
        if let Some(page) = entry.code_page.as_deref() {
            return Ok((page, None));
        }
        if let Some(b) = &entry.shared
            && b.page_id.is_some()
            && let Some(page) = self
                .shared_units
                .get(b.unit_idx)
                .and_then(|u| u.code_page.as_deref())
        {
            return Ok((page, Some(b)));
        }
        Err(runtime_err(format!(
            "{slot} is not compiled to NativeCodePage"
        )))
    }

    pub(super) fn invoke_slot_native_values(
        &self,
        slot: FnSlotId,
        args: &[Value],
    ) -> Result<Value, LiveEvalError> {
        let (page, binding) = self.resolve_native_slot(slot)?;
        match binding {
            Some(b) => page.invoke_values_entry(b.entry_func, b.param_count, &b.param_types, args),
            None => page.invoke_values(args),
        }
    }

    pub(super) fn invoke_slot_native_i64(
        &self,
        slot: FnSlotId,
        rt: &mut RtContext,
        arg: &OwnedWord,
    ) -> Result<i64, LiveEvalError> {
        let (page, binding) = self.resolve_native_slot(slot)?;
        match binding {
            Some(b) => page.invoke_i64_zero_alloc_entry(b.entry_func, b.param_count, rt, arg),
            None => page.invoke_i64_zero_alloc(rt, arg),
        }
    }

    pub(super) fn invoke_slot_native_owned(
        &self,
        slot: FnSlotId,
        rt: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, LiveEvalError> {
        let (page, binding) = self.resolve_native_slot(slot)?;
        match binding {
            Some(b) => page.invoke_owned_words_entry(b.entry_func, b.param_count, rt, args),
            None => page.invoke_owned_words(rt, args),
        }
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
        self.invoke_slot_native_i64(slot, rt, arg)
    }
}
