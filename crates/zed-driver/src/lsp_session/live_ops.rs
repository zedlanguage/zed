//! Live W^X hot-patching and dirty-cone propagation helpers for [`super::LspWorkspaceSession`].

#![forbid(unsafe_code)]

use std::collections::{BTreeSet, VecDeque};

use zed_kernel::Value;

use crate::live_eval::{ExecutionTier, compile_source_to_zir_named};

use super::LspWorkspaceSession;
use super::types::{LiveFunctionPatchReport, LspSessionError};
use super::unit_image::{PatchableUnitImage, UnitPatchResult};

pub(super) enum SlotImageUpdate {
    /// All atoms kept identical `(name, alpha_hash, size, relocs)` (e.g. comment/whitespace edit);
    /// out-of-hash `(line, col)` metadata was refreshed in place while preserving atom epochs and
    /// `hot_patch_count`.
    Unchanged,
    /// Exactly one atom changed and was hot-patched in place inside `old_img`.
    Patched(UnitPatchResult),
    /// Structural/multi-atom/error change requiring full replacement with `new_image`.
    ReplaceImage,
}

impl LspWorkspaceSession {
    /// Hot-patches a single function `fn_name` from open unit `uri` through BOTH
    /// `LivePatchEngine` (reactive 3-checkpoint diff + QSBR reclamation) AND the
    /// executable W^X `LiveCodeTable` (`lld_invocations == 0`).
    pub fn live_patch_function(
        &mut self,
        uri: &str,
        fn_name: &str,
    ) -> Result<LiveFunctionPatchReport, LspSessionError> {
        let Some(patch_cap) = self.config.live_patch_cap.clone() else {
            return Err(LspSessionError::CapabilityDenied {
                reason: "LivePatchCap not granted on LSP session".to_owned(),
            });
        };
        let Some(eval_cap) = self.config.live_eval_cap.clone() else {
            return Err(LspSessionError::CapabilityDenied {
                reason: "executable W^X LivePatchCap not granted on LSP session".to_owned(),
            });
        };
        let Some(&idx) = self.by_uri.get(uri) else {
            return Err(LspSessionError::UnknownUri {
                uri: uri.to_owned(),
            });
        };
        let source = self.units[idx].source.clone();

        let diff_plan = self
            .live_engine
            .apply_zed_source_edit(&patch_cap, uri, &source)?;
        let _ = self.live_engine.code.drain_retired_pages();

        let artifact = compile_source_to_zir_named(eval_cap.eval_cap(), &source, fn_name)?;
        let alpha = artifact.alpha_hash();
        let (exec_slot, exec_version) = if let Some(&existing) = self.exec_slots.get(fn_name) {
            let ver = self.exec_table.live_replace_fn(
                &eval_cap,
                existing,
                artifact,
                Some(ExecutionTier::NativeCodePage),
            )?;
            (existing, ver)
        } else {
            let slot =
                self.exec_table
                    .live_add_fn(&eval_cap, artifact, ExecutionTier::NativeCodePage)?;
            self.exec_slots.insert(fn_name.to_owned(), slot);
            (slot, 1)
        };
        let reclaimed_code_pages = self.exec_table.drain_epochs();
        let snap = self.exec_table.slot_snapshot(exec_slot)?;
        let unit_patch = self.units[idx].unit_image.as_mut().and_then(|img| {
            let sz = img
                .atom_index_by_name(fn_name)
                .map_or(64, |i| img.atoms[i].size);
            img.hot_patch_atom(self.host, fn_name, sz, alpha, None).ok()
        });

        Ok(LiveFunctionPatchReport {
            uri: uri.to_owned(),
            fn_name: fn_name.to_owned(),
            checkpoint: diff_plan.checkpoint,
            recompiled_count: diff_plan.changed_slots.len(),
            exec_version,
            exec_tier: snap.tier,
            reclaimed_code_pages,
            retired_code_pages: self.exec_table.retired_code_pages(),
            lld_invocations: 0,
            unit_patch,
        })
    }

    /// Invokes a live W^X hot-patched function natively (`O(1)` lookup, `live_objects() == 0`).
    pub fn invoke_live_function(
        &mut self,
        fn_name: &str,
        args: &[Value],
    ) -> Result<Value, LspSessionError> {
        let Some(&slot) = self.exec_slots.get(fn_name) else {
            return Err(LspSessionError::UnknownLiveFunction {
                name: fn_name.to_owned(),
            });
        };
        Ok(self.exec_table.live_invoke(slot, args)?)
    }

    pub(super) fn try_hot_patch_slot_image(
        &mut self,
        idx: usize,
        new_image: &Option<PatchableUnitImage>,
    ) -> SlotImageUpdate {
        let (Some(old_img), Some(next_img)) =
            (self.units[idx].unit_image.as_mut(), new_image.as_ref())
        else {
            return SlotImageUpdate::ReplaceImage;
        };
        if old_img.atoms.len() != next_img.atoms.len() {
            return SlotImageUpdate::ReplaceImage;
        }
        let mut changed_idx: Option<usize> = None;
        for (i, (a, b)) in old_img.atoms.iter().zip(next_img.atoms.iter()).enumerate() {
            if a.name != b.name {
                return SlotImageUpdate::ReplaceImage;
            }
            if a.alpha_hash != b.alpha_hash || a.size != b.size || a.relocs != b.relocs {
                if changed_idx.is_some() {
                    return SlotImageUpdate::ReplaceImage;
                }
                changed_idx = Some(i);
            }
        }
        for (a, b) in old_img.atoms.iter_mut().zip(next_img.atoms.iter()) {
            a.line = b.line;
            a.col = b.col;
        }
        let Some(ci) = changed_idx else {
            return SlotImageUpdate::Unchanged;
        };
        let target = &next_img.atoms[ci];
        match old_img.hot_patch_atom(
            self.host,
            &target.name,
            target.size,
            target.alpha_hash,
            Some(target.relocs.clone()),
        ) {
            Ok(res) => SlotImageUpdate::Patched(res),
            Err(_) => SlotImageUpdate::ReplaceImage,
        }
    }

    pub(super) fn propagate_dirty_cone(
        &mut self,
        root_idx: usize,
    ) -> Result<Vec<String>, LspSessionError> {
        let mut queue = VecDeque::new();
        let mut visited = BTreeSet::new();
        visited.insert(root_idx);
        for &dep in &self.units[root_idx].rev_deps {
            if visited.insert(dep) {
                queue.push_back(dep);
            }
        }
        let mut recompiled_uris = Vec::new();
        while let Some(uidx) = queue.pop_front() {
            if self.units[uidx].closed {
                continue;
            }
            let uri = self.units[uidx].uri.clone();
            let src = self.units[uidx].source.clone();
            let old_iface = self.units[uidx].interface_fingerprint.clone();
            let (compiled, decls, new_iface, span_index, cross_def_uris, unit_image) =
                self.compile_unit_state(&uri, &src)?;
            let slot = &mut self.units[uidx];
            slot.compiled = compiled;
            slot.decls = decls;
            slot.interface_fingerprint = new_iface.clone();
            slot.span_index = span_index;
            slot.cross_def_uris = cross_def_uris;
            slot.unit_image = unit_image;
            slot.version = slot.version.saturating_add(1);
            slot.watch_cache.clear();
            recompiled_uris.push(uri);
            if new_iface != old_iface {
                for &next_dep in &self.units[uidx].rev_deps {
                    if visited.insert(next_dep) {
                        queue.push_back(next_dep);
                    }
                }
            }
        }
        Ok(recompiled_uris)
    }
}
