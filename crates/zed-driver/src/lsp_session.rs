//! Incremental `CompileDag` workspace LSP server session (`R9-01a/lsp-core` &
//! `R9-00b/reactive-live-patch`) with Patchable `UnitImage`s, Prelinked-Host
//! Fast Dev Link (zero LLD on single-function edits), compiler-backed hover /
//! go-to-definition / semantic tokens / inlay facts / pure watch probes (`//> expr`),
//! and live single-function `LivePatchEngine` + W^X `LiveCodeTable` hot-patching.

#![forbid(unsafe_code)]

pub mod completion;
mod completion_dot;
mod cross_file;
pub mod features;
mod live_ops;
mod member_spans;
mod span_lookup;
pub mod tokens;
pub mod types;
pub mod unit_image;
pub mod watch;

use std::collections::{BTreeMap, BTreeSet};

use zed_hash::{Digest, FastHashMap};

use crate::agent_handles::{DeclEntry, extract_decl_entries, module_interface_fingerprint};
use crate::agent_json::hash_source;
use crate::live_eval::{
    FnSlotId as ExecSlotId, LiveCodeTable as ExecCodeTable, LivePatchCap as ExecPatchCap,
};
use crate::live_patch::{LivePatchCap, LivePatchEngine};
use crate::pipeline::{CompileConfig, CompiledUnit, compile_source_with_mode};

pub use completion::{CompletionItemKind, LspCompletionItem};
pub use features::{
    InlayFact, InlayFactKind, LspHoverInfo, LspLocation, SpanFactEntry, SpanLookupIndex,
};
pub use tokens::{SEMANTIC_TOKEN_TYPES, SemanticTokenEntry};
pub use types::{
    EditCutoffKind, HOST_RT_MANIFEST, LiveFunctionPatchReport, LspEditReport, LspLiveStatus,
    LspSessionConfig, LspSessionError, PrelinkedHostImage, UnitImageError,
};
pub use unit_image::{
    AtomKind, FastDevLinkResult, PatchableUnitImage, RelocKind, RelocTarget, UnitAtom,
    UnitPatchResult, UnitReloc,
};
pub use watch::{WatchProbeResult, WatchProbeStatus};

struct WorkspaceUnitSlot {
    uri: String,
    source: String,
    source_hash: Digest,
    interface_fingerprint: String,
    version: u64,
    compiled: CompiledUnit,
    decls: Vec<DeclEntry>,
    span_index: SpanLookupIndex,
    cross_def_uris: FastHashMap<(u32, u32), String>,
    unit_image: Option<PatchableUnitImage>,
    deps: BTreeSet<usize>,
    rev_deps: BTreeSet<usize>,
    watch_cache: BTreeMap<Digest, WatchProbeStatus>,
    closed: bool,
}

type CompiledUnitBundle = (
    CompiledUnit,
    Vec<DeclEntry>,
    String,
    SpanLookupIndex,
    FastHashMap<(u32, u32), String>,
    Option<PatchableUnitImage>,
);

/// Incremental `CompileDag` workspace LSP server session (`#![forbid(unsafe_code)]`).
pub struct LspWorkspaceSession {
    config: LspSessionConfig,
    host: PrelinkedHostImage,
    units: Vec<WorkspaceUnitSlot>,
    by_uri: FastHashMap<String, usize>,
    live_engine: LivePatchEngine,
    exec_table: ExecCodeTable,
    exec_slots: FastHashMap<String, ExecSlotId>,
    epoch: u64,
    total_lld_invocations: usize,
}

impl LspWorkspaceSession {
    /// Creates a new incremental workspace LSP session.
    #[must_use]
    pub fn new(config: LspSessionConfig) -> Self {
        let exec_table = ExecCodeTable::new(config.live_table_config);
        Self {
            config,
            host: PrelinkedHostImage::default(),
            units: Vec::new(),
            by_uri: FastHashMap::default(),
            live_engine: LivePatchEngine::new(),
            exec_table,
            exec_slots: FastHashMap::default(),
            epoch: 0,
            total_lld_invocations: 0,
        }
    }

    /// Grants live-patching and executable W^X hot-swap capabilities to this session.
    pub fn enable_live_patch(&mut self, patch_cap: LivePatchCap, eval_cap: ExecPatchCap) {
        self.config.live_patch_cap = Some(patch_cap);
        self.config.live_eval_cap = Some(eval_cap);
    }

    /// Borrows the prelinked host base image (`compiler_sym_count == 0`).
    #[must_use]
    pub const fn host_image(&self) -> PrelinkedHostImage {
        self.host
    }

    /// Borrows the live-patch engine for direct inspection.
    #[must_use]
    pub const fn live_engine(&self) -> &LivePatchEngine {
        &self.live_engine
    }

    /// Returns the number of currently open workspace units.
    #[must_use]
    pub fn open_unit_count(&self) -> usize {
        self.by_uri.len()
    }

    /// Borrows the latest in-memory source text of an open workspace unit.
    #[must_use]
    pub fn unit_source(&self, uri: &str) -> Option<&str> {
        self.by_uri.get(uri).map(|&i| self.units[i].source.as_str())
    }

    /// Rebuilds the cross-file overlay span index of `uri` using current open unit buffers.
    pub fn refresh_unit_overlay(&mut self, uri: &str) -> bool {
        let Some(&idx) = self.by_uri.get(uri) else {
            return false;
        };
        let src = self.units[idx].source.clone();
        let Some((entries, cross_def_uris)) = cross_file::build_workspace_overlay_spans(
            uri,
            &src,
            &self.units,
            self.config.syntax_mode,
            self.config.middle_end,
        ) else {
            return false;
        };
        self.units[idx].span_index = SpanLookupIndex::build(entries);
        self.units[idx].cross_def_uris = cross_def_uris;
        true
    }

    /// Opens (or replaces) a workspace unit `uri` with explicit upstream `deps` URIs.
    pub fn open_unit(
        &mut self,
        uri: &str,
        source: &str,
        deps: &[&str],
    ) -> Result<LspEditReport, LspSessionError> {
        if self.by_uri.contains_key(uri) {
            return self.apply_unit_edit(uri, source);
        }
        let slot_idx = self.units.len();
        let (compiled, decls, iface, span_index, cross_def_uris, unit_image) =
            self.compile_unit_state(uri, source)?;
        let error_count = compiled.diagnostics.error_count();
        let warning_count = compiled.diagnostics.warning_count();
        let mut dep_ids = BTreeSet::new();
        for &dep_uri in deps {
            if let Some(&dep_idx) = self.by_uri.get(dep_uri) {
                dep_ids.insert(dep_idx);
                self.units[dep_idx].rev_deps.insert(slot_idx);
            }
        }
        self.epoch = self.epoch.saturating_add(1);
        self.units.push(WorkspaceUnitSlot {
            uri: uri.to_owned(),
            source: source.to_owned(),
            source_hash: hash_source(source),
            interface_fingerprint: iface.clone(),
            version: 1,
            compiled,
            decls,
            span_index,
            cross_def_uris,
            unit_image,
            deps: dep_ids,
            rev_deps: BTreeSet::new(),
            watch_cache: BTreeMap::new(),
            closed: false,
        });
        self.by_uri.insert(uri.to_owned(), slot_idx);
        Ok(LspEditReport {
            uri: uri.to_owned(),
            epoch: self.epoch,
            cutoff: EditCutoffKind::InitialOpen,
            units_recompiled: 1,
            downstream_recompiled: Vec::new(),
            error_count,
            warning_count,
            unit_patch: None,
            lld_invocations: 0,
            interface_fingerprint: iface,
        })
    }

    /// Applies an incremental edit to `uri` with BLAKE3 source & interface early cutoff
    /// and `O(c log c)` reverse-dependency dirty-cone propagation (`O(1)` in workspace
    /// size `N` for unrelated-unit edits, `0` LLD invocations).
    pub fn apply_unit_edit(
        &mut self,
        uri: &str,
        new_source: &str,
    ) -> Result<LspEditReport, LspSessionError> {
        let Some(&idx) = self.by_uri.get(uri) else {
            return self.open_unit(uri, new_source, &[]);
        };
        let new_hash = hash_source(new_source);
        if new_hash == self.units[idx].source_hash {
            let slot = &self.units[idx];
            return Ok(LspEditReport {
                uri: uri.to_owned(),
                epoch: self.epoch,
                cutoff: EditCutoffKind::SourceIdentical,
                units_recompiled: 0,
                downstream_recompiled: Vec::new(),
                error_count: slot.compiled.diagnostics.error_count(),
                warning_count: slot.compiled.diagnostics.warning_count(),
                unit_patch: None,
                lld_invocations: 0,
                interface_fingerprint: slot.interface_fingerprint.clone(),
            });
        }

        let (compiled, decls, new_iface, span_index, cross_def_uris, new_image) =
            self.compile_unit_state(uri, new_source)?;
        let error_count = compiled.diagnostics.error_count();
        let warning_count = compiled.diagnostics.warning_count();
        let old_iface = self.units[idx].interface_fingerprint.clone();
        let (unit_patch, replace_image) = match self.try_hot_patch_slot_image(idx, &new_image) {
            live_ops::SlotImageUpdate::Unchanged => (None, false),
            live_ops::SlotImageUpdate::Patched(res) => (Some(res), false),
            live_ops::SlotImageUpdate::ReplaceImage => (None, true),
        };

        self.epoch = self.epoch.saturating_add(1);
        let slot = &mut self.units[idx];
        slot.source.clear();
        slot.source.push_str(new_source);
        slot.source_hash = new_hash;
        slot.interface_fingerprint = new_iface.clone();
        slot.version = slot.version.saturating_add(1);
        slot.compiled = compiled;
        slot.decls = decls;
        slot.span_index = span_index;
        slot.cross_def_uris = cross_def_uris;
        if replace_image {
            slot.unit_image = new_image;
        }
        slot.watch_cache.clear();

        if new_iface == old_iface {
            return Ok(LspEditReport {
                uri: uri.to_owned(),
                epoch: self.epoch,
                cutoff: EditCutoffKind::InterfaceEarlyCutoff,
                units_recompiled: 1,
                downstream_recompiled: Vec::new(),
                error_count,
                warning_count,
                unit_patch,
                lld_invocations: 0,
                interface_fingerprint: new_iface,
            });
        }

        let downstream_recompiled = self.propagate_dirty_cone(idx)?;
        Ok(LspEditReport {
            uri: uri.to_owned(),
            epoch: self.epoch,
            cutoff: EditCutoffKind::DirtyConePropagated,
            units_recompiled: 1 + downstream_recompiled.len(),
            downstream_recompiled,
            error_count,
            warning_count,
            unit_patch,
            lld_invocations: 0,
            interface_fingerprint: new_iface,
        })
    }

    /// Links `uri`'s [`PatchableUnitImage`] against [`PrelinkedHostImage`] with `0` LLD calls.
    pub fn fast_dev_link_unit(&self, uri: &str) -> Result<FastDevLinkResult, LspSessionError> {
        let Some(&idx) = self.by_uri.get(uri) else {
            return Err(LspSessionError::UnknownUri {
                uri: uri.to_owned(),
            });
        };
        let Some(img) = self.units[idx].unit_image.as_ref() else {
            return Err(LspSessionError::UnitImage(UnitImageError::InvalidHostImage));
        };
        Ok(img.fast_dev_link(self.host)?)
    }

    /// `O(log M)` compiler-backed hover query at 0-based `(line, col)` in `uri`.
    #[must_use]
    pub fn hover(&self, uri: &str, line: usize, col: usize) -> Option<LspHoverInfo> {
        let &idx = self.by_uri.get(uri)?;
        let slot = &self.units[idx];
        let byte_off = features::line_col_to_byte_offset(&slot.source, line, col);
        let local = slot.span_index.lookup(byte_off);
        if cross_file::should_try_cross_file(local, &slot.source, byte_off)
            && let Some(info) = cross_file::resolve_cross_file_hover(
                &self.units,
                idx,
                line,
                col,
                byte_off,
                &self.live_engine,
            )
        {
            return Some(info);
        }
        let entry = local?;
        Some(features::build_hover_info(
            entry,
            &self.live_engine,
            &slot.decls,
        ))
    }

    /// `O(log M)` compiler-backed go-to-definition query at 0-based `(line, col)` in `uri`.
    #[must_use]
    pub fn goto_definition(&self, uri: &str, line: usize, col: usize) -> Option<LspLocation> {
        let &idx = self.by_uri.get(uri)?;
        let slot = &self.units[idx];
        let byte_off = features::line_col_to_byte_offset(&slot.source, line, col);
        let local = slot.span_index.lookup(byte_off);
        if cross_file::should_try_cross_file(local, &slot.source, byte_off)
            && let Some(loc) = cross_file::resolve_cross_file_definition(&self.units, idx, byte_off)
        {
            return Some(loc);
        }
        let entry = local?;
        let target_uri = slot
            .cross_def_uris
            .get(&(entry.start_byte, entry.end_byte))
            .cloned()
            .unwrap_or_else(|| uri.to_owned());
        Some(LspLocation {
            uri: target_uri,
            line: entry.def_line,
            col: entry.def_col,
            start_byte: entry.def_start_byte,
            end_byte: entry.def_end_byte,
        })
    }

    /// Type-directed completion at 0-based `(line, col)` in `uri`, backed by
    /// `ResolvedUnit`'s immutable scope graph and `TypedUnit` (without re-parsing).
    #[must_use]
    pub fn complete(&self, uri: &str, line: usize, col: usize) -> Vec<LspCompletionItem> {
        let Some(&idx) = self.by_uri.get(uri) else {
            return Vec::new();
        };
        let slot = &self.units[idx];
        let byte_off = features::line_col_to_byte_offset(&slot.source, line, col);
        let upstream: Vec<completion::UpstreamUnitView<'_>> = slot
            .deps
            .iter()
            .filter_map(|&dep_idx| self.units.get(dep_idx))
            .filter(|u| !u.closed)
            .map(|u| completion::UpstreamUnitView {
                uri: &u.uri,
                compiled: &u.compiled,
                decls: &u.decls,
            })
            .collect();
        completion::complete_at_offset(&slot.compiled, &slot.source, byte_off, &upstream)
    }

    /// `O(T)` delta-encoded LSP semantic tokens for `uri`.
    #[must_use]
    pub fn semantic_tokens(&self, uri: &str) -> Vec<SemanticTokenEntry> {
        let Some(&idx) = self.by_uri.get(uri) else {
            return Vec::new();
        };
        let slot = &self.units[idx];
        tokens::collect_semantic_tokens(&slot.source, &slot.compiled)
    }

    /// Evaluates cached pure `//> expr` watch probes in `uri` (rejecting impure ports fail-closed).
    pub fn watch_probes(&mut self, uri: &str) -> Vec<WatchProbeResult> {
        let Some(&idx) = self.by_uri.get(uri) else {
            return Vec::new();
        };
        let mode = self.config.syntax_mode;
        let slot = &mut self.units[idx];
        watch::eval_pure_watch_probes(&slot.source, slot.source_hash, &mut slot.watch_cache, mode)
    }

    /// Collects typed inlay facts (`Type`, `↑ #atom`, `LiveSlot`, and `//> expr` watch probes).
    pub fn inlay_facts(&mut self, uri: &str) -> Vec<InlayFact> {
        let watches = self.watch_probes(uri);
        let Some(&idx) = self.by_uri.get(uri) else {
            return Vec::new();
        };
        let slot = &self.units[idx];
        features::collect_inlay_facts(&slot.compiled, &slot.decls, &self.live_engine, &watches)
    }

    /// Returns aggregate live-evolution status (`zed/liveStatus`).
    #[must_use]
    pub fn live_status(&self) -> LspLiveStatus {
        LspLiveStatus {
            open_units: self.by_uri.len(),
            epoch: self.epoch,
            live_patch_enabled: self.config.live_patch_cap.is_some()
                && self.config.live_eval_cap.is_some(),
            total_lld_invocations: self.total_lld_invocations,
            exec_stats: self.exec_table.stats(),
            engine_slots: self.live_engine.code.len(),
            engine_retired_pages: self.live_engine.code.retired_page_count(),
        }
    }

    /// Closes `uri`, detaching reverse dependency edges deterministically (zero-threshold eviction).
    pub fn close_unit(&mut self, uri: &str) -> bool {
        let Some(idx) = self.by_uri.remove(uri) else {
            return false;
        };
        let deps: Vec<usize> = self.units[idx].deps.iter().copied().collect();
        for dep in deps {
            self.units[dep].rev_deps.remove(&idx);
        }
        let rev: Vec<usize> = self.units[idx].rev_deps.iter().copied().collect();
        for r in rev {
            self.units[r].deps.remove(&idx);
        }
        let slot = &mut self.units[idx];
        slot.deps.clear();
        slot.rev_deps.clear();
        slot.watch_cache.clear();
        slot.unit_image = None;
        slot.closed = true;
        true
    }

    pub(super) fn compile_unit_state(
        &self,
        uri: &str,
        source: &str,
    ) -> Result<CompiledUnitBundle, LspSessionError> {
        let cfg = CompileConfig::at(self.config.middle_end);
        let compiled = compile_source_with_mode(uri, source, cfg, self.config.syntax_mode)?;
        let decls = compiled
            .sources
            .get(compiled.file_id)
            .map_or_else(Vec::new, |sf| {
                extract_decl_entries(
                    &compiled.staged.parsed.arena,
                    &compiled.staged.parsed.top_decls,
                    &compiled.interner,
                    sf,
                    source.len(),
                )
            });
        let iface = module_interface_fingerprint(&decls);
        let (entries, cross_def_uris) = cross_file::build_workspace_overlay_spans(
            uri,
            source,
            &self.units,
            self.config.syntax_mode,
            self.config.middle_end,
        )
        .unwrap_or_else(|| {
            (
                features::build_span_index(&compiled, source.len()),
                FastHashMap::default(),
            )
        });
        let span_index = SpanLookupIndex::build(entries);
        let unit_image = compiled.residual().map(|res| {
            let sf = compiled.sources.get(compiled.file_id);
            PatchableUnitImage::from_zir(uri, &res.residual_module, &compiled.interner, sf)
        });
        Ok((
            compiled,
            decls,
            iface,
            span_index,
            cross_def_uris,
            unit_image,
        ))
    }
}
