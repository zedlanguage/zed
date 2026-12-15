//! Cross-file symbol resolution for [`super::LspWorkspaceSession`] hover and
//! go-to-definition over already-loaded sibling `.zed` workspace units.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use zed_hash::FastHashMap;
use zed_span::FileId;
use zed_syntax::SyntaxMode;
use zed_syntax::ast::{Decl, ImportKind};

use super::WorkspaceUnitSlot;
use super::features::{
    self, LspHoverInfo, LspLocation, SpanFactEntry, def_kind_label,
    extract_failure_atoms_from_type_str, resolve_single_def,
};
use crate::MiddleEndLevel;
use crate::live_patch::LivePatchEngine;
use crate::pipeline::CompiledUnit;
use crate::unit_link::compile_workspace_with_overlays;
use crate::unit_link_map::{LinkedSpanMap, demangle_linker_text};
use crate::workspace_loader::PackageConfig;

enum ImportBinding {
    Selective(Vec<String>, String),
    UnitAlias(Vec<String>, String),
}

#[inline]
fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Extracts `(optional_qualifier, ident_name)` at `byte_off` in `source`.
pub(super) fn ident_at_offset(source: &str, byte_off: usize) -> Option<(Option<&str>, &str)> {
    let bytes = source.as_bytes();
    if bytes.is_empty() {
        return None;
    }
    let mut pos = byte_off.min(bytes.len());
    if pos == bytes.len() || !is_ident_byte(bytes[pos]) {
        if pos > 0 && is_ident_byte(bytes[pos - 1]) {
            pos -= 1;
        } else {
            return None;
        }
    }
    let mut start = pos;
    while start > 0 && is_ident_byte(bytes[start - 1]) {
        start -= 1;
    }
    let mut end = pos + 1;
    while end < bytes.len() && is_ident_byte(bytes[end]) {
        end += 1;
    }
    let name = source.get(start..end)?;
    let qualifier = if start >= 2 && bytes[start - 1] == b'.' && is_ident_byte(bytes[start - 2]) {
        let mut q_start = start - 2;
        while q_start > 0 && is_ident_byte(bytes[q_start - 1]) {
            q_start -= 1;
        }
        source.get(q_start..start - 1)
    } else {
        None
    };
    Some((qualifier, name))
}

fn collect_imports(unit: &CompiledUnit) -> Vec<ImportBinding> {
    let arena = &unit.staged.parsed.arena;
    let mut out = Vec::new();
    for &did in &unit.staged.parsed.top_decls {
        let mut cur = did;
        while let Some(Decl::Annotated { decl, .. }) = arena.decl(cur) {
            cur = *decl;
        }
        let Some(Decl::Import { path, kind, .. }) = arena.decl(cur) else {
            continue;
        };
        let module_path: Vec<String> = path
            .iter()
            .map(|&s| unit.interner.resolve_or_empty(s).to_owned())
            .collect();
        if module_path.is_empty() {
            continue;
        }
        match kind {
            ImportKind::Selective { names } => {
                for &sym in names {
                    let item = unit.interner.resolve_or_empty(sym).to_owned();
                    out.push(ImportBinding::Selective(module_path.clone(), item));
                }
            }
            ImportKind::Unit { alias } => {
                let alias_name = alias.map_or_else(
                    || module_path.last().cloned().unwrap_or_default(),
                    |s| unit.interner.resolve_or_empty(s).to_owned(),
                );
                out.push(ImportBinding::UnitAlias(module_path, alias_name));
            }
        }
    }
    out
}

fn find_target_unit_idx(
    units: &[WorkspaceUnitSlot],
    current_idx: usize,
    module_path: &[String],
) -> Option<usize> {
    let rel_suffix = format!("{}.zed", module_path.join("/"));
    let slash_suffix = format!("/{rel_suffix}");
    let cur_uri = &units[current_idx].uri;
    let sibling_candidate = cur_uri
        .rsplit_once('/')
        .map(|(dir, _)| format!("{dir}/{rel_suffix}"));
    if let Some(ref exact) = sibling_candidate
        && let Some(idx) = units
            .iter()
            .enumerate()
            .position(|(i, u)| i != current_idx && !u.closed && u.uri == *exact)
    {
        return Some(idx);
    }
    units.iter().enumerate().position(|(i, u)| {
        i != current_idx && !u.closed && (u.uri == rel_suffix || u.uri.ends_with(&slash_suffix))
    })
}

fn find_exported_def<'a>(target: &'a WorkspaceUnitSlot, name: &str) -> Option<&'a SpanFactEntry> {
    let is_local = target
        .decls
        .iter()
        .find(|d| d.name == name)
        .is_some_and(|d| d.local);
    if is_local {
        return None;
    }
    let mut fallback = None;
    for entry in target.span_index.entries() {
        if entry.is_def && entry.name == name {
            if entry.inferred_type.as_deref() != Some("never") {
                return Some(entry);
            }
            fallback = Some(entry);
        }
    }
    fallback
}

fn resolve_target_symbol(
    units: &[WorkspaceUnitSlot],
    current_idx: usize,
    byte_off: u32,
) -> Option<(&WorkspaceUnitSlot, &SpanFactEntry)> {
    let slot = &units[current_idx];
    let (qualifier, name) = ident_at_offset(&slot.source, byte_off as usize)?;
    let imports = collect_imports(&slot.compiled);
    for binding in &imports {
        let matched_path = match (qualifier, binding) {
            (Some(q), ImportBinding::UnitAlias(p, a)) if a == q => Some(p.as_slice()),
            (None, ImportBinding::Selective(p, item)) if item == name => Some(p.as_slice()),
            _ => None,
        };
        if let Some(mpath) = matched_path
            && let Some(t_idx) = find_target_unit_idx(units, current_idx, mpath)
            && let Some(entry) = find_exported_def(&units[t_idx], name)
        {
            return Some((&units[t_idx], entry));
        }
    }
    None
}

/// Returns `true` when `local_entry` is absent, unresolved (`never`), or on an `import` line.
pub(super) fn should_try_cross_file(
    local_entry: Option<&SpanFactEntry>,
    source: &str,
    byte_off: u32,
) -> bool {
    let Some(entry) = local_entry else {
        return true;
    };
    if let Some((_, ident)) = ident_at_offset(source, byte_off as usize)
        && entry.name != ident
    {
        return true;
    }
    if entry.inferred_type.is_none() || entry.inferred_type.as_deref() == Some("never") {
        return true;
    }
    let off = (byte_off as usize).min(source.len());
    let line_start = source[..off].rfind('\n').map_or(0, |i| i + 1);
    source[line_start..].trim_start().starts_with("import ")
}

/// Resolves cross-file hover info for an imported symbol at `(line, col)` in `units[current_idx]`.
pub(super) fn resolve_cross_file_hover(
    units: &[WorkspaceUnitSlot],
    current_idx: usize,
    line: usize,
    col: usize,
    byte_off: u32,
    live_engine: &LivePatchEngine,
) -> Option<LspHoverInfo> {
    let (target, def_entry) = resolve_target_symbol(units, current_idx, byte_off)?;
    let mut info = features::build_hover_info(def_entry, live_engine, &target.decls);
    info.line = line;
    info.col = col;
    Some(info)
}

/// Resolves cross-file go-to-definition location for an imported symbol in `units[current_idx]`.
pub(super) fn resolve_cross_file_definition(
    units: &[WorkspaceUnitSlot],
    current_idx: usize,
    byte_off: u32,
) -> Option<LspLocation> {
    let (target, def_entry) = resolve_target_symbol(units, current_idx, byte_off)?;
    Some(LspLocation {
        uri: target.uri.clone(),
        line: def_entry.def_line,
        col: def_entry.def_col,
        start_byte: def_entry.def_start_byte,
        end_byte: def_entry.def_end_byte,
    })
}

fn foreign_sig(resolved: &zed_resolve::ResolvedUnit, def: zed_resolve::DefId) -> Option<String> {
    resolved
        .scope_graph()
        .foreign_node(def)
        .map(|n| n.sig.format_signature())
}

/// Indexes type-annotation spans (`resolved.type_resolutions()`) for a single compiled unit.
pub(super) fn collect_type_spans(
    unit: &CompiledUnit,
    sf: &zed_span::SourceFile,
    user_byte_len: usize,
    entries: &mut Vec<SpanFactEntry>,
) {
    let (resolved, typed) = (&unit.staged.resolved, &unit.staged.typed);
    for (tid, res) in resolved.type_resolutions() {
        let Some(sp) = unit.staged.parsed.arena.type_span(tid) else {
            continue;
        };
        if sp.is_synthetic() || (sp.start.0 as usize) >= user_byte_len {
            continue;
        }
        let Some(def) = resolve_single_def(res, resolved) else {
            continue;
        };
        let Some(info) = resolved.def(def) else {
            continue;
        };
        let lc = sf.line_col(sp.start);
        let dlc = if info.span.is_synthetic() {
            lc
        } else {
            sf.line_col(info.span.start)
        };
        let name = unit.interner.resolve_or_empty(info.name).to_owned();
        let ty = typed
            .def_type(def)
            .map(|t| typed.arena.format_type(t, &unit.interner))
            .or_else(|| Some(name.clone()));
        let fabi = foreign_sig(resolved, def);
        entries.push(make_fact(
            sp,
            lc,
            info.span,
            dlc,
            name,
            def_kind_label(info.kind),
            ty,
            false,
            fabi,
        ));
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "compact SpanFactEntry constructor helper"
)]
fn make_fact(
    sp: zed_span::Span,
    lc: zed_span::LineCol,
    def_sp: zed_span::Span,
    dlc: zed_span::LineCol,
    name: String,
    kind: &'static str,
    inferred_type: Option<String>,
    is_def: bool,
    foreign_abi: Option<String>,
) -> SpanFactEntry {
    let failure_atoms = inferred_type
        .as_deref()
        .map_or_else(Vec::new, extract_failure_atoms_from_type_str);
    SpanFactEntry {
        start_byte: sp.start.0,
        end_byte: sp.end.0,
        line: (lc.line as usize).saturating_sub(1),
        col: (lc.col as usize).saturating_sub(1),
        name,
        kind,
        inferred_type,
        failure_atoms,
        def_line: (dlc.line as usize).saturating_sub(1),
        def_col: (dlc.col as usize).saturating_sub(1),
        def_start_byte: def_sp.start.0,
        def_end_byte: def_sp.end.0,
        is_def,
        foreign_abi,
    }
}

fn uri_to_local_path(uri: &str) -> Option<PathBuf> {
    let rest = uri.strip_prefix("file://")?;
    let raw = rest.strip_prefix("localhost").unwrap_or(rest);
    (!raw.is_empty()).then(|| PathBuf::from(raw.replace("%20", " ")))
}

struct RemapCtx<'a> {
    entry_fid: FileId,
    entry_sf: &'a zed_span::SourceFile,
    sources: &'a zed_span::SourceMap,
    span_map: &'a LinkedSpanMap,
    entries: Vec<SpanFactEntry>,
    cross_def_uris: FastHashMap<(u32, u32), String>,
}

impl RemapCtx<'_> {
    fn push_ref(
        &mut self,
        raw_span: zed_span::Span,
        def_span: zed_span::Span,
        name: String,
        kind: &'static str,
        ty: Option<String>,
        fabi: Option<String>,
    ) {
        let Some(orig_sp) = self.span_map.remap_linked_span(raw_span) else {
            return;
        };
        if orig_sp.file != self.entry_fid {
            return;
        }
        let lc = self.entry_sf.line_col(orig_sp.start);
        let (dsp, dlc) = if let Some(def_orig) = self.span_map.remap_linked_span(def_span)
            && let Some(def_sf) = self.sources.get(def_orig.file)
        {
            if def_orig.file != self.entry_fid {
                let target_uri = format!("file://{}", def_sf.name().replace(' ', "%20"));
                self.cross_def_uris
                    .insert((orig_sp.start.0, orig_sp.end.0), target_uri);
            }
            (def_orig, def_sf.line_col(def_orig.start))
        } else {
            (orig_sp, lc)
        };
        self.entries.push(make_fact(
            orig_sp, lc, dsp, dlc, name, kind, ty, false, fabi,
        ));
    }

    fn collect_defs(&mut self, unit: &CompiledUnit) {
        let (resolved, typed) = (&unit.staged.resolved, &unit.staged.typed);
        for (def_id, info) in resolved.defs.iter_enumerated() {
            let Some(orig_sp) = self.span_map.remap_linked_span(info.span) else {
                continue;
            };
            if orig_sp.file != self.entry_fid {
                continue;
            }
            let lc = self.entry_sf.line_col(orig_sp.start);
            let name = demangle_linker_text(unit.interner.resolve_or_empty(info.name));
            let ty = typed
                .def_type(def_id)
                .map(|t| demangle_linker_text(&typed.arena.format_type(t, &unit.interner)));
            let fabi = foreign_sig(resolved, def_id);
            self.entries.push(make_fact(
                orig_sp,
                lc,
                orig_sp,
                lc,
                name,
                def_kind_label(info.kind),
                ty,
                true,
                fabi,
            ));
        }
    }

    fn collect_refs(&mut self, unit: &CompiledUnit) {
        let (resolved, typed) = (&unit.staged.resolved, &unit.staged.typed);
        for (eid, res) in resolved.expr_resolutions() {
            let Some(raw_sp) = unit.staged.parsed.arena.expr_span(eid) else {
                continue;
            };
            let target = typed
                .selected_call(eid)
                .or_else(|| resolve_single_def(res, resolved));
            let Some(info) = target.and_then(|d| resolved.def(d)) else {
                continue;
            };
            let name = demangle_linker_text(unit.interner.resolve_or_empty(info.name));
            let ty = typed
                .expr_type(eid)
                .or_else(|| target.and_then(|d| typed.def_type(d)))
                .map(|t| demangle_linker_text(&typed.arena.format_type(t, &unit.interner)));
            let fabi = target.and_then(|d| foreign_sig(resolved, d));
            self.push_ref(raw_sp, info.span, name, def_kind_label(info.kind), ty, fabi);
        }
        for (tid, res) in resolved.type_resolutions() {
            let Some(raw_sp) = unit.staged.parsed.arena.type_span(tid) else {
                continue;
            };
            let Some(def) = resolve_single_def(res, resolved) else {
                continue;
            };
            let Some(info) = resolved.def(def) else {
                continue;
            };
            let name = demangle_linker_text(unit.interner.resolve_or_empty(info.name));
            let ty = typed
                .def_type(def)
                .map(|t| demangle_linker_text(&typed.arena.format_type(t, &unit.interner)))
                .or_else(|| Some(name.clone()));
            let fabi = foreign_sig(resolved, def);
            self.push_ref(raw_sp, info.span, name, def_kind_label(info.kind), ty, fabi);
        }
    }
}

/// Remapped span facts and cross-file target URIs for a workspace overlay unit.
pub(super) type OverlaySpanBundle = (Vec<SpanFactEntry>, FastHashMap<(u32, u32), String>);

/// Compiles a `file://` unit with `compile_workspace_with_overlays` when it imports sibling
/// modules on disk, returning remapped `SpanFactEntry` facts and cross-file target URIs via
/// [`LinkedSpanMap`].
pub(super) fn build_workspace_overlay_spans(
    uri: &str,
    source: &str,
    units: &[WorkspaceUnitSlot],
    syntax_mode: SyntaxMode,
    middle_end: MiddleEndLevel,
) -> Option<OverlaySpanBundle> {
    if !source.contains("import ") {
        return None;
    }
    let entry_path = uri_to_local_path(uri)?;
    if !entry_path.is_file() {
        return None;
    }
    let canon_entry = std::fs::canonicalize(&entry_path).unwrap_or(entry_path);
    let mut overlays: BTreeMap<PathBuf, String> = BTreeMap::new();
    for u in units {
        if !u.closed
            && let Some(p) = uri_to_local_path(&u.uri)
            && p.is_file()
        {
            overlays.insert(std::fs::canonicalize(&p).unwrap_or(p), u.source.clone());
        }
    }
    overlays.insert(canon_entry.clone(), source.to_owned());
    let cfg = PackageConfig {
        syntax_mode,
        middle_end,
        ..PackageConfig::default()
    };
    let (ws, span_map) =
        compile_workspace_with_overlays(Path::new(&canon_entry), cfg, &overlays).ok()?;
    let (loaded, unit, span_map) = (ws.workspace?, ws.compiled?, span_map?);
    let entry_fid = loaded.units.get(loaded.entry_unit.0 as usize)?.file_id;
    let entry_sf = loaded.sources.get(entry_fid)?;
    let mut ctx = RemapCtx {
        entry_fid,
        entry_sf,
        sources: &loaded.sources,
        span_map: &span_map,
        entries: Vec::new(),
        cross_def_uris: FastHashMap::default(),
    };
    ctx.collect_defs(&unit);
    ctx.collect_refs(&unit);
    ctx.entries
        .sort_by_key(|e| (e.start_byte, e.end_byte, !e.is_def));
    Some((ctx.entries, ctx.cross_def_uris))
}
