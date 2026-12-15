//! Compiler-backed IDE features for [`super::LspWorkspaceSession`]:
//! - `O(log M)` sorted span-index hover & go-to-definition (`ResolvedUnit` + `TypedUnit`),
//! - `O(T)` semantic token classification (`zed_syntax::lex` + resolved definitions),
//! - Typed inlay facts (inferred types, `↑ #atom` failure propagation, live slot version).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_hash::FastHashSet;
use zed_resolve::{DefId, DefKind, Resolution};

pub use super::span_lookup::SpanLookupIndex;
use super::watch::{WatchProbeResult, WatchProbeStatus};
use crate::agent_handles::DeclEntry;
use crate::live_patch::{CodeTier, LivePatchEngine};
use crate::pipeline::CompiledUnit;

/// Indexed source span fact used for `O(log M)` hover and go-to-definition queries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpanFactEntry {
    /// Inclusive UTF-8 byte start offset in the unit source.
    pub start_byte: u32,
    /// Exclusive UTF-8 byte end offset in the unit source.
    pub end_byte: u32,
    /// 0-based line number of this occurrence.
    pub line: usize,
    /// 0-based UTF-8 scalar column of this occurrence.
    pub col: usize,
    /// Surface identifier name.
    pub name: String,
    /// Symbol kind tag (`function`, `method`, `struct`, `type`, `param`, `local`, `value`).
    pub kind: &'static str,
    /// Checked semantic type string from `zed-check`, if available.
    pub inferred_type: Option<String>,
    /// Failure atoms present in `inferred_type` (e.g., `["#divByZero"]`).
    pub failure_atoms: Vec<String>,
    /// 0-based target definition line for go-to-definition.
    pub def_line: usize,
    /// 0-based target definition column for go-to-definition.
    pub def_col: usize,
    /// Target definition start byte offset.
    pub def_start_byte: u32,
    /// Target definition end byte offset.
    pub def_end_byte: u32,
    /// `true` when this span is a declaration site rather than a reference.
    pub is_def: bool,
    /// Pinned cross-language `@foreign` ABI signature from `ScopeGraph`, if applicable.
    pub foreign_abi: Option<String>,
}

/// Structured hover card returned by `textDocument/hover`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LspHoverInfo {
    /// Resolved symbol name.
    pub name: String,
    /// Symbol kind tag.
    pub kind: &'static str,
    /// Checked semantic type string, if known.
    pub inferred_type: Option<String>,
    /// Failure atoms propagated by this symbol, if any.
    pub failure_atoms: Vec<String>,
    /// Active live slot version when registered in [`LivePatchEngine`].
    pub live_version: Option<u64>,
    /// Active live execution tier (`InterpretedZir` / `NativeCodePage`).
    pub live_tier: Option<CodeTier>,
    /// 0-based start line.
    pub line: usize,
    /// 0-based start column.
    pub col: usize,
    /// Formatted Markdown hover body.
    pub markdown: String,
}

/// Resolved target location returned by `textDocument/definition`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LspLocation {
    /// Target document URI.
    pub uri: String,
    /// 0-based target line.
    pub line: usize,
    /// 0-based target column.
    pub col: usize,
    /// Inclusive UTF-8 byte start offset.
    pub start_byte: u32,
    /// Exclusive UTF-8 byte end offset.
    pub end_byte: u32,
}

/// Category of an inline compiler fact hint (`textDocument/inlayHint`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum InlayFactKind {
    /// Inferred type annotation (`: int`).
    Type,
    /// Failure propagation badge (`↑ #divByZero`).
    FailProp,
    /// Attached live-patch slot status (`[live v2 · Native]`).
    LiveSlot,
    /// Pure inline watch probe result (`=> 42`).
    WatchProbe,
}

impl InlayFactKind {
    /// Stable lowercase label for JSON serialization.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Type => "type",
            Self::FailProp => "fail_prop",
            Self::LiveSlot => "live_slot",
            Self::WatchProbe => "watch_probe",
        }
    }
}

/// Single inline fact hint emitted at `(line, col)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct InlayFact {
    /// 0-based source line.
    pub line: usize,
    /// 0-based source column.
    pub col: usize,
    /// Fact category.
    pub kind: InlayFactKind,
    /// Rendered hint text.
    pub label: String,
}

/// Builds a sorted `O(M log M)` span index from a compiled unit's resolver & checker tables.
#[must_use]
pub fn build_span_index(unit: &CompiledUnit, user_byte_len: usize) -> Vec<SpanFactEntry> {
    let Some(sf) = unit.sources.get(unit.file_id) else {
        return Vec::new();
    };
    let resolved = &unit.staged.resolved;
    let typed = &unit.staged.typed;
    let mut entries = Vec::new();
    collect_def_spans(unit, sf, user_byte_len, &mut entries);
    for (eid, res) in resolved.expr_resolutions() {
        let Some(span) = unit.staged.parsed.arena.expr_span(eid) else {
            continue;
        };
        if span.is_synthetic() || (span.start.0 as usize) >= user_byte_len {
            continue;
        }
        let target_def = typed
            .selected_call(eid)
            .or_else(|| resolve_single_def(res, resolved));
        let Some(def_info) = target_def.and_then(|d| resolved.def(d)) else {
            continue;
        };
        let lc = sf.line_col(span.start);
        let def_lc = if def_info.span.is_synthetic() {
            lc
        } else {
            sf.line_col(def_info.span.start)
        };
        let ty = typed
            .expr_type(eid)
            .or_else(|| target_def.and_then(|d| typed.def_type(d)))
            .map(|t| typed.arena.format_type(t, &unit.interner));
        let failure_atoms = ty
            .as_deref()
            .map_or_else(Vec::new, extract_failure_atoms_from_type_str);
        entries.push(SpanFactEntry {
            start_byte: span.start.0,
            end_byte: span.end.0,
            line: (lc.line as usize).saturating_sub(1),
            col: (lc.col as usize).saturating_sub(1),
            name: unit.interner.resolve_or_empty(def_info.name).to_owned(),
            kind: def_kind_label(def_info.kind),
            inferred_type: ty,
            failure_atoms,
            def_line: (def_lc.line as usize).saturating_sub(1),
            def_col: (def_lc.col as usize).saturating_sub(1),
            def_start_byte: def_info.span.start.0,
            def_end_byte: def_info.span.end.0,
            is_def: false,
            foreign_abi: target_def
                .and_then(|d| resolved.scope_graph().foreign_node(d))
                .map(|n| n.sig.format_signature()),
        });
    }
    super::cross_file::collect_type_spans(unit, sf, user_byte_len, &mut entries);
    super::member_spans::append_member_resolution_spans(
        unit,
        sf,
        sf.text(),
        user_byte_len,
        &mut entries,
    );
    entries.sort_by_key(|e| (e.start_byte, e.end_byte, !e.is_def));
    entries
}

fn collect_def_spans(
    unit: &CompiledUnit,
    sf: &zed_span::SourceFile,
    user_byte_len: usize,
    entries: &mut Vec<SpanFactEntry>,
) {
    let resolved = &unit.staged.resolved;
    let typed = &unit.staged.typed;
    for (def_id, info) in resolved.defs.iter_enumerated() {
        if info.span.is_synthetic() || (info.span.start.0 as usize) >= user_byte_len {
            continue;
        }
        let lc = sf.line_col(info.span.start);
        let ty = typed
            .def_type(def_id)
            .map(|t| typed.arena.format_type(t, &unit.interner));
        let failure_atoms = ty
            .as_deref()
            .map_or_else(Vec::new, extract_failure_atoms_from_type_str);
        let line = (lc.line as usize).saturating_sub(1);
        let col = (lc.col as usize).saturating_sub(1);
        entries.push(SpanFactEntry {
            start_byte: info.span.start.0,
            end_byte: info.span.end.0,
            line,
            col,
            name: unit.interner.resolve_or_empty(info.name).to_owned(),
            kind: def_kind_label(info.kind),
            inferred_type: ty,
            failure_atoms,
            def_line: line,
            def_col: col,
            def_start_byte: info.span.start.0,
            def_end_byte: info.span.end.0,
            is_def: true,
            foreign_abi: resolved
                .scope_graph()
                .foreign_node(def_id)
                .map(|n| n.sig.format_signature()),
        });
    }
}

/// Locates the narrowest [`SpanFactEntry`] covering `byte_offset` across all
/// entries starting at or before `byte_offset` (exact, zero nesting cutoffs).
/// For repeated `O(log M)` queries over a static slice, prefer [`SpanLookupIndex`].
#[must_use]
pub fn lookup_span_at(entries: &[SpanFactEntry], byte_offset: u32) -> Option<&SpanFactEntry> {
    let idx = entries.partition_point(|e| e.start_byte <= byte_offset);
    let mut best: Option<&SpanFactEntry> = None;
    for entry in entries[..idx].iter().rev() {
        if entry.start_byte <= byte_offset && byte_offset <= entry.end_byte {
            let entry_len = entry.end_byte.saturating_sub(entry.start_byte);
            let better = best.is_none_or(|b| {
                let b_len = b.end_byte.saturating_sub(b.start_byte);
                entry_len < b_len || (entry_len == b_len && !entry.is_def && b.is_def)
            });
            if better {
                best = Some(entry);
            }
        }
    }
    best
}

/// Converts a 0-based `(line, scalar_col)` into a UTF-8 byte offset in `source`.
#[must_use]
pub fn line_col_to_byte_offset(source: &str, target_line: usize, target_col: usize) -> u32 {
    let mut line = 0usize;
    let mut start = 0usize;
    for (idx, b) in source.bytes().enumerate() {
        if line == target_line {
            break;
        }
        if b == b'\n' {
            line += 1;
            start = idx + 1;
        }
    }
    if line < target_line {
        return source.len() as u32;
    }
    let tail = &source[start..];
    let tail_len = tail.len();
    let line_end = tail.find('\n').unwrap_or(tail_len);
    let line_str = tail[..line_end].trim_end_matches('\r');
    for (col, (bi, _)) in line_str.char_indices().enumerate() {
        if col == target_col {
            return (start + bi) as u32;
        }
    }
    (start + line_str.len()) as u32
}

/// Builds a rich hover card from a [`SpanFactEntry`] and optional live-patch telemetry.
#[must_use]
pub fn build_hover_info(
    entry: &SpanFactEntry,
    live: &LivePatchEngine,
    decls: &[DeclEntry],
) -> LspHoverInfo {
    let slot = live
        .code
        .slot_by_name(&entry.name)
        .and_then(|s| live.code.get(s));
    let live_version = slot.map(|s| s.version);
    let live_tier = slot.map(|s| s.tier);
    let doc_line = decls
        .iter()
        .find(|d| d.name == entry.name)
        .and_then(|d| d.doc_first_line.as_deref());

    let mut md = String::new();
    let ty_str = entry.inferred_type.as_deref().unwrap_or("<inferred>");
    let _ = writeln!(md, "```zed\n({}) {}: {ty_str}\n```", entry.kind, entry.name);
    if let Some(abi) = &entry.foreign_abi {
        let _ = writeln!(md, "Foreign ABI: `{abi}`");
    }
    if !entry.failure_atoms.is_empty() {
        let _ = writeln!(md, "Fails with: {}", entry.failure_atoms.join(", "));
    }
    if let (Some(ver), Some(tier)) = (live_version, live_tier) {
        let _ = writeln!(md, "Live slot: v{ver} ({tier:?})");
    }
    if let Some(doc) = doc_line {
        let _ = writeln!(md, "\n{doc}");
    }
    LspHoverInfo {
        name: entry.name.clone(),
        kind: entry.kind,
        inferred_type: entry.inferred_type.clone(),
        failure_atoms: entry.failure_atoms.clone(),
        live_version,
        live_tier,
        line: entry.line,
        col: entry.col,
        markdown: md.trim_end().to_owned(),
    }
}

/// Computes typed inlay hints (`Type`, `↑ #atom`, `LiveSlot`, and `WatchProbe`).
#[must_use]
pub fn collect_inlay_facts(
    unit: &CompiledUnit,
    decls: &[DeclEntry],
    live: &LivePatchEngine,
    watches: &[WatchProbeResult],
) -> Vec<InlayFact> {
    let mut hints = Vec::new();
    let resolved = &unit.staged.resolved;
    let typed = &unit.staged.typed;
    for d in decls {
        let line = d.line_start.saturating_sub(1);
        let col = d.signature.chars().count();
        let ty_opt = resolved
            .decl_def(d.decl_id)
            .and_then(|did| typed.def_type(did))
            .map(|ty| typed.arena.format_type(ty, &unit.interner));
        if let Some(ref ty) = ty_opt {
            hints.push(InlayFact {
                line,
                col,
                kind: InlayFactKind::Type,
                label: format!(": {ty}"),
            });
            for atom in extract_failure_atoms_from_type_str(ty) {
                hints.push(InlayFact {
                    line,
                    col,
                    kind: InlayFactKind::FailProp,
                    label: format!("↑ {atom}"),
                });
            }
        }
        if let Some(slot) = live
            .code
            .slot_by_name(&d.name)
            .and_then(|s| live.code.get(s))
        {
            hints.push(InlayFact {
                line,
                col,
                kind: InlayFactKind::LiveSlot,
                label: format!("[live v{} · {:?}]", slot.version, slot.tier),
            });
        }
    }
    for wp in watches {
        let label = match &wp.status {
            WatchProbeStatus::Ok { surface, .. } => format!("=> {surface}"),
            WatchProbeStatus::RejectedImpure { reason } => format!("=> [rejected: {reason}]"),
            WatchProbeStatus::EvalError { reason } => format!("=> [error: {reason}]"),
        };
        hints.push(InlayFact {
            line: wp.line,
            col: 4 + wp.expr.chars().count(),
            kind: InlayFactKind::WatchProbe,
            label,
        });
    }
    hints.sort_by_key(|h| (h.line, h.col, h.kind as u8));
    hints
}

pub(super) fn extract_failure_atoms_from_type_str(ty: &str) -> Vec<String> {
    let mut atoms = Vec::new();
    let mut seen = FastHashSet::default();
    let bytes = ty.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'#' {
            let start = i;
            i += 1;
            while i < bytes.len() && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            if i > start + 1 {
                let slice = &ty[start..i];
                if seen.insert(slice) {
                    atoms.push(slice.to_owned());
                }
            }
        } else {
            i += 1;
        }
    }
    atoms
}

pub(super) fn resolve_single_def(
    res: &Resolution,
    resolved: &zed_resolve::ResolvedUnit,
) -> Option<DefId> {
    match res {
        Resolution::Single(id) => Some(*id),
        Resolution::Overload(os) | Resolution::Ufcs { candidates: os, .. } => resolved
            .overload_set(*os)
            .and_then(|o| o.candidates.first().copied()),
        Resolution::UnitQual(_) | Resolution::Error => None,
    }
}

pub(super) const fn def_kind_label(kind: DefKind) -> &'static str {
    match kind {
        DefKind::Value => "value",
        DefKind::Func => "function",
        DefKind::Method { .. } => "method",
        DefKind::Struct => "struct",
        DefKind::Field { .. } => "field",
        DefKind::Type => "type",
        DefKind::TypeParam => "type_param",
        DefKind::Param => "param",
        DefKind::Local => "local",
        DefKind::Import { .. } => "import",
        DefKind::Prelude { .. } => "prelude",
    }
}
