//! Stateless single-shot agent check snapshot (`zedc dev`) returning diagnostics,
//! declaration outline, resolved symbols, exported types, and BLAKE3 interface
//! fingerprints in one compiler invocation without a background LSP daemon.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use zed_resolve::{DefKind, Visibility};

use crate::agent_handles::{DeclEntry, extract_decl_entries, module_interface_fingerprint};
use crate::agent_json::{JsonWriter, hash_source_hex};
use crate::diag_bridge::DiagFormat;
use crate::pipeline::{CompileConfig, compile_source};
use crate::prelude::embedded_prelude_hash;
use crate::unit_link::compile_workspace_file_mapped;
use crate::workspace_fs::{discover_package_root, source_has_imports};
use crate::workspace_loader::PackageConfig;
use crate::{DriverError, io_err};

/// One top-level declaration entry enriched with its checked semantic type.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DevDeclSummary {
    /// Structural handle, span, signature, and interface fingerprint metadata.
    pub decl: DeclEntry,
    /// Checked semantic type string from `zed-check`, if available.
    pub inferred_type: Option<String>,
}

/// One resolved user symbol returned by `zedc dev`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DevSymbol {
    /// Surface identifier name.
    pub name: String,
    /// Definition kind tag (`function`, `method`, `struct`, `type`, `binding`, `param`, `local`).
    pub kind: &'static str,
    /// `true` when publicly exported by the unit.
    pub exported: bool,
    /// Checked semantic type string, if known.
    pub inferred_type: Option<String>,
    /// 1-based line number of definition.
    pub line: usize,
    /// 1-based column number of definition.
    pub col: usize,
}

/// Complete single-shot snapshot returned by [`dev_snapshot_source`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DevSnapshot {
    /// Logical file path/name.
    pub file: String,
    /// Exact BLAKE3 hex digest of the canonical `.zed` file (`--expect-hash`).
    pub unit_hash: String,
    /// Combined alpha-normalized BLAKE3 interface fingerprint of exported items.
    pub interface_fingerprint: String,
    /// Embedded standard prelude BLAKE3 hex digest.
    pub prelude_hash: String,
    /// Whether any embedded standard prelude declarations were demand-linked.
    pub prelude_used: bool,
    /// Interleaved DAG scheduler check-execution count (`<= 1`).
    pub max_check_executions: u32,
    /// Number of error diagnostics.
    pub error_count: usize,
    /// Number of warning diagnostics.
    pub warning_count: usize,
    /// Rendered plain-text diagnostics.
    pub diagnostics_plain: String,
    /// Rendered RFC 8259 JSON diagnostic array (from `zed-diag`).
    pub diagnostics_json: String,
    /// Top-level declarations with handles, inferred types, and fingerprints.
    pub outline: Vec<DevDeclSummary>,
    /// Resolved user symbols in canonical source order.
    pub symbols: Vec<DevSymbol>,
}

/// Runs a single stateless check pass over `path`, automatically using
/// multi-unit workspace compilation when `path` belongs to a `zed.manifest`
/// package or contains `import` declarations.
pub fn dev_snapshot_file(path: &Path) -> Result<DevSnapshot, DriverError> {
    let source = fs::read_to_string(path).map_err(io_err)?;
    let label = path.display().to_string();
    if discover_package_root(path).is_none() && !source_has_imports(&source) {
        return dev_snapshot_source(&label, &source);
    }
    let (ws, span_map) = compile_workspace_file_mapped(path, PackageConfig::default())?;
    let Some(loaded) = ws.workspace.as_ref() else {
        return dev_snapshot_source(&label, &source);
    };
    let entry_u = &loaded.units[loaded.entry_unit.index()];
    let Some(entry_sf) = loaded.sources.get(entry_u.file_id) else {
        return Err(DriverError::Runtime("missing entry source file".to_owned()));
    };
    let decls = extract_decl_entries(
        &entry_u.parsed.arena,
        &entry_u.parsed.top_decls,
        &loaded.interner,
        entry_sf,
        entry_u.source.len(),
    );
    let interface_fingerprint = module_interface_fingerprint(&decls);

    let (prelude_used, max_check_executions, decl_types, symbols) =
        if let (Some(unit), Some(map)) = (ws.compiled.as_ref(), span_map.as_ref()) {
            collect_ws_dev_symbols(unit, map, entry_u.file_id, entry_sf)
        } else {
            (false, 0, BTreeMap::new(), Vec::new())
        };

    let outline = decls
        .into_iter()
        .map(|decl| {
            let inferred_type = decl_types
                .range((decl.span.start.0, 0)..=(decl.span.end.0, u32::MAX))
                .find(|&(&(_, e), _)| e <= decl.span.end.0)
                .map(|(_, ty)| ty.clone());
            DevDeclSummary {
                decl,
                inferred_type,
            }
        })
        .collect();

    Ok(DevSnapshot {
        file: label,
        unit_hash: hash_source_hex(&source),
        interface_fingerprint,
        prelude_hash: embedded_prelude_hash().to_hex(),
        prelude_used,
        max_check_executions,
        error_count: ws.diagnostics.error_count(),
        warning_count: ws.diagnostics.warning_count(),
        diagnostics_plain: ws.render_diagnostics(DiagFormat::Plain),
        diagnostics_json: ws.render_diagnostics(DiagFormat::Json),
        outline,
        symbols,
    })
}

type WsDevSymbols = (bool, u32, BTreeMap<(u32, u32), String>, Vec<DevSymbol>);

fn collect_ws_dev_symbols(
    unit: &crate::pipeline::CompiledUnit,
    map: &crate::unit_link_map::LinkedSpanMap,
    entry_fid: zed_span::FileId,
    entry_sf: &zed_span::SourceFile,
) -> WsDevSymbols {
    let mut decl_types = BTreeMap::new();
    let mut symbols = Vec::new();
    let resolved = &unit.staged.resolved;
    let typed = &unit.staged.typed;
    for (def_id, info) in resolved.defs.iter_enumerated() {
        let sp = map.map_linked_span(info.span);
        if sp.file != entry_fid || sp.is_synthetic() {
            continue;
        }
        let inferred_type = typed.def_type(def_id).map(|ty| {
            crate::unit_link_map::demangle_linker_text(&typed.arena.format_type(ty, &unit.interner))
        });
        if info.is_top
            && let Some(ref ty_str) = inferred_type
        {
            decl_types.insert((sp.start.0, sp.end.0), ty_str.clone());
        }
        let lc = entry_sf.line_col(sp.start);
        symbols.push(DevSymbol {
            name: crate::unit_link_map::demangle_linker_text(
                unit.interner.resolve_or_empty(info.name),
            ),
            kind: def_kind_str(info.kind),
            exported: info.visibility == Visibility::Public && info.is_top,
            inferred_type,
            line: lc.line as usize,
            col: lc.col as usize,
        });
    }
    symbols.sort_by(|a, b| (a.line, a.col, a.name.as_str()).cmp(&(b.line, b.col, b.name.as_str())));
    (
        unit.prelude_used,
        unit.metrics().max_check_executions,
        decl_types,
        symbols,
    )
}

/// Runs a single stateless interleaved `Check <-> PE` pass over `source` and
/// projects diagnostics, outline, resolved symbols, and interface fingerprints.
pub fn dev_snapshot_source(file_name: &str, source: &str) -> Result<DevSnapshot, DriverError> {
    let unit = compile_source(file_name, source, CompileConfig::default())?;
    let Some(sf) = unit.sources.get(unit.file_id) else {
        return Err(DriverError::Runtime("missing source file entry".to_owned()));
    };
    let parsed = &unit.staged.parsed;
    let resolved = &unit.staged.resolved;
    let typed = &unit.staged.typed;
    let decls = extract_decl_entries(
        &parsed.arena,
        &parsed.top_decls,
        &unit.interner,
        sf,
        source.len(),
    );
    let interface_fingerprint = module_interface_fingerprint(&decls);

    let mut outline = Vec::with_capacity(decls.len());
    for decl in decls {
        let inferred_type = resolved
            .decl_def(decl.decl_id)
            .and_then(|def_id| typed.def_type(def_id))
            .map(|ty| typed.arena.format_type(ty, &unit.interner));
        outline.push(DevDeclSummary {
            decl,
            inferred_type,
        });
    }

    let mut symbols = Vec::new();
    for (def_id, info) in resolved.defs.iter_enumerated() {
        if info.span.is_synthetic() || (info.span.start.0 as usize) >= source.len() {
            continue;
        }
        let lc = sf.line_col(info.span.start);
        let inferred_type = typed
            .def_type(def_id)
            .map(|ty| typed.arena.format_type(ty, &unit.interner));
        symbols.push(DevSymbol {
            name: unit.interner.resolve_or_empty(info.name).to_owned(),
            kind: def_kind_str(info.kind),
            exported: info.visibility == Visibility::Public && info.is_top,
            inferred_type,
            line: lc.line as usize,
            col: lc.col as usize,
        });
    }
    symbols.sort_by(|a, b| (a.line, a.col, a.name.as_str()).cmp(&(b.line, b.col, b.name.as_str())));

    Ok(DevSnapshot {
        file: file_name.to_owned(),
        unit_hash: hash_source_hex(source),
        interface_fingerprint,
        prelude_hash: embedded_prelude_hash().to_hex(),
        prelude_used: unit.prelude_used,
        max_check_executions: unit.metrics().max_check_executions,
        error_count: unit.diagnostics.error_count(),
        warning_count: unit.diagnostics.warning_count(),
        diagnostics_plain: unit.render_diagnostics(DiagFormat::Plain),
        diagnostics_json: unit.render_diagnostics(DiagFormat::Json),
        outline,
        symbols,
    })
}

/// Renders a [`DevSnapshot`] in concise plain text or deterministic JSON.
#[must_use]
pub fn render_dev_snapshot(snap: &DevSnapshot, json: bool) -> String {
    if !json {
        return render_dev_plain(snap);
    }
    let mut w = JsonWriter::with_capacity(1024 + snap.outline.len() * 160);
    w.begin_obj();
    w.field_str("schema", "zedc.dev.v1");
    w.field_str("file", &snap.file);
    w.field_str("unit_hash", &snap.unit_hash);
    w.field_str("interface_fingerprint", &snap.interface_fingerprint);
    w.field_str("prelude_hash", &snap.prelude_hash);
    w.field_bool("prelude_used", snap.prelude_used);
    w.field_u64("max_check_executions", u64::from(snap.max_check_executions));
    w.field_usize("error_count", snap.error_count);
    w.field_usize("warning_count", snap.warning_count);
    w.field_raw("diagnostics", &snap.diagnostics_json);
    w.begin_field_arr("outline");
    for item in &snap.outline {
        write_dev_decl(&mut w, item);
    }
    w.end_arr();
    w.begin_field_arr("exports");
    for item in snap.outline.iter().filter(|i| !i.decl.local) {
        w.begin_obj();
        w.field_str("handle", &item.decl.short_handle);
        w.field_str("kind", item.decl.kind);
        w.field_str("name", &item.decl.name);
        w.field_opt_str("type", item.inferred_type.as_deref());
        w.field_str("interface_fingerprint", &item.decl.interface_fingerprint);
        w.end_obj();
    }
    w.end_arr();
    w.begin_field_arr("symbols");
    for sym in &snap.symbols {
        w.begin_obj();
        w.field_str("name", &sym.name);
        w.field_str("kind", sym.kind);
        w.field_bool("exported", sym.exported);
        w.field_opt_str("type", sym.inferred_type.as_deref());
        w.field_usize("line", sym.line);
        w.field_usize("col", sym.col);
        w.end_obj();
    }
    w.end_arr();
    w.end_obj();
    w.finish()
}

fn render_dev_plain(snap: &DevSnapshot) -> String {
    let mut out = String::new();
    let short_u = &snap.unit_hash[..snap.unit_hash.len().min(12)];
    let short_if = &snap.interface_fingerprint[..snap.interface_fingerprint.len().min(12)];
    let _ = writeln!(
        out,
        "dev {} (hash={short_u}, iface={short_if}, errors={}, warnings={}, decls={}, symbols={})",
        snap.file,
        snap.error_count,
        snap.warning_count,
        snap.outline.len(),
        snap.symbols.len()
    );
    for item in &snap.outline {
        let d = &item.decl;
        let ty_suffix = item
            .inferred_type
            .as_deref()
            .map_or_else(String::new, |t| format!(" :: {t}"));
        let _ = writeln!(
            out,
            "  {} L{}-L{} [{}] {}{ty_suffix}",
            d.short_handle, d.line_start, d.line_end, d.kind, d.signature
        );
    }
    if !snap.diagnostics_plain.is_empty() {
        let _ = writeln!(out, "{}", snap.diagnostics_plain.trim_end_matches('\n'));
    }
    out.trim_end_matches('\n').to_owned()
}

fn write_dev_decl(w: &mut JsonWriter, item: &DevDeclSummary) {
    let d = &item.decl;
    w.begin_obj();
    w.field_str("handle", &d.short_handle);
    w.field_str("hash", &d.full_hash);
    w.field_str("interface_fingerprint", &d.interface_fingerprint);
    w.field_str("kind", d.kind);
    w.field_str("name", &d.name);
    w.field_bool("local", d.local);
    w.field_usize("line_start", d.line_start);
    w.field_usize("line_end", d.line_end);
    w.field_str("signature", &d.signature);
    w.field_opt_str("type", item.inferred_type.as_deref());
    w.field_opt_str("doc", d.doc_first_line.as_deref());
    w.end_obj();
}

const fn def_kind_str(kind: DefKind) -> &'static str {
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
