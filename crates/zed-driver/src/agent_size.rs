//! Artifact size breakdown and reachability retention attribution (`zedc size`)
//! supporting both canonical `.zed` source files and compiled ELF binaries/objects.

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use zed_intern::Interner;
use zed_zir::{FuncId, ZirModule};

use crate::agent_elf::{ElfInspect, inspect_elf64, is_elf_magic};
use crate::agent_json::JsonWriter;
use crate::agent_size_chains::{compute_zir_retention_chains, infer_runtime_helper_reasons};
use crate::diag_bridge::DiagFormat;
use crate::oracle::MAX_STANDALONE_AOT_BYTES;
use crate::pipeline::{BuildConfig, CompileConfig, CompiledUnit, compile_source};
use crate::pipeline_aot::emit_aot_object_with_shaken;
use crate::prelude::PRELUDE_MANGLE_PREFIX;
use crate::unit_link::compile_workspace_file;
use crate::workspace_loader::PackageConfig;
use crate::{DriverError, io_err};

/// One attributed function, prelude helper, or runtime helper symbol in a size report.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SizeItem {
    /// Emitted symbol name (e.g. `zed_fn_0`, `zed_rt_pvec_push`, `main`).
    pub symbol: String,
    /// Human-readable logical Zed name when mapped from ZIR.
    pub display_name: String,
    /// Classification (`user_fn`, `prelude_fn`, `entry_shim`, `runtime_helper`, `other`).
    pub category: &'static str,
    /// Emitted byte size in `.text`/`.rodata` (`0` for imported runtime archive helpers in `.o`).
    pub bytes: u64,
    /// Shortest reachability retention chain from `main` / `@export`.
    pub retention_reason: String,
}

/// Complete size and retention report produced by `zedc size`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SizeReport {
    /// Inspected file path/name.
    pub target: String,
    /// Input artifact kind (`zed_source_object` or `elf_binary`).
    pub input_kind: &'static str,
    /// Total inspected artifact bytes (`.o` for `.zed` input, ELF file size for binary).
    pub total_bytes: u64,
    /// Executable `.text*` bytes.
    pub text_bytes: u64,
    /// Read-only `.rodata*` bytes.
    pub rodata_bytes: u64,
    /// Writable `.data*` bytes.
    pub data_bytes: u64,
    /// DWARF `.debug_*` bytes.
    pub debug_bytes: u64,
    /// `true` when `total_bytes < MAX_STANDALONE_AOT_BYTES` (`1 MiB`).
    pub within_1mb_budget: bool,
    /// Per-function and per-runtime-helper attribution sorted by size descending.
    pub items: Vec<SizeItem>,
    /// Actionable size-reduction hints.
    pub hints: Vec<String>,
}

/// Inspects either a compiled ELF binary/object (by `\x7fELF` magic) or a `.zed`
/// source file (automatically linking multi-unit packages when needed).
pub fn size_path(path: &Path) -> Result<SizeReport, DriverError> {
    let raw = fs::read(path).map_err(io_err)?;
    let label = path.display().to_string();
    if is_elf_magic(&raw) {
        size_elf_bytes(&label, &raw)
    } else {
        let _source = String::from_utf8(raw)
            .map_err(|e| DriverError::Io(format!("invalid UTF-8 in `{label}`: {e}")))?;
        let ws = compile_workspace_file(path, PackageConfig::default())?;
        let unit = ws.require_compiled()?;
        size_compiled_unit(&label, unit)
    }
}

/// Compiles `source` to a relocatable AOT object and builds per-function byte sizes
/// plus exact shortest-path ZIR retention reasons.
pub fn size_source(file_name: &str, source: &str) -> Result<SizeReport, DriverError> {
    let unit = compile_source(file_name, source, CompileConfig::default())?;
    if unit.has_errors() {
        return Err(DriverError::CompileFailed {
            error_count: unit.diagnostics.error_count(),
            rendered: unit.render_diagnostics(DiagFormat::Plain),
        });
    }
    size_compiled_unit(file_name, &unit)
}

pub(crate) fn size_compiled_unit(
    file_name: &str,
    unit: &CompiledUnit,
) -> Result<SizeReport, DriverError> {
    let mut bcfg = BuildConfig::new("<size-probe>");
    bcfg.emit_dwarf = false;
    let (obj, shaken_opt) = emit_aot_object_with_shaken(unit, &bcfg)?;
    let elf = inspect_elf64(&obj.bytes)?;
    let res = unit.residual().ok_or(DriverError::MissingEntry)?;
    let eff_mod = shaken_opt.as_ref().unwrap_or(&res.residual_module);
    let chains = compute_zir_retention_chains(eff_mod, &unit.interner);
    let rt_reasons = infer_runtime_helper_reasons(eff_mod, &unit.interner, &chains);

    let mut items = Vec::new();
    let mut prelude_count = 0usize;
    for sym in &elf.defined {
        if sym.size == 0 && !sym.name.starts_with("zed_") && sym.name != "main" {
            continue;
        }
        let item = classify_object_sym(&sym.name, sym.size, eff_mod, &unit.interner, &chains);
        if item.category == "prelude_fn" {
            prelude_count += 1;
        }
        items.push(item);
    }
    for undef in &elf.undefined {
        if !undef.starts_with("zed_") {
            continue;
        }
        let reason = rt_reasons
            .get(undef)
            .cloned()
            .unwrap_or_else(|| format!("entry -> runtime import `{undef}`"));
        items.push(SizeItem {
            symbol: undef.clone(),
            display_name: undef.clone(),
            category: "runtime_helper",
            bytes: 0,
            retention_reason: reason,
        });
    }
    sort_size_items(&mut items);
    let hints = build_source_size_hints(prelude_count, &rt_reasons);
    Ok(SizeReport {
        target: file_name.to_owned(),
        input_kind: "zed_source_object",
        total_bytes: elf.total_bytes,
        text_bytes: elf.text_bytes,
        rodata_bytes: elf.rodata_bytes,
        data_bytes: elf.data_bytes,
        debug_bytes: elf.debug_bytes,
        within_1mb_budget: elf.total_bytes < MAX_STANDALONE_AOT_BYTES,
        items,
        hints,
    })
}

fn build_source_size_hints(
    prelude_count: usize,
    rt_reasons: &BTreeMap<String, String>,
) -> Vec<String> {
    let mut hints = Vec::new();
    if prelude_count > 0 {
        hints.push(format!(
            "{prelude_count} demand-linked prelude helper(s) retained; unused prelude items are already elided"
        ));
    }
    if rt_reasons
        .keys()
        .any(|s| s.contains("bigint") || s.contains("rat"))
    {
        hints.push(
            "exact arbitrary-precision numeric helpers retained; bound hot integers to i64 domains where possible"
                .to_owned(),
        );
    }
    if hints.is_empty() {
        hints.push(
            "minimal standalone footprint; strip debug sections with `zedc build --strip`"
                .to_owned(),
        );
    }
    hints
}

/// Inspects an already-emitted ELF64 executable or `.o` object image.
pub fn size_elf_bytes(label: &str, bytes: &[u8]) -> Result<SizeReport, DriverError> {
    let elf = inspect_elf64(bytes)?;
    Ok(report_from_elf_only(label, &elf))
}

/// Renders a [`SizeReport`] in concise plain text or deterministic JSON.
#[must_use]
pub fn render_size_report(report: &SizeReport, json: bool) -> String {
    if !json {
        return render_size_plain(report);
    }
    let mut w = JsonWriter::with_capacity(512 + report.items.len() * 140);
    w.begin_obj();
    w.field_str("schema", "zedc.size.v1");
    w.field_str("target", &report.target);
    w.field_str("input_kind", report.input_kind);
    w.field_u64("total_bytes", report.total_bytes);
    w.field_u64("text_bytes", report.text_bytes);
    w.field_u64("rodata_bytes", report.rodata_bytes);
    w.field_u64("data_bytes", report.data_bytes);
    w.field_u64("debug_bytes", report.debug_bytes);
    w.field_u64("budget_bytes", MAX_STANDALONE_AOT_BYTES);
    w.field_bool("within_1mb_budget", report.within_1mb_budget);
    w.begin_field_arr("items");
    for item in &report.items {
        w.begin_obj();
        w.field_str("symbol", &item.symbol);
        w.field_str("display_name", &item.display_name);
        w.field_str("category", item.category);
        w.field_u64("bytes", item.bytes);
        w.field_str("retention_reason", &item.retention_reason);
        w.end_obj();
    }
    w.end_arr();
    w.begin_field_arr("retentionReasons");
    for item in &report.items {
        w.begin_obj();
        w.field_str("symbol", &item.display_name);
        w.field_str("category", item.category);
        w.field_u64("bytes", item.bytes);
        w.field_str("reason", &item.retention_reason);
        w.end_obj();
    }
    w.end_arr();
    w.begin_field_arr("hints");
    for hint in &report.hints {
        w.str_val(hint);
    }
    w.end_arr();
    w.end_obj();
    w.finish()
}

fn report_from_elf_only(label: &str, elf: &ElfInspect) -> SizeReport {
    let mut items = Vec::new();
    for sym in elf.defined.iter().take(64) {
        if sym.size == 0 {
            continue;
        }
        let (category, reason) = classify_binary_sym(&sym.name, &sym.section);
        items.push(SizeItem {
            symbol: sym.name.clone(),
            display_name: sym.name.clone(),
            category,
            bytes: sym.size,
            retention_reason: reason,
        });
    }
    if items.is_empty() && elf.defined.is_empty() {
        items.push(SizeItem {
            symbol: "<stripped>".to_owned(),
            display_name: "<stripped>".to_owned(),
            category: "other",
            bytes: elf.text_bytes,
            retention_reason:
                "stripped executable (rebuild without --strip for per-symbol attribution)"
                    .to_owned(),
        });
    }
    let mut hints = Vec::new();
    if elf.debug_bytes > 0 {
        hints.push(format!(
            "{} bytes of DWARF debug sections present; pass `--strip` to strip release binaries",
            elf.debug_bytes
        ));
    }
    if elf.total_bytes >= MAX_STANDALONE_AOT_BYTES {
        hints.push("binary exceeds 1 MiB target budget; inspect top retained helpers".to_owned());
    }
    SizeReport {
        target: label.to_owned(),
        input_kind: "elf_binary",
        total_bytes: elf.total_bytes,
        text_bytes: elf.text_bytes,
        rodata_bytes: elf.rodata_bytes,
        data_bytes: elf.data_bytes,
        debug_bytes: elf.debug_bytes,
        within_1mb_budget: elf.total_bytes < MAX_STANDALONE_AOT_BYTES,
        items,
        hints,
    }
}

pub(crate) fn classify_binary_sym(name: &str, section: &str) -> (&'static str, String) {
    if name == "main" || name.starts_with("zed_entry_") || name == "zed_aot_run" {
        (
            "entry_shim",
            format!("binary entry point `{name}` ({section})"),
        )
    } else if name.starts_with("zed_rt_") || name.starts_with("zed_jit_") {
        ("runtime_helper", format!("linked runtime helper `{name}`"))
    } else if name.starts_with("zed_fn_") {
        ("user_fn", format!("compiled Zed function `{name}`"))
    } else {
        (
            "other",
            format!("retained section `{section}` symbol `{name}`"),
        )
    }
}

pub(crate) fn classify_object_sym(
    sym_name: &str,
    size: u64,
    module: &ZirModule,
    interner: &Interner,
    chains: &BTreeMap<FuncId, String>,
) -> SizeItem {
    if sym_name == "main" {
        return SizeItem {
            symbol: sym_name.to_owned(),
            display_name: "main (AOT shim)".to_owned(),
            category: "entry_shim",
            bytes: size,
            retention_reason: "exported C entrypoint calling zed_aot_run".to_owned(),
        };
    }
    if let Some(rest) = sym_name
        .strip_prefix("zed_fn_")
        .or_else(|| sym_name.strip_prefix("zed_entry_"))
    {
        let (raw_id, is_restitute) = match rest.strip_suffix("_rest") {
            Some(id) => (id, true),
            None => (rest, false),
        };
        if let Ok(idx) = raw_id.parse::<u32>() {
            let fid = FuncId(idx);
            if let Some(fdef) = module.funcs.get(fid) {
                let fn_name = interner.resolve_or_empty(fdef.name);
                let is_entry_wrap = sym_name.starts_with("zed_entry_");
                let category = if is_entry_wrap {
                    "entry_shim"
                } else if fn_name.starts_with(PRELUDE_MANGLE_PREFIX) {
                    "prelude_fn"
                } else {
                    "user_fn"
                };
                let display_name = if is_entry_wrap {
                    format!("{fn_name} (wrapper)")
                } else if is_restitute {
                    format!("{fn_name} (restitute)")
                } else {
                    fn_name.to_owned()
                };
                let base_reason = match chains.get(&fid) {
                    Some(r) => r.clone(),
                    None => format!("compiled function `{fn_name}`"),
                };
                let reason = if is_restitute {
                    format!("{base_reason} (restitution companion)")
                } else {
                    base_reason
                };
                return SizeItem {
                    symbol: sym_name.to_owned(),
                    display_name,
                    category,
                    bytes: size,
                    retention_reason: reason,
                };
            }
        }
    }
    SizeItem {
        symbol: sym_name.to_owned(),
        display_name: sym_name.to_owned(),
        category: "other",
        bytes: size,
        retention_reason: format!("object data/metadata symbol `{sym_name}`"),
    }
}

fn sort_size_items(items: &mut [SizeItem]) {
    items.sort_by(|a, b| {
        b.bytes
            .cmp(&a.bytes)
            .then_with(|| a.category.cmp(b.category))
            .then_with(|| a.display_name.cmp(&b.display_name))
    });
}

fn render_size_plain(report: &SizeReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "size {} ({}, total={} B, text={} B, rodata={} B, data={} B, debug={} B, <1MB={})",
        report.target,
        report.input_kind,
        report.total_bytes,
        report.text_bytes,
        report.rodata_bytes,
        report.data_bytes,
        report.debug_bytes,
        report.within_1mb_budget
    );
    for item in &report.items {
        let _ = writeln!(
            out,
            "  {:>8} B  [{:<14}] {:<24} <- {}",
            item.bytes, item.category, item.display_name, item.retention_reason
        );
    }
    for hint in &report.hints {
        let _ = writeln!(out, "  hint: {hint}");
    }
    out.trim_end_matches('\n').to_owned()
}
