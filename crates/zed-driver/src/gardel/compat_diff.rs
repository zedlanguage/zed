//! Deterministic `O(n log n)` semantic API/ABI compatibility checker
//! (`zedc diff --compat <OLD> <NEW>`).
//!
//! Compares exported signatures, refinement domains, failure-atom unions, port
//! capabilities, and `@foreign` ABI layouts between files, directories, or git
//! revisions with zero online SMT.

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::process::Command;

use zed_syntax::SyntaxMode;

pub use super::compat_diff_types::{CompatChange, CompatClass, CompatDiffReport, CompatType};
use crate::agent_json::JsonWriter;
use crate::{DriverError, io_err};

use super::compat_diff_compare::diff_surfaces;
use super::compat_diff_extract::{CompatSurface, extract_compat_surface};

/// Maps host port field names (`stdout`, `fs`, `clock`, `net`, ...) to canonical port names.
pub(crate) fn port_name_from_field(field: &str) -> Option<&'static str> {
    match field {
        "stdout" | "stderr" | "stdin" => Some("Stdio"),
        "fs" | "readFile" | "writeFile" | "fileRead" | "fileWrite" => Some("Fs"),
        "net" | "tcp" | "udp" | "socket" => Some("Net"),
        "clock" | "now" | "monotonic" => Some("Clock"),
        "random" | "seededRandom" => Some("Random"),
        "proc" | "spawn" => Some("Proc"),
        "log" => Some("Log"),
        "store" => Some("Store"),
        "pmu" => Some("Pmu"),
        _ => None,
    }
}

/// Compares two single Zed source units for semantic API/ABI compatibility.
pub fn diff_compat_sources(
    old_label: &str,
    old_src: &str,
    new_label: &str,
    new_src: &str,
    mode: SyntaxMode,
) -> Result<CompatDiffReport, DriverError> {
    let mut old_units = BTreeMap::new();
    let mut new_units = BTreeMap::new();
    old_units.insert(old_label.to_owned(), old_src.to_owned());
    new_units.insert(old_label.to_owned(), new_src.to_owned());
    diff_compat_units(old_label, &old_units, new_label, &new_units, mode)
}

/// Compares two maps of `(relative_unit_path -> source)` deterministically.
pub fn diff_compat_units(
    old_label: &str,
    old_units: &BTreeMap<String, String>,
    new_label: &str,
    new_units: &BTreeMap<String, String>,
    mode: SyntaxMode,
) -> Result<CompatDiffReport, DriverError> {
    let mut all_keys = BTreeSet::new();
    all_keys.extend(old_units.keys().cloned());
    all_keys.extend(new_units.keys().cloned());
    let mut changes = Vec::new();
    for unit in all_keys {
        let old_surf = match old_units.get(&unit) {
            Some(src) => extract_compat_surface(&unit, src, mode)?,
            None => CompatSurface::default(),
        };
        let new_surf = match new_units.get(&unit) {
            Some(src) => extract_compat_surface(&unit, src, mode)?,
            None => CompatSurface::default(),
        };
        diff_surfaces(&unit, &old_surf, &new_surf, &mut changes);
    }
    changes.sort_by(|a, b| {
        (&a.unit, &a.name, a.kind, a.class, a.reason)
            .cmp(&(&b.unit, &b.name, b.kind, b.class, b.reason))
    });
    let breaking_count = changes
        .iter()
        .filter(|c| c.class == CompatClass::Breaking)
        .count();
    let compatible_count = changes.len() - breaking_count;
    Ok(CompatDiffReport {
        old_label: old_label.to_owned(),
        new_label: new_label.to_owned(),
        compatible: breaking_count == 0,
        breaking_count,
        compatible_count,
        changes,
    })
}

/// Resolves files, directories, or git `<rev>:<path>` specs and checks compatibility.
pub fn diff_compat_paths(
    old_spec: &str,
    new_spec: &str,
    mode: SyntaxMode,
) -> Result<CompatDiffReport, DriverError> {
    let old_units = load_compat_units(old_spec)?;
    let new_units = load_compat_units(new_spec)?;
    let both_non_dirs = !Path::new(old_spec).is_dir() && !Path::new(new_spec).is_dir();
    if both_non_dirs
        && old_units.len() == 1
        && new_units.len() == 1
        && old_units.keys().next() != new_units.keys().next()
    {
        let old_src = old_units.values().next().map_or("", String::as_str);
        let new_src = new_units.values().next().map_or("", String::as_str);
        return diff_compat_sources(old_spec, old_src, new_spec, new_src, mode);
    }
    diff_compat_units(old_spec, &old_units, new_spec, &new_units, mode)
}

fn load_compat_units(spec: &str) -> Result<BTreeMap<String, String>, DriverError> {
    let path = Path::new(spec);
    if path.is_file() {
        let src = fs::read_to_string(path).map_err(io_err)?;
        let mut out = BTreeMap::new();
        out.insert(spec.to_owned(), src);
        return Ok(out);
    }
    if path.is_dir() {
        return collect_dir_zed_files(path);
    }
    if !spec.starts_with('-') && spec.contains(':') {
        let out = Command::new("git")
            .args(["show", "--end-of-options", spec])
            .output()
            .map_err(io_err)?;
        if out.status.success() {
            let src = String::from_utf8_lossy(&out.stdout).into_owned();
            let key = spec.split_once(':').map_or(spec, |(_, p)| p).to_owned();
            let mut map = BTreeMap::new();
            map.insert(key, src);
            return Ok(map);
        }
    }
    Err(DriverError::Runtime(format!(
        "diff --compat target `{spec}` is not an existing file, directory, or git revision spec"
    )))
}

fn collect_dir_zed_files(root: &Path) -> Result<BTreeMap<String, String>, DriverError> {
    let mut out = BTreeMap::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        for ent in fs::read_dir(&dir).map_err(io_err)? {
            let p = ent.map_err(io_err)?.path();
            let name = p.file_name().and_then(|s| s.to_str()).unwrap_or("");
            if p.is_dir() {
                if !matches!(name, ".git" | "target" | "build") {
                    stack.push(p);
                }
            } else if p.extension().is_some_and(|e| e == "zed") {
                let rel = p
                    .strip_prefix(root)
                    .unwrap_or(&p)
                    .display()
                    .to_string()
                    .replace('\\', "/");
                out.insert(rel, fs::read_to_string(&p).map_err(io_err)?);
            }
        }
    }
    Ok(out)
}

/// Renders a [`CompatDiffReport`] in deterministic RFC 8259 JSON (`zedc.diff.compat.v1`).
#[must_use]
pub fn render_compat_diff_json(rep: &CompatDiffReport) -> String {
    let mut w = JsonWriter::with_capacity(512 + rep.changes.len() * 128);
    w.begin_obj();
    w.field_str("schema", "zedc.diff.compat.v1");
    w.field_str("old", &rep.old_label);
    w.field_str("new", &rep.new_label);
    w.field_bool("compatible", rep.compatible);
    w.field_usize("breaking_count", rep.breaking_count);
    w.field_usize("compatible_count", rep.compatible_count);
    w.begin_field_arr("changes");
    for c in &rep.changes {
        w.begin_obj();
        w.field_str("unit", &c.unit);
        w.field_str("name", &c.name);
        w.field_str("kind", c.kind);
        w.field_str("classification", c.class.as_str());
        w.field_str("reason", c.reason);
        w.field_str("detail", &c.detail);
        w.field_str("old_sig", &c.old_sig);
        w.field_str("new_sig", &c.new_sig);
        w.end_obj();
    }
    w.end_arr();
    w.end_obj();
    w.finish()
}

/// Renders a [`CompatDiffReport`] as concise human-readable text.
#[must_use]
pub fn render_compat_diff_plain(rep: &CompatDiffReport) -> String {
    let status = if rep.compatible {
        "COMPATIBLE"
    } else {
        "BREAKING"
    };
    let mut out = format!(
        "compat diff {}..{}: {status} ({} breaking, {} compatible)",
        rep.old_label, rep.new_label, rep.breaking_count, rep.compatible_count
    );
    for c in &rep.changes {
        let tag = match c.class {
            CompatClass::Compatible => "COMPATIBLE",
            CompatClass::Breaking => "BREAKING",
        };
        let _ = write!(
            out,
            "\n  [{tag}] {} {} ({}): {}",
            c.kind, c.name, c.reason, c.detail
        );
    }
    out
}

#[cfg(test)]
#[path = "compat_diff_tests.rs"]
mod tests;
