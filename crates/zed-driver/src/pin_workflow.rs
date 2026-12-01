//! Package pinning workflow (`zedc pin` / `--check` / `--repin`) updating
//! canonical `zed.pins` and lossless inline `@hash("...")` import annotations.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use zed_diag::Severity;
use zed_hash::Digest;
use zed_resolve::{PinFile, PinKind, PinMismatch, PinSource};
use zed_span::{FileId, Span};

use crate::DriverError;
use crate::diag_bridge::{DiagFormat, render_diagnostics};
use crate::pin_ops::{PinReport, compute_package_bytes_digest, splice_inline_hash_pins};
use crate::workspace_fs::atomic_write_file;
use crate::workspace_loader::{
    LoadedWorkspace, PackageConfig, discover_package_root, load_workspace_from_file,
};

/// Computes and writes (or verifies under `check_only`) canonical `zed.pins`
/// and inline `@hash("...")` import annotations for a `.zed` file or package
/// directory containing `zed.manifest`.
pub fn pin_workspace(
    entry_or_root: &Path,
    check_only: bool,
    repin: bool,
) -> Result<PinReport, DriverError> {
    let (entry_file, pkg_root) = resolve_pin_entry(entry_or_root)?;
    let ws = load_workspace_from_file(
        &entry_file,
        &PackageConfig {
            verify_pins: check_only,
            ..PackageConfig::default()
        },
    )?;
    check_blocking_workspace_errors(&ws)?;

    let pins_path = pkg_root.join("zed.pins");
    let mut pin_file = load_existing_pins(&pins_path);
    if check_only || (!repin && !ws.pin_mismatches.is_empty()) {
        return Ok(PinReport {
            pins_path,
            entries: pin_file.entries,
            updated_files: Vec::new(),
            pins_file_changed: false,
            mismatches: ws.pin_mismatches,
        });
    }

    let target_hashes = collect_unit_export_hashes(&ws);
    let updated_files = rewrite_inline_pins(&ws, &target_hashes, repin)?;
    refresh_pin_entries(&ws, &mut pin_file)?;
    let canonical_pins = pin_file.format_canonical();
    let old_pins = fs::read_to_string(&pins_path).ok();
    let pins_file_changed = old_pins.as_deref() != Some(canonical_pins.as_str());
    if pins_file_changed {
        atomic_write_file(&pins_path, canonical_pins.as_bytes())?;
    }

    Ok(PinReport {
        pins_path,
        entries: pin_file.entries,
        updated_files,
        pins_file_changed,
        mismatches: Vec::new(),
    })
}

fn check_blocking_workspace_errors(ws: &LoadedWorkspace) -> Result<(), DriverError> {
    let blocking: Vec<_> = ws
        .diagnostics
        .as_slice()
        .iter()
        .filter(|d| {
            d.severity == Severity::Error
                && !matches!(
                    d.code.as_str(),
                    "E_PIN_MISMATCH" | "E_PIN_BYTES_MISMATCH" | "E_PIN_MISSING"
                )
        })
        .cloned()
        .collect();
    if blocking.is_empty() {
        return Ok(());
    }
    Err(DriverError::CompileFailed {
        error_count: blocking.len(),
        rendered: render_diagnostics(&blocking, &ws.sources, DiagFormat::Plain),
    })
}

fn collect_unit_export_hashes(ws: &LoadedWorkspace) -> BTreeMap<String, Digest> {
    let mut target_hashes = BTreeMap::new();
    for u in &ws.units {
        target_hashes.insert(u.dotted.clone(), u.export_address);
    }
    target_hashes
}

fn refresh_pin_entries(ws: &LoadedWorkspace, pin_file: &mut PinFile) -> Result<(), DriverError> {
    let active_prelude = ws
        .manifest
        .as_ref()
        .and_then(|m| m.prelude.as_ref())
        .map(|p| p.join("."));
    let mut active_units: BTreeSet<&str> = BTreeSet::new();
    let mut updates: Vec<(PinKind, String, Digest)> =
        Vec::with_capacity(ws.units.len() + ws.dep_roots.len());
    for u in &ws.units {
        let kind = if u.is_prelude {
            PinKind::Prelude
        } else {
            active_units.insert(u.dotted.as_str());
            PinKind::Unit
        };
        updates.push((kind, u.dotted.clone(), u.export_address));
    }
    for (dep_name, dep_root) in &ws.dep_roots {
        let bytes_digest = compute_package_bytes_digest(dep_root)?;
        updates.push((PinKind::Bytes, dep_name.clone(), bytes_digest));
    }
    pin_file.entries.retain(|e| match &e.kind {
        PinKind::Prelude => active_prelude.as_deref() == Some(e.key.as_str()),
        PinKind::Unit => active_units.contains(e.key.as_str()),
        PinKind::Bytes => ws.dep_roots.contains_key(&e.key),
        PinKind::File | PinKind::Unknown(_) => true,
    });
    pin_file.upsert_many(updates);
    Ok(())
}

fn rewrite_inline_pins(
    ws: &LoadedWorkspace,
    target_hashes: &BTreeMap<String, Digest>,
    repin: bool,
) -> Result<Vec<PathBuf>, DriverError> {
    let mut updated_files = Vec::new();
    for u in &ws.units {
        let (rewritten, count) = splice_inline_hash_pins(
            &u.source,
            &u.parsed.arena,
            &u.parsed.top_decls,
            &ws.interner,
            target_hashes,
            repin,
        );
        if count > 0 && rewritten != u.source {
            atomic_write_file(&u.disk_path, rewritten.as_bytes())?;
            updated_files.push(u.disk_path.clone());
        }
    }
    Ok(updated_files)
}

pub(crate) fn check_missing_strict_entries(
    pf: &PinFile,
    hash_by_unit: &BTreeMap<String, Digest>,
    prelude_unit: Option<&(String, Digest)>,
    dep_byte_hashes: &BTreeMap<String, Digest>,
    mismatches: &mut Vec<PinMismatch>,
) {
    let idx = pf.index();
    for (dep_name, &actual) in dep_byte_hashes {
        if !idx.contains(&PinKind::Bytes, dep_name) {
            mismatches.push(PinMismatch {
                kind: PinKind::Bytes,
                key: dep_name.clone(),
                expected: None,
                actual,
                span: Span::synthetic(),
                source: PinSource::PinFile,
            });
        }
    }
    if let Some((pkey, actual)) = prelude_unit
        && !idx.contains(&PinKind::Prelude, pkey)
    {
        mismatches.push(PinMismatch {
            kind: PinKind::Prelude,
            key: pkey.clone(),
            expected: None,
            actual: *actual,
            span: Span::synthetic(),
            source: PinSource::PinFile,
        });
    }
    for (key, &actual) in hash_by_unit {
        if prelude_unit.is_some_and(|(p, _)| p == key) {
            continue;
        }
        if !idx.contains(&PinKind::Unit, key) {
            mismatches.push(PinMismatch {
                kind: PinKind::Unit,
                key: key.clone(),
                expected: None,
                actual,
                span: Span::synthetic(),
                source: PinSource::PinFile,
            });
        }
    }
}

pub(crate) fn record_missing_lockfile_pins(
    hash_by_unit: &BTreeMap<String, Digest>,
    prelude_unit: Option<&(String, Digest)>,
    dep_byte_hashes: &BTreeMap<String, Digest>,
    mismatches: &mut Vec<PinMismatch>,
) {
    let empty = PinFile::new();
    check_missing_strict_entries(
        &empty,
        hash_by_unit,
        prelude_unit,
        dep_byte_hashes,
        mismatches,
    );
}

fn resolve_pin_entry(entry_or_root: &Path) -> Result<(PathBuf, PathBuf), DriverError> {
    let abs = fs::canonicalize(entry_or_root).unwrap_or_else(|_| entry_or_root.to_path_buf());
    if abs.is_dir() {
        let root = discover_package_root(&abs).unwrap_or_else(|| abs.clone());
        let first = find_first_root_zed_file(&root).ok_or_else(|| {
            DriverError::Io(format!(
                "no `.zed` unit files found under `{}`",
                root.display()
            ))
        })?;
        Ok((first, root))
    } else {
        let root = discover_package_root(&abs).ok_or_else(|| {
            DriverError::Io(format!(
                "no `zed.manifest` found above `{}` (create one to pin a package)",
                abs.display()
            ))
        })?;
        Ok((abs, root))
    }
}

fn load_existing_pins(pins_path: &Path) -> PinFile {
    fs::read_to_string(pins_path)
        .ok()
        .and_then(|text| PinFile::parse(FileId::SYNTHETIC, &text).ok())
        .unwrap_or_default()
}

fn find_first_root_zed_file(root: &Path) -> Option<PathBuf> {
    let main_candidate = root.join("main.zed");
    if main_candidate.is_file() {
        return Some(main_candidate);
    }
    let mut files = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let Ok(entries) = fs::read_dir(&dir) else {
            continue;
        };
        for entry in entries.flatten() {
            let Ok(ft) = entry.file_type() else {
                continue;
            };
            let p = entry.path();
            if ft.is_dir() {
                if p != root && p.join("zed.manifest").is_file() {
                    continue;
                }
                stack.push(p);
            } else if ft.is_file() && p.extension().is_some_and(|e| e == "zed") {
                files.push(p);
            }
        }
    }
    files.sort();
    files.into_iter().next()
}
