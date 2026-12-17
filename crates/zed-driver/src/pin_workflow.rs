//! Package pinning workflow (`zedc pin` / `--check` / `--repin`) updating
//! canonical `zed.pins` and lossless inline `@hash("...")` import annotations.

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use zed_diag::{DiagBag, DiagDoc, Severity};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_resolve::{PinFile, PinKind, PinMismatch, PinSource};
use zed_span::{FileId, SourceMap, Span};

use crate::diag_bridge::{DiagFormat, render_diagnostics};
use crate::pin_ops::{
    PinReport, UnitPinMeta, compute_package_bytes_digest, splice_inline_hash_pins,
    verify_pin_file_entries, verify_unit_inline_pins,
};
use crate::pin_ops_diamond::verify_hash_scoped_lockfile_entries;
use crate::workspace_diags::{pin_mismatch_to_doc, pin_parse_error_to_doc};
use crate::workspace_fs::{atomic_write_file, read_confined_pkg_file};
use crate::workspace_loader::{
    LoadedUnit, LoadedWorkspace, PackageConfig, discover_package_root, load_workspace_for_repin,
    load_workspace_from_file,
};
use crate::{DriverError, io_err};

/// Computes and writes (or verifies under `check_only`) canonical `zed.pins`
/// and inline `@hash("...")` import annotations for a `.zed` file or package
/// directory containing `zed.manifest`.
pub fn pin_workspace(
    entry_or_root: &Path,
    check_only: bool,
    repin: bool,
) -> Result<PinReport, DriverError> {
    let (entry_file, pkg_root) = resolve_pin_entry(entry_or_root)?;
    let pkg_cfg = PackageConfig {
        verify_pins: check_only,
        ..PackageConfig::default()
    };
    let ws = if repin && !check_only {
        load_workspace_for_repin(&entry_file, &pkg_cfg)?
    } else {
        load_workspace_from_file(&entry_file, &pkg_cfg)?
    };
    check_blocking_workspace_errors(&ws)?;

    let pins_path = pkg_root.join("zed.pins");
    let old_pins_raw = read_confined_pins_opt(&pkg_root)?;
    let mut pin_file = old_pins_raw
        .as_deref()
        .and_then(|text| PinFile::parse(FileId::SYNTHETIC, text).ok())
        .unwrap_or_default();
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
    let old_pins = old_pins_raw;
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
    if fs::symlink_metadata(entry_or_root).is_ok_and(|m| m.file_type().is_symlink()) {
        return Err(io_err(std::io::Error::new(
            std::io::ErrorKind::PermissionDenied,
            format!("refusing symlink pin target `{}`", entry_or_root.display()),
        )));
    }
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

fn read_confined_pins_opt(pkg_root: &Path) -> Result<Option<String>, DriverError> {
    let pins_path = pkg_root.join("zed.pins");
    if let Err(err) = fs::symlink_metadata(&pins_path)
        && err.kind() == std::io::ErrorKind::NotFound
    {
        return Ok(None);
    }
    read_confined_pkg_file(pkg_root, "zed.pins").map(|(_, text)| Some(text))
}

fn find_first_root_zed_file(root: &Path) -> Option<PathBuf> {
    let main_candidate = root.join("main.zed");
    if fs::symlink_metadata(&main_candidate).is_ok_and(|m| m.file_type().is_file()) {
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
                if p != root
                    && fs::symlink_metadata(p.join("zed.manifest"))
                        .is_ok_and(|m| m.file_type().is_file())
                {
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

pub(crate) struct PreloadedPins {
    pub(crate) has_package_root: bool,
    pub(crate) file_present: bool,
    pub(crate) parsed: Option<PinFile>,
}

pub(crate) fn preload_root_pins(
    package_root: Option<&Path>,
    sources: &mut SourceMap,
    diagnostics: &mut DiagBag,
) -> Result<PreloadedPins, DriverError> {
    let Some(root) = package_root else {
        return Ok(PreloadedPins {
            has_package_root: false,
            file_present: false,
            parsed: None,
        });
    };
    let pins_path = root.join("zed.pins");
    if fs::symlink_metadata(&pins_path).is_err() {
        return Ok(PreloadedPins {
            has_package_root: true,
            file_present: false,
            parsed: None,
        });
    }
    let (pins_path, text) = crate::workspace_fs::read_confined_pkg_file(root, "zed.pins")?;
    let pins_fid = sources
        .add_file_raw(pins_path.display().to_string(), &text)
        .map_err(io_err)?;
    match PinFile::parse(pins_fid, &text) {
        Ok(pf) => Ok(PreloadedPins {
            has_package_root: true,
            file_present: true,
            parsed: Some(pf),
        }),
        Err(errs) => {
            for err in &errs {
                diagnostics.push(pin_parse_error_to_doc(err));
            }
            Ok(PreloadedPins {
                has_package_root: true,
                file_present: true,
                parsed: None,
            })
        }
    }
}

/// Lazily hashes `unit_pkg_root` (only when `zed.pins` parsed cleanly or `verify_pins` is set)
/// and returns `Ok(true)` when `halt_on_tampered` is enabled and `zed.pins` rejects `dep_key`'s bytes.
pub(crate) fn precheck_dep_bytes_before_lex(
    preloaded: &PreloadedPins,
    dep_key: &str,
    unit_pkg_root: &Path,
    verify_pins: bool,
    halt_on_tampered: bool,
    dep_byte_hashes: &mut BTreeMap<String, Digest>,
) -> Result<bool, DriverError> {
    if preloaded.file_present && preloaded.parsed.is_none() && halt_on_tampered {
        return Ok(true);
    }
    if preloaded.parsed.is_none() && !verify_pins {
        return Ok(false);
    }
    let actual = if let Some(&cached) = dep_byte_hashes.get(dep_key) {
        cached
    } else {
        let digest = compute_package_bytes_digest(unit_pkg_root)?;
        dep_byte_hashes.insert(dep_key.to_owned(), digest);
        digest
    };
    let Some(pf) = preloaded.parsed.as_ref().filter(|_| halt_on_tampered) else {
        return Ok(false);
    };
    let single = BTreeMap::from([(dep_key.to_owned(), actual)]);
    let mut tampered = BTreeSet::new();
    let mut mm = Vec::new();
    let mut diags = Vec::new();
    verify_hash_scoped_lockfile_entries(pf, &single, &mut tampered, &mut mm, &mut diags);
    verify_pin_file_entries(pf, &BTreeMap::new(), None, &single, &mut tampered, &mut mm);
    Ok(tampered.contains(dep_key))
}

type PinClosureMaps<'a> = (
    BTreeMap<String, Digest>,
    Option<(String, Digest)>,
    Vec<UnitPinMeta<'a>>,
);

fn build_unit_pin_metas<'a>(units: &'a [LoadedUnit]) -> PinClosureMaps<'a> {
    let mut hash_by_unit = BTreeMap::new();
    let mut prelude_unit: Option<(String, Digest)> = None;
    let mut metas = Vec::with_capacity(units.len());
    for u in units {
        hash_by_unit.insert(u.dotted.clone(), u.export_address);
        if u.is_prelude {
            prelude_unit = Some((u.dotted.clone(), u.export_address));
        }
        metas.push(UnitPinMeta {
            #[cfg(test)]
            dotted: &u.dotted,
            file_id: u.file_id,
            source: &u.source,
            arena: &u.parsed.arena,
            top_decls: &u.parsed.top_decls,
            #[cfg(test)]
            export_address: u.export_address,
            #[cfg(test)]
            is_prelude: u.is_prelude,
        });
    }
    (hash_by_unit, prelude_unit, metas)
}

pub(crate) fn verify_preloaded_workspace_pins(
    preloaded: &PreloadedPins,
    units: &[LoadedUnit],
    dep_byte_hashes: &BTreeMap<String, Digest>,
    interner: &Interner,
    verify_pins: bool,
    diagnostics: &mut DiagBag,
) -> Vec<PinMismatch> {
    let mut mismatches = Vec::new();
    let mut diags: Vec<DiagDoc> = Vec::new();
    let (hash_by_unit, prelude_unit, metas) = build_unit_pin_metas(units);
    let mut tampered_deps = BTreeSet::new();
    if !preloaded.file_present {
        if verify_pins && preloaded.has_package_root {
            record_missing_lockfile_pins(
                &hash_by_unit,
                prelude_unit.as_ref(),
                dep_byte_hashes,
                &mut mismatches,
            );
        }
    } else if let Some(pf) = &preloaded.parsed {
        verify_hash_scoped_lockfile_entries(
            pf,
            dep_byte_hashes,
            &mut tampered_deps,
            &mut mismatches,
            &mut diags,
        );
        verify_pin_file_entries(
            pf,
            &hash_by_unit,
            prelude_unit.as_ref(),
            dep_byte_hashes,
            &mut tampered_deps,
            &mut mismatches,
        );
    }
    for u in &metas {
        verify_unit_inline_pins(
            u,
            &hash_by_unit,
            &tampered_deps,
            interner,
            verify_pins,
            &mut mismatches,
            &mut diags,
        );
    }
    if verify_pins && let Some(pf) = &preloaded.parsed {
        check_missing_strict_entries(
            pf,
            &hash_by_unit,
            prelude_unit.as_ref(),
            dep_byte_hashes,
            &mut mismatches,
        );
    }
    for mm in &mismatches {
        diags.push(pin_mismatch_to_doc(mm));
    }
    for doc in diags {
        diagnostics.push(doc);
    }
    mismatches
}
