//! Framed BLAKE3 `@hash` / `zed.pins` lockfile verification, dependency byte-tree
//! collection, and lossless in-place source pin splicing (`R2-03` `hash-pins`).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

use zed_diag::DiagDoc;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_resolve::{
    ByteEntryKind, PackageByteEntry, PinEntry, PinFile, PinKind, PinMismatch, PinSource,
    extract_all_imports_from_ast, format_dotted_path, hash_package_byte_entries,
    parse_strict_lowercase_hex, unescape_zed_string,
};
use zed_span::{BytePos, FileId, SourceMap, Span};
use zed_syntax::ast::{AstArena, DeclId};

use crate::pin_ops_diamond::verify_hash_scoped_lockfile_entries;
use crate::pin_workflow::{check_missing_strict_entries, record_missing_lockfile_pins};
use crate::workspace_diags::{pin_mismatch_to_doc, pin_parse_error_to_doc};
use crate::workspace_fs::apply_non_overlapping_edits;
use crate::{DriverError, io_err};

pub use crate::pin_ops_diamond::{
    DepPurity, DiamondDepSpec, DiamondPinError, DiamondPinIndex, DiamondPinResolution,
    HASH_QUALIFIER_LEN, HashScopedPinKey, ResolvedDiamondPin, emit_canonical_diamond_pins,
    parse_and_validate_diamond_pins, resolve_diamond_pins,
};

/// Summary produced by [`crate::pin_workspace`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinReport {
    /// Path to the `zed.pins` lockfile at the package root.
    pub pins_path: PathBuf,
    /// Canonical entries present in `zed.pins` after pinning/verification.
    pub entries: Vec<PinEntry>,
    /// Source files whose inline `@hash("...")` annotations were updated on disk.
    pub updated_files: Vec<PathBuf>,
    /// Whether `zed.pins` itself was created or modified on disk.
    pub pins_file_changed: bool,
    /// Detected pin mismatches (empty on success).
    pub mismatches: Vec<PinMismatch>,
}

/// Summary of one loaded unit needed by pin verification and rewriting.
pub(crate) struct UnitPinMeta<'a> {
    pub(crate) dotted: &'a str,
    pub(crate) file_id: FileId,
    pub(crate) source: &'a str,
    pub(crate) arena: &'a AstArena,
    pub(crate) top_decls: &'a [DeclId],
    pub(crate) export_address: Digest,
    pub(crate) is_prelude: bool,
}

/// Collects all files and symbolic links under `pkg_root` iteratively (zero
/// native recursion), skipping nested sub-packages that hold their own
/// `zed.manifest` and omitting empty directories.
pub fn collect_package_byte_entries(pkg_root: &Path) -> Result<Vec<PackageByteEntry>, DriverError> {
    let mut entries = Vec::new();
    let mut stack = vec![pkg_root.to_path_buf()];

    while let Some(dir) = stack.pop() {
        let mut children: Vec<PathBuf> = fs::read_dir(&dir)
            .and_then(|rd| rd.map(|e| e.map(|d| d.path())).collect())
            .map_err(io_err)?;
        children.sort();
        for child in children {
            let meta = fs::symlink_metadata(&child).map_err(io_err)?;
            let ft = meta.file_type();
            if ft.is_symlink() {
                let target = fs::read_link(&child).map_err(io_err)?;
                let rel_path = slash_rel_path(pkg_root, &child);
                entries.push(PackageByteEntry {
                    rel_path,
                    kind: ByteEntryKind::Symlink,
                    content: target.to_string_lossy().into_owned().into_bytes(),
                });
            } else if ft.is_dir() {
                if child.join("zed.manifest").is_file() {
                    continue;
                }
                stack.push(child);
            } else if ft.is_file() {
                let rel_path = slash_rel_path(pkg_root, &child);
                let content = fs::read(&child).map_err(io_err)?;
                entries.push(PackageByteEntry {
                    rel_path,
                    kind: ByteEntryKind::File,
                    content,
                });
            }
        }
    }
    Ok(entries)
}

/// Computes the canonical framed BLAKE3-256 byte-tree digest of a package root directory.
pub fn compute_package_bytes_digest(pkg_root: &Path) -> Result<Digest, DriverError> {
    let entries = collect_package_byte_entries(pkg_root)?;
    Ok(hash_package_byte_entries(&entries))
}

fn slash_rel_path(root: &Path, full: &Path) -> String {
    let rel = full.strip_prefix(root).unwrap_or(full);
    let mut parts = Vec::new();
    for comp in rel.components() {
        parts.push(comp.as_os_str().to_string_lossy().into_owned());
    }
    parts.join("/")
}

/// Losslessly splices inline `@hash("<64-hex>")` annotations onto unpinned
/// `import` statements (or updates existing `@hash("...")` literals when
/// `repin == true`) in a single `O(n)` linear pass, preserving every byte and
/// line ending (`\r\n`, `\r`, `\n`) outside edited import spans.
#[must_use]
pub fn splice_inline_hash_pins(
    source: &str,
    arena: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
    target_hashes: &BTreeMap<String, Digest>,
    repin: bool,
) -> (String, usize) {
    let imports = extract_all_imports_from_ast(arena, top_decls);
    let mut edits: Vec<(usize, usize, String)> = Vec::new();

    for spec in &imports {
        let dotted = format_dotted_path(&spec.path, interner);
        let Some(&digest) = target_hashes.get(&dotted) else {
            continue;
        };
        let hex = digest.to_hex();
        let start = spec.span.start.as_usize();
        let end = spec.span.end.as_usize();
        let Some(slice) = source.get(start..end) else {
            continue;
        };
        if let Some(existing_sym) = spec.pin {
            if !repin {
                continue;
            }
            let current_hex = unescape_zed_string(interner.resolve_or_empty(existing_sym))
                .ok()
                .and_then(|s| parse_strict_lowercase_hex(&s));
            if current_hex == Some(digest) {
                continue;
            }
            if let Some((lit_s, lit_e)) = find_hash_literal_span(slice, start) {
                edits.push((lit_s, lit_e, format!("\"{hex}\"")));
            }
        } else if let Some(semi_rel) = slice.rfind(';') {
            let pos = start + semi_rel;
            edits.push((pos, pos, format!(" @hash(\"{hex}\")")));
        }
    }

    let count = edits.len();
    (apply_non_overlapping_edits(source, edits), count)
}

/// Locates the quoted `"..."` byte range inside an import's `@hash("...")` clause.
pub(crate) fn find_hash_literal_span(
    import_slice: &str,
    base_offset: usize,
) -> Option<(usize, usize)> {
    let at_pos = import_slice.rfind('@')?;
    let tail = &import_slice[at_pos..];
    let q1_rel = tail.find('"')?;
    let after_q1 = &tail[q1_rel + 1..];
    let q2_rel = after_q1.find('"')?;
    let abs_start = base_offset + at_pos + q1_rel;
    let abs_end = abs_start + 1 + q2_rel + 1;
    Some((abs_start, abs_end))
}

/// Verifies dependency byte pins, `zed.pins` entries, and inline `@hash("...")`
/// import annotations across all loaded units.
pub(crate) fn verify_workspace_pins(
    package_root: Option<&Path>,
    units: &[UnitPinMeta<'_>],
    dep_roots: &BTreeMap<String, PathBuf>,
    interner: &Interner,
    sources: &mut SourceMap,
    strict_verify_pins: bool,
) -> Result<(Vec<PinMismatch>, Vec<DiagDoc>), DriverError> {
    let mut mismatches = Vec::new();
    let mut diags = Vec::new();

    let mut hash_by_unit: BTreeMap<String, Digest> = BTreeMap::new();
    let mut prelude_unit: Option<(String, Digest)> = None;
    for u in units {
        hash_by_unit.insert(u.dotted.to_owned(), u.export_address);
        if u.is_prelude {
            prelude_unit = Some((u.dotted.to_owned(), u.export_address));
        }
    }
    let mut dep_byte_hashes: BTreeMap<String, Digest> = BTreeMap::new();
    for (dep_name, dep_root) in dep_roots {
        dep_byte_hashes.insert(dep_name.clone(), compute_package_bytes_digest(dep_root)?);
    }

    let mut tampered_deps: BTreeSet<String> = BTreeSet::new();
    let parsed_pin_file = verify_lockfile_if_present(
        package_root,
        &hash_by_unit,
        prelude_unit.as_ref(),
        &dep_byte_hashes,
        sources,
        strict_verify_pins,
        &mut tampered_deps,
        &mut mismatches,
        &mut diags,
    )?;

    for u in units {
        verify_unit_inline_pins(
            u,
            &hash_by_unit,
            &tampered_deps,
            interner,
            strict_verify_pins,
            &mut mismatches,
            &mut diags,
        );
    }
    if strict_verify_pins && let Some(pf) = &parsed_pin_file {
        check_missing_strict_entries(
            pf,
            &hash_by_unit,
            prelude_unit.as_ref(),
            &dep_byte_hashes,
            &mut mismatches,
        );
    }
    for mm in &mismatches {
        diags.push(pin_mismatch_to_doc(mm));
    }
    Ok((mismatches, diags))
}

#[expect(
    clippy::too_many_arguments,
    reason = "lockfile verifier loads zed.pins, validates entries, and records parse or mismatch diagnostics"
)]
fn verify_lockfile_if_present(
    package_root: Option<&Path>,
    hash_by_unit: &BTreeMap<String, Digest>,
    prelude_unit: Option<&(String, Digest)>,
    dep_byte_hashes: &BTreeMap<String, Digest>,
    sources: &mut SourceMap,
    strict_verify_pins: bool,
    tampered_deps: &mut BTreeSet<String>,
    mismatches: &mut Vec<PinMismatch>,
    diags: &mut Vec<DiagDoc>,
) -> Result<Option<PinFile>, DriverError> {
    let Some(root) = package_root else {
        return Ok(None);
    };
    let pins_path = root.join("zed.pins");
    if !pins_path.is_file() {
        if strict_verify_pins {
            record_missing_lockfile_pins(hash_by_unit, prelude_unit, dep_byte_hashes, mismatches);
        }
        return Ok(None);
    }
    let text = fs::read_to_string(&pins_path).map_err(io_err)?;
    let pins_fid = sources
        .add_file_raw(pins_path.display().to_string(), &text)
        .map_err(io_err)?;
    match PinFile::parse(pins_fid, &text) {
        Ok(pf) => {
            verify_hash_scoped_lockfile_entries(
                &pf,
                dep_byte_hashes,
                tampered_deps,
                mismatches,
                diags,
            );
            verify_pin_file_entries(
                &pf,
                hash_by_unit,
                prelude_unit,
                dep_byte_hashes,
                tampered_deps,
                mismatches,
            );
            Ok(Some(pf))
        }
        Err(errs) => {
            for err in &errs {
                diags.push(pin_parse_error_to_doc(err));
            }
            Ok(None)
        }
    }
}

fn verify_pin_file_entries(
    pf: &PinFile,
    hash_by_unit: &BTreeMap<String, Digest>,
    prelude_unit: Option<&(String, Digest)>,
    dep_byte_hashes: &BTreeMap<String, Digest>,
    tampered_deps: &mut BTreeSet<String>,
    mismatches: &mut Vec<PinMismatch>,
) {
    // Pass 1: check dependency byte pins first so byte tampering stops before `@hash` checks.
    for entry in &pf.entries {
        if entry.kind == PinKind::Bytes
            && let Some(&actual) = dep_byte_hashes.get(&entry.key)
            && actual != entry.digest
        {
            tampered_deps.insert(entry.key.clone());
            mismatches.push(PinMismatch {
                kind: PinKind::Bytes,
                key: entry.key.clone(),
                expected: Some(entry.digest),
                actual,
                span: entry.span,
                source: PinSource::PinFile,
            });
        }
    }

    // Pass 2: check `unit` and `prelude` pins.
    for entry in &pf.entries {
        match entry.kind {
            PinKind::Unit => {
                if is_under_tampered_dep(&entry.key, tampered_deps) {
                    continue;
                }
                if let Some(&actual) = hash_by_unit.get(&entry.key)
                    && actual != entry.digest
                {
                    mismatches.push(PinMismatch {
                        kind: PinKind::Unit,
                        key: entry.key.clone(),
                        expected: Some(entry.digest),
                        actual,
                        span: entry.span,
                        source: PinSource::PinFile,
                    });
                }
            }
            PinKind::Prelude => {
                if let Some((pkey, actual)) = prelude_unit
                    && pkey == &entry.key
                    && *actual != entry.digest
                {
                    mismatches.push(PinMismatch {
                        kind: PinKind::Prelude,
                        key: entry.key.clone(),
                        expected: Some(entry.digest),
                        actual: *actual,
                        span: entry.span,
                        source: PinSource::PinFile,
                    });
                }
            }
            PinKind::Bytes | PinKind::File | PinKind::Unknown(_) => {}
        }
    }
}

fn verify_unit_inline_pins(
    u: &UnitPinMeta<'_>,
    hash_by_unit: &BTreeMap<String, Digest>,
    tampered_deps: &BTreeSet<String>,
    interner: &Interner,
    strict_verify_pins: bool,
    mismatches: &mut Vec<PinMismatch>,
    diags: &mut Vec<DiagDoc>,
) {
    for spec in extract_all_imports_from_ast(u.arena, u.top_decls) {
        let key = format_dotted_path(&spec.path, interner);
        if is_under_tampered_dep(&key, tampered_deps) {
            continue;
        }
        let Some(&actual) = hash_by_unit.get(&key) else {
            continue;
        };
        if let Some(pin_sym) = spec.pin {
            let raw = interner.resolve_or_empty(pin_sym);
            let lit_span = inline_pin_literal_span(u.file_id, u.source, spec.span);
            let parsed = unescape_zed_string(raw)
                .ok()
                .and_then(|s| parse_strict_lowercase_hex(&s));
            match parsed {
                None => {
                    diags.push(DiagDoc::error(
                        "E_PIN_DIGEST",
                        lit_span,
                        format!(
                            "malformed `@hash` digest {raw} on `import {key}` (expected 64 lowercase hex digits)"
                        ),
                    ));
                }
                Some(expected) if expected != actual => {
                    mismatches.push(PinMismatch {
                        kind: PinKind::Unit,
                        key,
                        expected: Some(expected),
                        actual,
                        span: lit_span,
                        source: PinSource::InlineImport,
                    });
                }
                Some(_) => {}
            }
        } else if strict_verify_pins {
            mismatches.push(PinMismatch {
                kind: PinKind::Unit,
                key,
                expected: None,
                actual,
                span: spec.span,
                source: PinSource::InlineImport,
            });
        }
    }
}

fn inline_pin_literal_span(file_id: FileId, source: &str, import_span: Span) -> Span {
    let start = import_span.start.as_usize();
    let end = import_span.end.as_usize();
    if let Some(slice) = source.get(start..end)
        && let Some((ls, le)) = find_hash_literal_span(slice, start)
    {
        return Span::new(
            file_id,
            BytePos(u32::try_from(ls).unwrap_or(u32::MAX)),
            BytePos(u32::try_from(le).unwrap_or(u32::MAX)),
        );
    }
    import_span
}

fn is_under_tampered_dep(unit_key: &str, tampered_deps: &BTreeSet<String>) -> bool {
    if tampered_deps.is_empty() {
        return false;
    }
    if tampered_deps.contains(unit_key) {
        return true;
    }
    for (dot_idx, _) in unit_key.match_indices('.') {
        if tampered_deps.contains(&unit_key[..dot_idx]) {
            return true;
        }
    }
    false
}

pub(crate) fn verify_loaded_unit_pins(
    package_root: Option<&Path>,
    units: &[crate::workspace_loader::LoadedUnit],
    dep_roots: &BTreeMap<String, PathBuf>,
    interner: &Interner,
    sources: &mut SourceMap,
    verify_pins: bool,
    diagnostics: &mut zed_diag::DiagBag,
) -> Result<Vec<PinMismatch>, DriverError> {
    let pin_metas: Vec<UnitPinMeta<'_>> = units
        .iter()
        .map(|u| UnitPinMeta {
            dotted: &u.dotted,
            file_id: u.file_id,
            source: &u.source,
            arena: &u.parsed.arena,
            top_decls: &u.parsed.top_decls,
            export_address: u.export_address,
            is_prelude: u.is_prelude,
        })
        .collect();
    let (pin_mismatches, pin_diags) = verify_workspace_pins(
        package_root,
        &pin_metas,
        dep_roots,
        interner,
        sources,
        verify_pins,
    )?;
    for doc in pin_diags {
        diagnostics.push(doc);
    }
    Ok(pin_mismatches)
}

#[cfg(test)]
#[path = "pin_ops_tests.rs"]
mod tests;
