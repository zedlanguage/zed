//! Hash-scoped coexisting pure transitive dependency pins (`bytes <hex> <pkg>@<hash8>`)
//! for `zed.pins` parsing, canonical emission, verification, and diamond coexistence
//! resolution (`R9-02c/ecosys-audit`, `design/03-06 §6.11`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use zed_diag::DiagDoc;
use zed_hash::Digest;
use zed_resolve::{PinEntry, PinFile, PinKind, PinMismatch, PinSource};
use zed_span::FileId;

pub use crate::pin_ops_diamond_model::{
    DepPurity, DiamondDepSpec, DiamondPinError, DiamondPinIndex, DiamondPinResolution,
    HASH_QUALIFIER_LEN, HashScopedPinKey, ResolvedDiamondPin,
};
use crate::pin_ops_diamond_model::{digest_prefix8, validate_package_name};

/// Validates a single [`PinEntry`] if its key contains `@`.
pub fn validate_hash_scoped_entry(
    entry: &PinEntry,
) -> Result<Option<HashScopedPinKey>, DiamondPinError> {
    if !entry.key.contains('@') {
        return Ok(None);
    }
    let scoped = HashScopedPinKey::parse(&entry.key)?;
    if !scoped.matches_digest(entry.digest) {
        return Err(DiamondPinError::QualifierDigestMismatch {
            key: entry.key.clone(),
            expected_prefix: digest_prefix8(entry.digest),
            actual_prefix: scoped.hash8().to_owned(),
        });
    }
    Ok(Some(scoped))
}

/// Parses `zed.pins` text in `O(N)` and validates every `<pkg>@<hash8>` entry fail-closed.
pub fn parse_and_validate_diamond_pins(
    file_id: FileId,
    text: &str,
) -> Result<PinFile, DiamondPinError> {
    let pf = PinFile::parse(file_id, text).map_err(DiamondPinError::PinParse)?;
    for entry in &pf.entries {
        if entry.kind == PinKind::Bytes {
            let _ = validate_hash_scoped_entry(entry)?;
        }
    }
    Ok(pf)
}

/// Validates diamond purity constraints and emits canonical `zed.pins` text in `O(N log N)`.
pub fn emit_canonical_diamond_pins(
    deps: &[DiamondDepSpec],
    existing: Option<&PinFile>,
) -> Result<String, DiamondPinError> {
    let grouped = group_and_validate_diamond_deps(deps)?;
    let mut pf = existing.cloned().unwrap_or_default();
    let mut updates = Vec::with_capacity(deps.len());
    for (pkg, versions) in &grouped {
        for &digest in versions.keys() {
            let scoped = HashScopedPinKey::from_package_and_digest(pkg, digest)?;
            updates.push((PinKind::Bytes, scoped.canonical_key(), digest));
        }
    }
    pf.upsert_many(updates);
    Ok(pf.format_canonical())
}

/// Verifies all transitive dependencies against `pins`, allowing coexisting pure
/// diamond versions while failing closed on mismatch or ambient-capability conflicts.
pub fn resolve_diamond_pins(
    pins: &PinFile,
    deps: &[DiamondDepSpec],
) -> Result<DiamondPinResolution, DiamondPinError> {
    for entry in &pins.entries {
        if entry.kind == PinKind::Bytes {
            let _ = validate_hash_scoped_entry(entry)?;
        }
    }
    let idx = DiamondPinIndex::from_pin_file(pins);
    let grouped = group_and_validate_diamond_deps(deps)?;
    let mut resolved = Vec::new();
    let mut coexisting_packages = BTreeMap::new();
    for (pkg, versions) in &grouped {
        let is_diamond = versions.len() >= 2;
        let mut scoped_keys = Vec::with_capacity(versions.len());
        for &digest in versions.keys() {
            let scoped = HashScopedPinKey::from_package_and_digest(pkg, digest)?;
            let canonical_key = scoped.canonical_key();
            let (matched_key, expected) = if let Some(d) = idx.lookup_bytes(&canonical_key) {
                (canonical_key.clone(), d)
            } else if !is_diamond && let Some(d) = idx.lookup_bytes(pkg) {
                ((*pkg).to_owned(), d)
            } else {
                return Err(DiamondPinError::UnpinnedDependency { key: canonical_key });
            };
            if expected != digest {
                return Err(DiamondPinError::DigestMismatch {
                    key: matched_key,
                    expected,
                    actual: digest,
                });
            }
            scoped_keys.push(canonical_key);
            resolved.push(ResolvedDiamondPin {
                scoped_key: scoped,
                digest,
                matched_lockfile_key: matched_key,
                is_coexisting_diamond: is_diamond,
            });
        }
        if is_diamond {
            scoped_keys.sort();
            coexisting_packages.insert((*pkg).to_owned(), scoped_keys);
        }
    }
    resolved.sort_by(|a, b| a.scoped_key.cmp(&b.scoped_key));
    Ok(DiamondPinResolution {
        resolved,
        coexisting_packages,
    })
}

pub(crate) fn verify_hash_scoped_lockfile_entries(
    pf: &PinFile,
    dep_byte_hashes: &BTreeMap<String, Digest>,
    tampered_deps: &mut BTreeSet<String>,
    mismatches: &mut Vec<PinMismatch>,
    diags: &mut Vec<DiagDoc>,
) {
    let mut pkg_status: BTreeMap<String, (Digest, bool, Option<&PinEntry>)> = BTreeMap::new();
    for entry in &pf.entries {
        if entry.kind != PinKind::Bytes || !entry.key.contains('@') {
            continue;
        }
        match validate_hash_scoped_entry(entry) {
            Ok(Some(scoped)) => {
                if !dep_byte_hashes.contains_key(&entry.key)
                    && let Some(&actual) = dep_byte_hashes.get(scoped.package())
                {
                    let state = pkg_status
                        .entry(scoped.package().to_owned())
                        .or_insert((actual, false, None));
                    if actual == entry.digest {
                        state.1 = true;
                    } else if state.2.is_none() {
                        state.2 = Some(entry);
                    }
                }
            }
            Ok(None) => {}
            Err(err) => diags.push(DiagDoc::error("E_PIN_DIGEST", entry.span, err.to_string())),
        }
    }
    for (pkg, (actual, matched_any, first_unmatched)) in pkg_status {
        if !matched_any && let Some(entry) = first_unmatched {
            tampered_deps.insert(pkg);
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
}

fn group_and_validate_diamond_deps<'a>(
    deps: &'a [DiamondDepSpec],
) -> Result<BTreeMap<&'a str, BTreeMap<Digest, DepPurity>>, DiamondPinError> {
    let mut grouped: BTreeMap<&'a str, BTreeMap<Digest, DepPurity>> = BTreeMap::new();
    for dep in deps {
        validate_package_name(&dep.package, &dep.package)?;
        grouped
            .entry(dep.package.as_str())
            .or_default()
            .entry(dep.digest)
            .and_modify(|p| p.merge(&dep.purity))
            .or_insert_with(|| dep.purity.clone());
    }
    for (pkg, versions) in &grouped {
        if versions.len() < 2 {
            continue;
        }
        let mut caps: Vec<String> = versions
            .values()
            .filter(|p| !p.is_pure())
            .flat_map(DepPurity::capability_labels)
            .collect();
        if !caps.is_empty() {
            caps.sort();
            caps.dedup();
            let mut ver_keys: Vec<String> = versions
                .keys()
                .map(|&d| format!("{pkg}@{}", digest_prefix8(d)))
                .collect();
            ver_keys.sort();
            return Err(DiamondPinError::AmbientCapabilityDiamondConflict {
                package: (*pkg).to_owned(),
                versions: ver_keys,
                capabilities: caps,
            });
        }
    }
    Ok(grouped)
}

#[cfg(test)]
#[path = "pin_ops_diamond_tests.rs"]
mod tests;
