//! Zero-`#ifdef` `variants = "..."` target-directory resolver, path-traversal
//! & symlink-escape guard, interface parity verifier, and combined manifest
//! BLAKE3 lock digest (`design/05-06 §10.2`, `R7-03a/foreign-call`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use zed_hash::{Digest, Domain, Hasher};

use super::error::FfiCallError;

/// Framed BLAKE3 domain tag for [`compute_variant_manifest_digest`].
pub const VARIANT_MANIFEST_HASH_DOMAIN: &str = "zed.codegen.ffi_call.variant_manifest.v1";

/// Single target -> relative variant directory mapping parsed from `variants = "..."`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct VariantMapping {
    /// Target key (e.g. `"x86_64-linux"`, `"aarch64-macos"`, `"wasm32"`).
    pub target: String,
    /// Validated relative directory path under the package root (e.g. `"linux"`, `"os/linux"`).
    pub rel_dir: String,
}

/// Parsed, duplicate-free `variants = "..."` mapping table supporting zero-allocation
/// target lookup.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct VariantTable {
    entries: Vec<VariantMapping>,
}

impl VariantTable {
    /// Returns the number of mapped target entries.
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` iff no target mappings are present.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Returns all entries in canonical sorted `target` order.
    #[must_use]
    pub fn entries(&self) -> &[VariantMapping] {
        &self.entries
    }

    /// Zero-allocation `O(log N)` lookup of the relative variant directory for `target`.
    #[must_use]
    pub fn lookup(&self, target: &str) -> Option<&str> {
        let idx = self
            .entries
            .binary_search_by(|m| m.target.as_str().cmp(target))
            .ok()?;
        Some(self.entries[idx].rel_dir.as_str())
    }
}

/// Typed module export signature audited across variant directories (`design/05-06 §10.2(1)`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct VariantExportSig {
    /// Exported symbol or declaration name.
    pub name: String,
    /// Canonical ABI/type signature fingerprint (e.g. `Digest` or normalized type signature).
    pub signature_hash: Digest,
}

/// Successfully resolved and sandbox-verified variant directory on disk.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedVariant {
    /// Target key resolved.
    pub target: String,
    /// Validated normalized relative directory string.
    pub rel_dir: String,
    /// Canonical absolute path verified to reside strictly inside `canonical_root`.
    pub canonical_dir: PathBuf,
}

/// Parses a `variants = "x86_64-linux = linux, ...;"` manifest clause (or inner
/// mapping string) into a validated, duplicate-free [`VariantTable`].
///
/// Strictly rejects malformed pairs, invalid target tokens, duplicate targets,
/// and path traversal attempts (`..`, absolute paths, drive prefixes, `\`, NUL).
pub fn parse_variants_spec(raw: &str) -> Result<VariantTable, FfiCallError> {
    let inner = strip_variants_wrapper(raw)?;
    let trimmed = inner.trim().trim_end_matches(';').trim();
    if trimmed.is_empty() {
        return Err(FfiCallError::MalformedVariantsSpec(
            "variants mapping cannot be empty".to_owned(),
        ));
    }

    let mut map: BTreeMap<String, String> = BTreeMap::new();
    for raw_pair in trimmed.split(',') {
        let pair = raw_pair.trim();
        if pair.is_empty() {
            return Err(FfiCallError::MalformedVariantsSpec(
                "empty entry or trailing comma in variants mapping".to_owned(),
            ));
        }
        let Some((lhs, rhs)) = pair.split_once('=') else {
            return Err(FfiCallError::MalformedVariantsSpec(format!(
                "expected `<target> = <dir>`, got `{pair}`"
            )));
        };
        if rhs.contains('=') {
            return Err(FfiCallError::MalformedVariantsSpec(format!(
                "unexpected extra `=` in `{pair}`"
            )));
        }
        let target = lhs.trim();
        let rel_dir = rhs.trim();
        if !is_valid_target_key(target) {
            return Err(FfiCallError::InvalidIdentifier {
                field: "variant_target",
                value: target.to_owned(),
            });
        }
        validate_relative_variant_path(rel_dir)?;
        if map.contains_key(target) {
            return Err(FfiCallError::DuplicateTargetVariant {
                target: target.to_owned(),
            });
        }
        map.insert(target.to_owned(), rel_dir.to_owned());
    }

    let entries = map
        .into_iter()
        .map(|(target, rel_dir)| VariantMapping { target, rel_dir })
        .collect();
    Ok(VariantTable { entries })
}

/// Serializes `table` back into canonical `variants = "...;"` manifest syntax.
#[must_use]
pub fn format_variants_spec(table: &VariantTable) -> String {
    let mut out = String::from("variants = \"");
    for (i, m) in table.entries.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        let _ = write!(out, "{} = {}", m.target, m.rel_dir);
    }
    out.push_str(";\";");
    out
}

/// Resolves `target`'s variant directory inside `pkg_root`, rejecting unknown
/// targets, missing directories, non-directories, symlink components, and any
/// canonical escape outside `pkg_root`.
pub fn resolve_variant_dir(
    pkg_root: &Path,
    table: &VariantTable,
    target: &str,
) -> Result<ResolvedVariant, FfiCallError> {
    let Some(rel_dir) = table.lookup(target) else {
        return Err(FfiCallError::UnknownTargetVariant {
            target: target.to_owned(),
        });
    };
    validate_relative_variant_path(rel_dir)?;

    let canonical_root = match fs::canonicalize(pkg_root) {
        Ok(p) => p,
        Err(_) => {
            return Err(FfiCallError::InvalidVariantDirectory {
                path: pkg_root.display().to_string(),
            });
        }
    };
    if !canonical_root.is_dir() {
        return Err(FfiCallError::InvalidVariantDirectory {
            path: pkg_root.display().to_string(),
        });
    }

    // Walk component-by-component with `symlink_metadata` so ANY symlink along
    // the variant path is rejected fail-closed before resolution.
    let mut cursor = canonical_root.clone();
    for seg in rel_dir.split('/') {
        cursor.push(seg);
        let meta = match fs::symlink_metadata(&cursor) {
            Ok(m) => m,
            Err(_) => {
                return Err(FfiCallError::InvalidVariantDirectory {
                    path: rel_dir.to_owned(),
                });
            }
        };
        if meta.file_type().is_symlink() {
            return Err(FfiCallError::SymlinkEscape {
                path: rel_dir.to_owned(),
            });
        }
        if !meta.is_dir() {
            return Err(FfiCallError::InvalidVariantDirectory {
                path: rel_dir.to_owned(),
            });
        }
    }

    let canonical_dir = match fs::canonicalize(&cursor) {
        Ok(p) => p,
        Err(_) => {
            return Err(FfiCallError::InvalidVariantDirectory {
                path: rel_dir.to_owned(),
            });
        }
    };
    if !canonical_dir.starts_with(&canonical_root) || canonical_dir == canonical_root {
        return Err(FfiCallError::SymlinkEscape {
            path: rel_dir.to_owned(),
        });
    }

    Ok(ResolvedVariant {
        target: target.to_owned(),
        rel_dir: rel_dir.to_owned(),
        canonical_dir,
    })
}

/// Verifies that `variant_exports` exposes the exact typed interface required by
/// `required_exports` (`design/05-06 §10.2(1)`): no missing exports, no signature
/// drift, and no undeclared extra public exports.
pub fn verify_variant_interface_parity(
    variant_label: &str,
    required_exports: &[VariantExportSig],
    variant_exports: &[VariantExportSig],
) -> Result<(), FfiCallError> {
    let mut req_map: BTreeMap<&str, Digest> = BTreeMap::new();
    for item in required_exports {
        if req_map
            .insert(item.name.as_str(), item.signature_hash)
            .is_some()
        {
            return Err(FfiCallError::VariantInterfaceMismatch {
                variant: variant_label.to_owned(),
                symbol: item.name.clone(),
                detail: "duplicate export declaration in required root interface".to_owned(),
            });
        }
    }
    let mut var_map: BTreeMap<&str, Digest> = BTreeMap::new();
    for item in variant_exports {
        if var_map
            .insert(item.name.as_str(), item.signature_hash)
            .is_some()
        {
            return Err(FfiCallError::VariantInterfaceMismatch {
                variant: variant_label.to_owned(),
                symbol: item.name.clone(),
                detail: "duplicate export declaration in variant directory".to_owned(),
            });
        }
    }

    for (name, expected_hash) in &req_map {
        let Some(actual_hash) = var_map.get(name) else {
            return Err(FfiCallError::VariantInterfaceMismatch {
                variant: variant_label.to_owned(),
                symbol: (*name).to_owned(),
                detail: "required root export missing from variant directory".to_owned(),
            });
        };
        if actual_hash != expected_hash {
            return Err(FfiCallError::VariantInterfaceMismatch {
                variant: variant_label.to_owned(),
                symbol: (*name).to_owned(),
                detail: format!(
                    "signature hash mismatch: expected {}, got {}",
                    expected_hash.to_hex(),
                    actual_hash.to_hex()
                ),
            });
        }
    }
    for name in var_map.keys() {
        if !req_map.contains_key(name) {
            return Err(FfiCallError::VariantInterfaceMismatch {
                variant: variant_label.to_owned(),
                symbol: (*name).to_owned(),
                detail: "undeclared extra export not present in root interface".to_owned(),
            });
        }
    }
    Ok(())
}

/// Computes the combined deterministic manifest lock digest
/// `BLAKE3(root_manifest || variant_manifest)` scoped to `target` (`design/05-06 §10.2(2)`).
#[must_use]
pub fn compute_variant_manifest_digest(
    target: &str,
    root_manifest_bytes: &[u8],
    variant_manifest_bytes: &[u8],
) -> Digest {
    let mut h = Hasher::new(Domain::Module);
    h.write_str(VARIANT_MANIFEST_HASH_DOMAIN);
    h.write_str(target);
    h.write_bytes(root_manifest_bytes);
    h.write_bytes(variant_manifest_bytes);
    h.finish()
}

fn strip_variants_wrapper(raw: &str) -> Result<&str, FfiCallError> {
    let trimmed = raw.trim();
    if let Some(rest) = trimmed.strip_prefix("variants") {
        let after_eq = rest.trim_start();
        let Some(rhs) = after_eq.strip_prefix('=') else {
            return Err(FfiCallError::MalformedVariantsSpec(
                "expected `=` after `variants`".to_owned(),
            ));
        };
        let rhs = rhs.trim().trim_end_matches(';').trim();
        let Some(unquoted) = rhs.strip_prefix('"').and_then(|s| s.strip_suffix('"')) else {
            return Err(FfiCallError::MalformedVariantsSpec(
                "expected double-quoted string for `variants = \"...\"`".to_owned(),
            ));
        };
        return Ok(unquoted);
    }
    Ok(trimmed)
}

fn is_valid_target_key(raw: &str) -> bool {
    let bytes = raw.as_bytes();
    if bytes.is_empty() || !bytes[0].is_ascii_alphanumeric() {
        return false;
    }
    bytes
        .iter()
        .all(|&b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_' || b == b'-')
}

fn validate_relative_variant_path(raw: &str) -> Result<(), FfiCallError> {
    if raw.is_empty() {
        return Err(FfiCallError::PathTraversal {
            path: raw.to_owned(),
            reason: "empty variant directory path",
        });
    }
    if raw.contains('\0') || raw.bytes().any(|b| b < 0x20) {
        return Err(FfiCallError::PathTraversal {
            path: raw.to_owned(),
            reason: "control or NUL byte forbidden in variant path",
        });
    }
    if raw.contains('\\') {
        return Err(FfiCallError::PathTraversal {
            path: raw.to_owned(),
            reason: "backslash path separator forbidden",
        });
    }
    if raw.starts_with('/') {
        return Err(FfiCallError::PathTraversal {
            path: raw.to_owned(),
            reason: "absolute path forbidden",
        });
    }
    if raw.len() >= 2 && raw.as_bytes()[1] == b':' {
        return Err(FfiCallError::PathTraversal {
            path: raw.to_owned(),
            reason: "drive-letter prefix forbidden",
        });
    }
    for seg in raw.split('/') {
        if seg.is_empty() || seg == "." || seg == ".." {
            return Err(FfiCallError::PathTraversal {
                path: raw.to_owned(),
                reason: "empty, `.`, or `..` path segment forbidden",
            });
        }
    }
    Ok(())
}
