//! Binary-level FFI static constructor/destructor ban and deterministic `-MMD`
//! transitive C-header dependency pinning (`docs/TODO.md §10.2`).
//!
//! Unifies:
//! 1. Fail-closed binary inspection of ELF `.init_array`/`.preinit_array`/`.ctors`/
//!    `.fini_array`/`.dtors` + `DT_INIT*`, Mach-O `__mod_init_func`/`__mod_term_func`/
//!    `LC_ROUTINES_64`, PE/COFF `.CRT$XC*`/`.CRT$XI*`/TLS callbacks, and Unix `ar`
//!    archives (blocking load-time capability escapes unless `isolate: true` or
//!    explicitly waived in `zed.manifest`).
//! 2. Deterministic `-MMD` Makefile depfile parsing and BLAKE3-256 transitive C-header
//!    pinning (`HeaderPinManifest`), failing closed on missing, added, removed, or
//!    silently modified transitive `#include` headers.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use thiserror::Error;
use zed_hash::{Domain, Hasher};

pub use crate::ffi_call::FfiCallError;
pub use crate::ffi_call::ctor_audit::{
    BinaryFormat, CtorAuditPolicy, CtorAuditReport, CtorFinding, CtorHookKind,
    audit_ffi_library_bytes, audit_ffi_library_path,
};

const HEADER_PIN_DOMAIN: &str = "zed.ffi.header_pin.v1";

/// One pinned transitive C header recorded from a `-MMD` dependency file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeaderPinEntry {
    /// Canonical path recorded in the `-MMD` depfile.
    pub path: String,
    /// Exact byte length of the header file.
    pub byte_len: u64,
    /// Lowercase 64-char BLAKE3-256 digest of the header bytes.
    pub blake3_hex: String,
}

/// Deterministic transitive C-header pin manifest produced from `-MMD` output.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HeaderPinManifest {
    /// Depfile target label (left-hand side of `:`).
    pub target: String,
    /// Deduplicated, lexicographically sorted header pin entries.
    pub entries: Vec<HeaderPinEntry>,
    /// Domain-separated BLAKE3-256 aggregate digest over `target` and `entries`.
    pub aggregate_blake3_hex: String,
}

/// Fail-closed error returned by `-MMD` transitive header pinning and verification.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum HeaderPinError {
    /// Malformed or empty `-MMD` Makefile dependency file.
    #[error("malformed -MMD depfile: {0}")]
    MalformedDepfile(String),
    /// Failed to read a referenced header or depfile from disk.
    #[error("cannot read `{path}`: {detail}")]
    IoRead {
        /// Path that could not be read.
        path: String,
        /// Underlying OS error string.
        detail: String,
    },
    /// C compiler `-MMD` invocation failed.
    #[error("C preprocessor -MMD invocation failed: {0}")]
    CompilerInvocation(String),
    /// Transitive header set changed (headers added or removed).
    #[error("transitive header set mismatch: missing={missing:?}, unexpected={unexpected:?}")]
    HeaderSetMismatch {
        /// Headers present in pinned manifest but absent in fresh `-MMD` graph.
        missing: Vec<String>,
        /// Headers absent in pinned manifest but present in fresh `-MMD` graph.
        unexpected: Vec<String>,
    },
    /// A pinned transitive header changed content on disk.
    #[error("header digest mismatch for `{path}`: expected {expected}, actual {actual}")]
    DigestMismatch {
        /// Canonical header path.
        path: String,
        /// Expected BLAKE3-256 hex digest.
        expected: String,
        /// Actual BLAKE3-256 hex digest.
        actual: String,
    },
    /// Aggregate manifest digest disagrees with recomputed entries.
    #[error("aggregate header pin mismatch: expected {expected}, actual {actual}")]
    AggregateMismatch {
        /// Expected aggregate BLAKE3-256 hex digest.
        expected: String,
        /// Recomputed aggregate BLAKE3-256 hex digest.
        actual: String,
    },
}

/// Combined error returned by [`audit_ffi_binary_and_headers`].
#[derive(Debug, Error)]
pub enum FfiSecurityAuditError {
    /// Binary-level static constructor/destructor ban rejection or malformed image.
    #[error(transparent)]
    CtorBan(#[from] FfiCallError),
    /// Transitive `-MMD` header pinning or verification failure.
    #[error(transparent)]
    HeaderPin(#[from] HeaderPinError),
}

/// Combined security audit report for a native FFI artifact and its transitive headers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FfiSecurityAuditReport {
    /// Binary-level static constructor/destructor audit report.
    pub binary: CtorAuditReport,
    /// Verified deterministic `-MMD` transitive header pin manifest.
    pub headers: HeaderPinManifest,
}

/// Joins Makefile line continuations (`\\\n` and `\\\r\n`) in a single `O(n)` pass.
fn unfold_continuations(raw: &str) -> String {
    let bytes = raw.as_bytes();
    let mut out = String::with_capacity(bytes.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\\' && i + 1 < bytes.len() && bytes[i + 1] == b'\n' {
            out.push(' ');
            i += 2;
        } else if bytes[i] == b'\\'
            && i + 2 < bytes.len()
            && bytes[i + 1] == b'\r'
            && bytes[i + 2] == b'\n'
        {
            out.push(' ');
            i += 3;
        } else if let Some(ch) = raw[i..].chars().next() {
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out
}

/// Finds the first unescaped `:` separating the Makefile target from prerequisites.
fn find_target_colon(line: &str) -> Option<usize> {
    let bytes = line.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\\' && i + 1 < bytes.len() {
            i += 2;
            continue;
        }
        if bytes[i] == b':' {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Single-pass `O(n)` GNU Make prerequisite tokenizer supporting `\ `, `\#`, `\:`, `\\`, and `$$`.
fn tokenize_prereqs_scan(rhs: &str) -> Result<Vec<String>, HeaderPinError> {
    let mut tokens = Vec::new();
    let mut cur = String::new();
    let mut chars = rhs.chars().peekable();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            let Some(next) = chars.next() else {
                return Err(HeaderPinError::MalformedDepfile(
                    "dangling trailing backslash in depfile".to_owned(),
                ));
            };
            if matches!(next, ' ' | '\t' | '#' | ':' | '\\') {
                cur.push(next);
            } else {
                cur.push('\\');
                cur.push(next);
            }
        } else if ch == '$' && chars.peek() == Some(&'$') {
            let _ = chars.next();
            cur.push('$');
        } else if ch.is_ascii_whitespace() {
            if !cur.is_empty() {
                tokens.push(std::mem::take(&mut cur));
            }
        } else {
            cur.push(ch);
        }
    }
    if !cur.is_empty() {
        tokens.push(cur);
    }
    Ok(tokens)
}

/// Parses a GCC/Clang `-MMD -MF` Makefile dependency file into `(target, sorted_unique_deps)`.
///
/// Runs in `O(n + m log m)` where `n` is the depfile byte length and `m` is the
/// number of transitive dependencies. Fails closed on NUL bytes, missing target `:`,
/// empty targets, dangling escapes, or empty dependency lists.
pub fn parse_mmd_depfile(depfile: &str) -> Result<(String, Vec<String>), HeaderPinError> {
    if depfile.contains('\0') {
        return Err(HeaderPinError::MalformedDepfile(
            "NUL byte in depfile".to_owned(),
        ));
    }
    let unfolded = unfold_continuations(depfile);
    let trimmed = unfolded.trim();
    if trimmed.is_empty() {
        return Err(HeaderPinError::MalformedDepfile("empty depfile".to_owned()));
    }
    let Some(colon) = find_target_colon(trimmed) else {
        return Err(HeaderPinError::MalformedDepfile(
            "missing `:` target separator".to_owned(),
        ));
    };
    let target = trimmed[..colon].trim();
    if target.is_empty() {
        return Err(HeaderPinError::MalformedDepfile(
            "empty target before `:`".to_owned(),
        ));
    }
    let mut raw_deps = tokenize_prereqs_scan(&trimmed[colon + 1..])?;
    raw_deps.sort_unstable();
    raw_deps.dedup();
    if raw_deps.is_empty() {
        return Err(HeaderPinError::MalformedDepfile(
            "depfile lists zero transitive headers".to_owned(),
        ));
    }
    Ok((target.to_owned(), raw_deps))
}

/// Computes the domain-separated BLAKE3-256 aggregate digest over `target` and `entries`.
#[must_use]
pub fn compute_header_pin_aggregate(target: &str, entries: &[HeaderPinEntry]) -> String {
    let mut h = Hasher::with_domain(HEADER_PIN_DOMAIN);
    h.write_str(target);
    h.write_u64(entries.len() as u64);
    for e in entries {
        h.write_str(&e.path);
        h.write_u64(e.byte_len);
        h.write_str(&e.blake3_hex);
    }
    h.finish().to_hex()
}

/// Builds a deterministic [`HeaderPinManifest`] by parsing `depfile` and hashing every
/// transitive header file resolved against `base_dir` via BLAKE3-256.
pub fn pin_headers_from_depfile(
    depfile: &str,
    base_dir: &Path,
) -> Result<HeaderPinManifest, HeaderPinError> {
    let (target, deps) = parse_mmd_depfile(depfile)?;
    let mut entries = Vec::with_capacity(deps.len());
    for dep in deps {
        let p = Path::new(&dep);
        let full: PathBuf = if p.is_absolute() {
            p.to_path_buf()
        } else {
            base_dir.join(p)
        };
        let bytes = fs::read(&full).map_err(|e| HeaderPinError::IoRead {
            path: dep.clone(),
            detail: e.to_string(),
        })?;
        let digest = Hasher::hash_bytes(Domain::Source, &bytes).to_hex();
        entries.push(HeaderPinEntry {
            path: dep,
            byte_len: bytes.len() as u64,
            blake3_hex: digest,
        });
    }
    let aggregate_blake3_hex = compute_header_pin_aggregate(&target, &entries);
    Ok(HeaderPinManifest {
        target,
        entries,
        aggregate_blake3_hex,
    })
}

/// Invokes a C compiler (`cc -E -MMD -MF ...`) to extract and deterministically pin all
/// transitive non-system C headers included by `c_source`.
pub fn pin_headers_via_cc_mmd(
    cc: &Path,
    c_source: &Path,
    include_dirs: &[&Path],
    work_dir: &Path,
) -> Result<HeaderPinManifest, HeaderPinError> {
    let dep_path = work_dir.join("zed_ffi_headers.d");
    let mut cmd = Command::new(cc);
    cmd.current_dir(work_dir)
        .arg("-E")
        .arg("-MMD")
        .arg("-MF")
        .arg(&dep_path)
        .arg("-MT")
        .arg("zed_ffi_unit.o")
        .arg("-o")
        .arg("/dev/null");
    for inc in include_dirs {
        cmd.arg("-I").arg(inc);
    }
    cmd.arg(c_source);
    let output = cmd.output().map_err(|e| {
        HeaderPinError::CompilerInvocation(format!("failed to spawn `{}`: {e}", cc.display()))
    })?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(HeaderPinError::CompilerInvocation(format!(
            "exit status {:?}: {}",
            output.status.code(),
            stderr.trim()
        )));
    }
    let dep_text = fs::read_to_string(&dep_path).map_err(|e| HeaderPinError::IoRead {
        path: dep_path.display().to_string(),
        detail: e.to_string(),
    })?;
    pin_headers_from_depfile(&dep_text, work_dir)
}

/// Verifies that `pinned` matches the live transitive header set and file digests on disk.
///
/// Fails closed if any header was added, removed, or modified, or if the aggregate digest
/// was tampered.
pub fn verify_header_pins(
    pinned: &HeaderPinManifest,
    depfile: &str,
    base_dir: &Path,
) -> Result<(), HeaderPinError> {
    let expected_agg = compute_header_pin_aggregate(&pinned.target, &pinned.entries);
    if pinned.aggregate_blake3_hex != expected_agg {
        return Err(HeaderPinError::AggregateMismatch {
            expected: expected_agg,
            actual: pinned.aggregate_blake3_hex.clone(),
        });
    }
    let fresh = pin_headers_from_depfile(depfile, base_dir)?;
    let pinned_map: BTreeMap<&str, &str> = pinned
        .entries
        .iter()
        .map(|e| (e.path.as_str(), e.blake3_hex.as_str()))
        .collect();
    let fresh_map: BTreeMap<&str, &str> = fresh
        .entries
        .iter()
        .map(|e| (e.path.as_str(), e.blake3_hex.as_str()))
        .collect();
    let mut missing = Vec::new();
    for k in pinned_map.keys() {
        if !fresh_map.contains_key(k) {
            missing.push((*k).to_owned());
        }
    }
    let mut unexpected = Vec::new();
    for k in fresh_map.keys() {
        if !pinned_map.contains_key(k) {
            unexpected.push((*k).to_owned());
        }
    }
    if !missing.is_empty() || !unexpected.is_empty() {
        return Err(HeaderPinError::HeaderSetMismatch {
            missing,
            unexpected,
        });
    }
    for (path, exp_hex) in pinned_map {
        if let Some(&act_hex) = fresh_map.get(path)
            && act_hex != exp_hex
        {
            return Err(HeaderPinError::DigestMismatch {
                path: path.to_owned(),
                expected: exp_hex.to_owned(),
                actual: act_hex.to_owned(),
            });
        }
    }
    Ok(())
}

/// Runs the combined binary-level static constructor/destructor ban and `-MMD` transitive
/// header pinning audit on a native FFI artifact.
pub fn audit_ffi_binary_and_headers(
    binary_path: &Path,
    policy: &CtorAuditPolicy,
    depfile: &str,
    base_dir: &Path,
    expected_pins: Option<&HeaderPinManifest>,
) -> Result<FfiSecurityAuditReport, FfiSecurityAuditError> {
    let binary = audit_ffi_library_path(binary_path, policy)?;
    let headers = pin_headers_from_depfile(depfile, base_dir)?;
    if let Some(expected) = expected_pins {
        verify_header_pins(expected, depfile, base_dir)?;
    }
    Ok(FfiSecurityAuditReport { binary, headers })
}

#[cfg(test)]
#[path = "ffi_ctor_audit_tests.rs"]
mod tests;
