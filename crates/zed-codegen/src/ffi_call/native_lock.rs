//! Cryptographic native-bundle lockfile (`zed.pins` `native <target> <lib> <blake3>`)
//! and strictly iterative `O(V + E)` transitive `DT_NEEDED` loader-closure auditor
//! (`design/05-06 §10.1`, `R7-03a/foreign-call`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, VecDeque};
use std::fmt::Write as _;

use zed_hash::{Digest, Domain, FastHashSet, Hasher};

use super::elf_note::extract_elf_dt_needed;
use super::error::FfiCallError;

/// Framed BLAKE3 domain tag for [`compute_native_closure_digest`].
pub const NATIVE_CLOSURE_HASH_DOMAIN: &str = "zed.codegen.ffi_call.native_closure.v1";

/// Built-in fixed OS ABI libc/loader sonames exempted from mandatory pinning
/// unless explicitly pinned in `zed.pins` (`design/05-06 §10.1(1)`).
pub const SYSTEM_LIBC_ALLOWLIST: &[&str] = &[
    "libc.so.6",
    "libm.so.6",
    "libpthread.so.0",
    "libdl.so.2",
    "librt.so.1",
    "libgcc_s.so.1",
    "ld-linux-x86-64.so.2",
    "ld-linux-aarch64.so.1",
    "libc.musl-x86_64.so.1",
    "libc.musl-aarch64.so.1",
];

/// Returns `true` iff `soname` is a built-in fixed OS ABI system libc/loader entry.
#[must_use]
pub fn is_system_libc(soname: &str) -> bool {
    SYSTEM_LIBC_ALLOWLIST.contains(&soname)
}

/// Single parsed `native <target> <lib> <64-hex-blake3>` entry from `zed.pins`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct NativePinEntry {
    /// Target triple or `<arch>-<os>` slug (e.g. `"x86_64-linux"`).
    pub target: String,
    /// Shared library soname or logical library name (e.g. `"libsqlite3.so.0"`).
    pub library: String,
    /// Cryptographic 256-bit BLAKE3 digest of the library's raw bytes.
    pub digest: Digest,
}

/// Parsed collection of `native <target> <lib> <blake3>` pins from `zed.pins`
/// with zero-allocation `O(log N)` `(target, library)` lookups.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct NativeBundleLock {
    by_target: BTreeMap<String, BTreeMap<String, Digest>>,
    count: usize,
}

impl NativeBundleLock {
    /// Creates an empty native-bundle lockfile.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Inserts a validated `(target, library) -> digest` pin, rejecting duplicates.
    pub fn insert(&mut self, entry: NativePinEntry) -> Result<(), FfiCallError> {
        validate_lock_token("target", &entry.target)?;
        validate_lock_token("library", &entry.library)?;
        let libs = self.by_target.entry(entry.target.clone()).or_default();
        if libs.contains_key(&entry.library) {
            return Err(FfiCallError::DuplicateNativePin {
                target: entry.target,
                library: entry.library,
            });
        }
        libs.insert(entry.library, entry.digest);
        self.count += 1;
        Ok(())
    }

    /// Zero-allocation `O(log N)` lookup of the pinned BLAKE3 digest for `(target, library)`.
    #[must_use]
    pub fn get(&self, target: &str, library: &str) -> Option<Digest> {
        self.by_target.get(target)?.get(library).copied()
    }

    /// Total number of `native` entries in the lockfile.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.count
    }

    /// Returns `true` iff no `native` entries are present.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// Returns all entries in canonical `(target, library)` ascending order.
    #[must_use]
    pub fn entries(&self) -> Vec<NativePinEntry> {
        let mut out = Vec::with_capacity(self.count);
        for (target, libs) in &self.by_target {
            for (library, &digest) in libs {
                out.push(NativePinEntry {
                    target: target.clone(),
                    library: library.clone(),
                    digest,
                });
            }
        }
        out
    }
}

/// Strictness policy for native-bundle closure auditing (`design/05-06 §10.1(1)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NativeAuditMode {
    /// Default mode: verify any pinned library's digest, allow unpinned libraries.
    Default,
    /// `--strict`: require a matching BLAKE3 pin for every non-libc library in the transitive closure.
    Strict,
}

/// Raw shared library artifact supplied to [`audit_dt_needed_closure`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NativeLibraryArtifact {
    /// Library soname / identifier (e.g. `"libsqlite3.so.0"`).
    pub soname: String,
    /// Raw library binary bytes hashed via BLAKE3.
    pub bytes: Vec<u8>,
    /// Optional explicit `DT_NEEDED` list; when `None`, extracted directly from ELF `bytes`.
    pub explicit_dt_needed: Option<Vec<String>>,
}

impl NativeLibraryArtifact {
    /// Constructs an artifact whose `DT_NEEDED` list is parsed directly from ELF `bytes`.
    #[must_use]
    pub fn from_elf(soname: impl Into<String>, bytes: Vec<u8>) -> Self {
        Self {
            soname: soname.into(),
            bytes,
            explicit_dt_needed: None,
        }
    }

    /// Constructs an artifact with explicit `DT_NEEDED` edges (e.g. Mach-O/PE or synthetic graph).
    #[must_use]
    pub fn with_needed(soname: impl Into<String>, bytes: Vec<u8>, dt_needed: Vec<String>) -> Self {
        Self {
            soname: soname.into(),
            bytes,
            explicit_dt_needed: Some(dt_needed),
        }
    }
}

/// One audited library inside a transitive `DT_NEEDED` closure.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NativeClosureEntry {
    /// Library soname.
    pub soname: String,
    /// Actual BLAKE3 digest of the library's raw bytes.
    pub file_digest: Digest,
    /// Deduplicated, canonically sorted direct `DT_NEEDED` dependencies.
    pub dt_needed: Vec<String>,
    /// `true` iff this entry matched a `native` pin in `zed.pins`.
    pub pinned: bool,
    /// `true` iff exempted as a built-in fixed OS ABI system libc.
    pub is_system_libc: bool,
}

/// Certified transitive loader-closure audit result ready to embed in `.note.zed.native`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NativeClosureReport {
    /// Target triple/slug audited.
    pub target: String,
    /// Audit strictness mode applied.
    pub mode: NativeAuditMode,
    /// Complete transitive closure sorted canonically by `soname`.
    pub entries: Vec<NativeClosureEntry>,
    /// 32-byte framed BLAKE3 digest of the entire transitive closure.
    pub closure_digest: Digest,
}

/// Computes the framed BLAKE3 content digest of a native library binary.
#[must_use]
pub fn hash_native_bytes(bytes: &[u8]) -> Digest {
    let mut h = Hasher::new(Domain::Module);
    h.write_str("zed.native.binary.v1");
    h.write_bytes(bytes);
    h.finish()
}

/// Parses `native <target> <lib> <64-lowercase-hex>` lines from a `zed.pins` text buffer.
///
/// Blank lines, `#` comments, and non-`native` pin kinds (`unit`, `prelude`, `bytes`,
/// `file`, `proof`) are ignored so mixed `zed.pins` lockfiles parse cleanly.
pub fn parse_native_bundle_lock(text: &str) -> Result<NativeBundleLock, FfiCallError> {
    let mut lock = NativeBundleLock::new();
    for (idx, raw_line) in text.lines().enumerate() {
        let line_no = idx + 1;
        let line = raw_line.trim();
        if line.is_empty() || line.starts_with('#') {
            continue;
        }
        let parts: Vec<&str> = line.split_ascii_whitespace().collect();
        if parts[0] != "native" {
            continue;
        }
        if parts.len() != 4 {
            return Err(FfiCallError::MalformedNativePin {
                line: line_no,
                reason: format!(
                    "expected `native <target> <lib> <blake3>`, got {} token(s)",
                    parts.len()
                ),
            });
        }
        let (target, library, hex) = (parts[1], parts[2], parts[3]);
        if !is_valid_lock_token(target) {
            return Err(FfiCallError::MalformedNativePin {
                line: line_no,
                reason: format!("invalid target token `{target}`"),
            });
        }
        if !is_valid_lock_token(library) {
            return Err(FfiCallError::MalformedNativePin {
                line: line_no,
                reason: format!("invalid library token `{library}`"),
            });
        }
        let digest = parse_strict_lowercase_digest(line_no, hex)?;
        lock.insert(NativePinEntry {
            target: target.to_owned(),
            library: library.to_owned(),
            digest,
        })?;
    }
    Ok(lock)
}

/// Serializes `lock` in canonical `(target, library)` sorted `zed.pins` format.
#[must_use]
pub fn format_native_bundle_lock(lock: &NativeBundleLock) -> String {
    let mut out = String::new();
    for (target, libs) in &lock.by_target {
        for (library, digest) in libs {
            let _ = writeln!(out, "native {target} {library} {}", digest.to_hex());
        }
    }
    out
}

/// Performs a strictly iterative `O(V + E)` transitive `DT_NEEDED` closure audit
/// starting from `root_libraries` for `target`, verifying every reachable artifact
/// against `lock` and computing the deterministic 32-byte `.note.zed.native` digest.
pub fn audit_dt_needed_closure(
    target: &str,
    root_libraries: &[String],
    artifacts: &BTreeMap<String, NativeLibraryArtifact>,
    lock: &NativeBundleLock,
    mode: NativeAuditMode,
    allow_system_libc: bool,
) -> Result<NativeClosureReport, FfiCallError> {
    validate_lock_token("target", target)?;
    let mut queue = VecDeque::new();
    let mut visited: FastHashSet<String> = FastHashSet::default();

    for root in root_libraries {
        validate_lock_token("library", root)?;
        if visited.insert(root.clone()) {
            queue.push_back(root.clone());
        }
    }

    let mut entries = Vec::with_capacity(root_libraries.len());
    while let Some(lib_name) = queue.pop_front() {
        let entry = audit_one_library(target, &lib_name, artifacts, lock, mode, allow_system_libc)?;
        for dep in &entry.dt_needed {
            validate_lock_token("library", dep)?;
            if visited.insert(dep.clone()) {
                queue.push_back(dep.clone());
            }
        }
        entries.push(entry);
    }

    entries.sort_unstable_by(|a, b| a.soname.cmp(&b.soname));
    let closure_digest = compute_native_closure_digest(target, &entries);
    Ok(NativeClosureReport {
        target: target.to_owned(),
        mode,
        entries,
        closure_digest,
    })
}

fn audit_one_library(
    target: &str,
    lib_name: &str,
    artifacts: &BTreeMap<String, NativeLibraryArtifact>,
    lock: &NativeBundleLock,
    mode: NativeAuditMode,
    allow_system_libc: bool,
) -> Result<NativeClosureEntry, FfiCallError> {
    let sys_libc = allow_system_libc && is_system_libc(lib_name);
    let pin_opt = lock.get(target, lib_name);

    let Some(art) = artifacts.get(lib_name) else {
        if sys_libc && pin_opt.is_none() {
            return Ok(NativeClosureEntry {
                soname: lib_name.to_owned(),
                file_digest: Digest::ZERO,
                dt_needed: Vec::new(),
                pinned: false,
                is_system_libc: true,
            });
        }
        return Err(FfiCallError::MissingNativeLibrary {
            target: target.to_owned(),
            library: lib_name.to_owned(),
        });
    };

    let file_digest = hash_native_bytes(&art.bytes);
    let pinned = match pin_opt {
        Some(expected) => {
            if expected != file_digest {
                return Err(FfiCallError::NativeHashMismatch {
                    target: target.to_owned(),
                    library: lib_name.to_owned(),
                    expected_hex: expected.to_hex(),
                    actual_hex: file_digest.to_hex(),
                });
            }
            true
        }
        None => {
            if mode == NativeAuditMode::Strict && !sys_libc {
                return Err(FfiCallError::UnpinnedNativeLibrary {
                    target: target.to_owned(),
                    library: lib_name.to_owned(),
                });
            }
            false
        }
    };

    let mut needed = match &art.explicit_dt_needed {
        Some(list) => list.clone(),
        None => extract_elf_dt_needed(&art.bytes)?,
    };
    needed.sort();
    needed.dedup();

    Ok(NativeClosureEntry {
        soname: lib_name.to_owned(),
        file_digest,
        dt_needed: needed,
        pinned,
        is_system_libc: sys_libc,
    })
}

/// Computes the deterministic 32-byte BLAKE3 closure digest embedded into `.note.zed.native`.
#[must_use]
pub fn compute_native_closure_digest(target: &str, entries: &[NativeClosureEntry]) -> Digest {
    let mut h = Hasher::new(Domain::Module);
    h.write_str(NATIVE_CLOSURE_HASH_DOMAIN);
    h.write_str(target);
    h.write_u64(entries.len() as u64);
    for e in entries {
        h.write_str(&e.soname);
        h.write_bytes(e.file_digest.as_bytes());
        h.write_bool(e.pinned);
        h.write_bool(e.is_system_libc);
        h.write_u64(e.dt_needed.len() as u64);
        for dep in &e.dt_needed {
            h.write_str(dep);
        }
    }
    h.finish()
}

fn validate_lock_token(field: &'static str, raw: &str) -> Result<(), FfiCallError> {
    if !is_valid_lock_token(raw) {
        return Err(FfiCallError::InvalidIdentifier {
            field,
            value: raw.to_owned(),
        });
    }
    Ok(())
}

fn is_valid_lock_token(raw: &str) -> bool {
    if raw.is_empty()
        || raw == "."
        || raw.contains("..")
        || raw.starts_with('/')
        || raw.starts_with('\\')
    {
        return false;
    }
    raw.bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b'+'))
}

fn parse_strict_lowercase_digest(line: usize, hex: &str) -> Result<Digest, FfiCallError> {
    if hex.len() != 64 || !hex.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return Err(FfiCallError::MalformedNativePin {
            line,
            reason: format!("expected 64 lowercase hex chars for BLAKE3 digest, got `{hex}`"),
        });
    }
    match Digest::from_hex(hex) {
        Ok(d) => Ok(d),
        Err(err) => Err(FfiCallError::MalformedNativePin {
            line,
            reason: err.to_string(),
        }),
    }
}
