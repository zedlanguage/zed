//! Capability descriptors ([`PortCaps`]), path normalization, [`ClockReading`],
//! and [`PortError`] for R1 runtime ports.

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use thiserror::Error;

use crate::word::{Word, builtin_atom};

/// Error returned by runtime port operations and replay verification.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum PortError {
    /// Operation attempted without an explicit capability grant.
    #[error("permission denied for {capability} on `{target}`")]
    PermissionDenied {
        /// Capability category (`"stdin"`, `"stdout"`, `"stderr"`, `"clock"`, `"fs.read"`, `"fs.write"`).
        capability: &'static str,
        /// Target port or path.
        target: String,
    },
    /// Requested file path did not exist.
    #[error("path not found: `{path}`")]
    NotFound {
        /// Normalized path that was missing.
        path: String,
    },
    /// Path was empty, contained a NUL byte, or attempted `..` parent traversal.
    #[error("invalid capability path: `{path}`")]
    InvalidPath {
        /// Raw rejected path string.
        path: String,
    },
    /// Underlying operating-system or stream I/O failure.
    #[error("I/O error during {op}: {detail}")]
    Io {
        /// Operation name.
        op: &'static str,
        /// Human-readable error detail.
        detail: String,
    },
    /// Replayed execution diverged from the recorded [`crate::ReplayLog`].
    #[error("replay mismatch at event {index}: {detail}")]
    ReplayMismatch {
        /// Zero-based event index where divergence occurred.
        index: usize,
        /// Description of expected vs actual operation or payload.
        detail: String,
    },
    /// Binary replay log failed header, length, tag, or UTF-8 validation.
    #[error("corrupt replay log at byte offset {offset}: {detail}")]
    CorruptReplayLog {
        /// Byte offset where corruption was detected.
        offset: usize,
        /// Static validation failure message.
        detail: &'static str,
    },
    /// Port input payload exceeded the configured heap byte budget before host allocation.
    #[error("port read of {bytes} bytes exceeds remaining heap budget ({limit} bytes)")]
    BudgetExceeded {
        /// Observed or required payload size in bytes.
        bytes: usize,
        /// Remaining heap byte budget.
        limit: usize,
    },
}

impl PortError {
    /// Maps a [`PortError`] to its canonical built-in failure atom [`Word`].
    #[must_use]
    pub const fn to_atom(&self) -> Word {
        let id = match self {
            Self::PermissionDenied { .. } | Self::InvalidPath { .. } => {
                builtin_atom::PERMISSION_DENIED
            }
            Self::NotFound { .. } => builtin_atom::NOT_FOUND,
            Self::Io { .. } => builtin_atom::IO_ERROR,
            Self::ReplayMismatch { .. } | Self::CorruptReplayLog { .. } => {
                builtin_atom::REPLAY_MISMATCH
            }
            Self::BudgetExceeded { .. } => builtin_atom::ALLOC_FAILED,
        };
        Word::atom(id)
    }
}

/// Canonical wall-clock and monotonic nanosecond reading from a clock port.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClockReading {
    /// Nanoseconds since Unix epoch (`1970-01-01T00:00:00Z`).
    pub wall_ns: u64,
    /// Monotonic elapsed nanoseconds since host initialization.
    pub monotonic_ns: u64,
}

/// Normalizes a capability or file path and rejects empty, NUL, backslash, or `..` traversal paths.
pub fn normalize_port_path(raw: &str) -> Result<String, PortError> {
    if raw.is_empty() || raw.contains('\0') || raw.contains('\\') {
        return Err(PortError::InvalidPath {
            path: raw.to_owned(),
        });
    }
    let absolute = raw.starts_with('/');
    let mut parts = Vec::new();
    for seg in raw.split('/') {
        if seg.is_empty() || seg == "." {
            continue;
        }
        if seg == ".." {
            return Err(PortError::InvalidPath {
                path: raw.to_owned(),
            });
        }
        parts.push(seg);
    }
    if absolute {
        if parts.is_empty() {
            Ok("/".to_owned())
        } else {
            Ok(format!("/{}", parts.join("/")))
        }
    } else if parts.is_empty() {
        Ok(".".to_owned())
    } else {
        Ok(parts.join("/"))
    }
}

fn path_matches_grant(target: &str, grant: &str) -> bool {
    if grant == "/" {
        return target.starts_with('/');
    }
    if grant == "." {
        return !target.starts_with('/');
    }
    target == grant
        || target
            .strip_prefix(grant)
            .is_some_and(|rest| rest.starts_with('/'))
}

/// Explicit capability set granted to an [`crate::RtPortHost`] (deny-all by default).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PortCaps {
    /// Grants `stdin` line reads.
    pub stdin: bool,
    /// Grants `stdout` writes.
    pub stdout: bool,
    /// Grants `stderr` writes.
    pub stderr: bool,
    /// Grants `clock` readings.
    pub clock: bool,
    /// Normalized file or directory prefixes granted for reading.
    pub read_paths: BTreeSet<String>,
    /// Normalized file or directory prefixes granted for writing.
    pub write_paths: BTreeSet<String>,
}

impl PortCaps {
    /// Creates an empty deny-all capability set.
    #[must_use]
    pub fn deny_all() -> Self {
        Self::default()
    }

    /// Grants `stdin`, `stdout`, and `stderr` only.
    #[must_use]
    pub fn stdio() -> Self {
        Self {
            stdin: true,
            stdout: true,
            stderr: true,
            clock: false,
            read_paths: BTreeSet::new(),
            write_paths: BTreeSet::new(),
        }
    }

    /// Sets `stdin` capability.
    #[must_use]
    pub fn with_stdin(mut self, allow: bool) -> Self {
        self.stdin = allow;
        self
    }

    /// Sets `stdout` capability.
    #[must_use]
    pub fn with_stdout(mut self, allow: bool) -> Self {
        self.stdout = allow;
        self
    }

    /// Sets `stderr` capability.
    #[must_use]
    pub fn with_stderr(mut self, allow: bool) -> Self {
        self.stderr = allow;
        self
    }

    /// Sets `clock` capability.
    #[must_use]
    pub fn with_clock(mut self, allow: bool) -> Self {
        self.clock = allow;
        self
    }

    /// Grants read access to normalized file or directory prefix `path`.
    pub fn allow_read(mut self, path: &str) -> Result<Self, PortError> {
        self.read_paths.insert(normalize_port_path(path)?);
        Ok(self)
    }

    /// Grants write access to normalized file or directory prefix `path`.
    pub fn allow_write(mut self, path: &str) -> Result<Self, PortError> {
        self.write_paths.insert(normalize_port_path(path)?);
        Ok(self)
    }

    /// Validates `stdin` read permission.
    pub fn check_stdin(&self) -> Result<(), PortError> {
        check_flag(self.stdin, "stdin")
    }

    /// Validates `stdout` write permission.
    pub fn check_stdout(&self) -> Result<(), PortError> {
        check_flag(self.stdout, "stdout")
    }

    /// Validates `stderr` write permission.
    pub fn check_stderr(&self) -> Result<(), PortError> {
        check_flag(self.stderr, "stderr")
    }

    /// Validates `clock` query permission.
    pub fn check_clock(&self) -> Result<(), PortError> {
        check_flag(self.clock, "clock")
    }

    /// Normalizes `path` and validates read permission against [`Self::read_paths`].
    pub fn check_read_path(&self, path: &str) -> Result<String, PortError> {
        check_path_set(&self.read_paths, "fs.read", path)
    }

    /// Normalizes `path` and validates write permission against [`Self::write_paths`].
    pub fn check_write_path(&self, path: &str) -> Result<String, PortError> {
        check_path_set(&self.write_paths, "fs.write", path)
    }
}

fn check_flag(allowed: bool, capability: &'static str) -> Result<(), PortError> {
    if allowed {
        Ok(())
    } else {
        Err(PortError::PermissionDenied {
            capability,
            target: capability.to_owned(),
        })
    }
}

fn check_path_set(
    grants: &BTreeSet<String>,
    capability: &'static str,
    path: &str,
) -> Result<String, PortError> {
    let norm = normalize_port_path(path)?;
    if grants.iter().any(|grant| path_matches_grant(&norm, grant)) {
        Ok(norm)
    } else {
        Err(PortError::PermissionDenied {
            capability,
            target: norm,
        })
    }
}

pub(crate) fn pre_canonicalize_grants(grants: &BTreeSet<String>) -> Vec<PathBuf> {
    grants
        .iter()
        .filter_map(|g| canonicalize_grant(g))
        .collect()
}

fn parent_or_dot(p: &Path) -> &Path {
    p.parent()
        .filter(|par| !par.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."))
}

fn canonicalize_grant(grant: &str) -> Option<PathBuf> {
    if let Ok(canon) = std::fs::canonicalize(grant) {
        return Some(canon);
    }
    let p = Path::new(grant);
    let name = p.file_name()?;
    Some(std::fs::canonicalize(parent_or_dot(p)).ok()?.join(name))
}

pub(crate) fn grants_contain_canonical(
    cached: &[PathBuf],
    raw_grants: &BTreeSet<String>,
    resolved: &Path,
) -> bool {
    if cached.iter().any(|g| resolved.starts_with(g)) {
        return true;
    }
    raw_grants
        .iter()
        .filter_map(|g| canonicalize_grant(g))
        .any(|canon_grant| resolved.starts_with(&canon_grant))
}

pub(crate) fn resolve_write_target(
    norm: &str,
    cached_grants: &[PathBuf],
    write_grants: &BTreeSet<String>,
) -> Result<PathBuf, PortError> {
    let denied = || PortError::PermissionDenied {
        capability: "fs.write",
        target: norm.to_owned(),
    };
    match std::fs::symlink_metadata(norm) {
        Ok(meta) => {
            let canon = std::fs::canonicalize(norm).map_err(|err| {
                if meta.file_type().is_symlink() {
                    denied()
                } else {
                    map_os_io("fs.write", norm, &err)
                }
            })?;
            if !grants_contain_canonical(cached_grants, write_grants, &canon) {
                return Err(denied());
            }
            Ok(canon)
        }
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
            let path = Path::new(norm);
            let name = path.file_name().ok_or_else(denied)?;
            let canon_parent = std::fs::canonicalize(parent_or_dot(path))
                .map_err(|e| map_os_io("fs.write", norm, &e))?;
            let candidate = canon_parent.join(name);
            if !grants_contain_canonical(cached_grants, write_grants, &candidate) {
                return Err(denied());
            }
            Ok(candidate)
        }
        Err(err) => Err(map_os_io("fs.write", norm, &err)),
    }
}

pub(crate) fn strip_crlf(s: &str) -> &str {
    s.strip_suffix('\n')
        .map_or(s, |t| t.strip_suffix('\r').unwrap_or(t))
}

pub(crate) fn map_os_io(op: &'static str, path: &str, err: &std::io::Error) -> PortError {
    match err.kind() {
        std::io::ErrorKind::NotFound => PortError::NotFound {
            path: path.to_owned(),
        },
        std::io::ErrorKind::PermissionDenied => PortError::PermissionDenied {
            capability: op,
            target: path.to_owned(),
        },
        _ => PortError::Io {
            op,
            detail: err.to_string(),
        },
    }
}
