//! Value types, error mapping, name validation, and close-failure-checked durable
//! write helpers for [`super::SandboxedFs`] (`R5-01a/net-proc`, `design/03-06 §§6.2–6.3`).

#![forbid(unsafe_code)]

use std::io::{self, Write};

use thiserror::Error;

use crate::port_cap::PortError;
use crate::port_types::{IoReason, IoReasonFault, retry_on_eintr};
use crate::word::{Word, builtin_atom};

/// File entry classification returned by `fs::dir` (`design/03-06 §6.3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FileKind {
    /// Regular file (`#file`).
    File,
    /// Directory (`#dir`).
    Dir,
    /// Symbolic link (`#link`, never followed during listing).
    Link,
    /// FIFO, socket, device node, or other non-regular entry (`#other`).
    Other,
}

impl FileKind {
    /// Canonical surface Zed atom name (without leading `#`).
    #[must_use]
    pub const fn atom_name(self) -> &'static str {
        match self {
            Self::File => "file",
            Self::Dir => "dir",
            Self::Link => "link",
            Self::Other => "other",
        }
    }
}

/// Directory mutation command for `fs::dir[path] <- DirEdit` (`design/03-06 §6.3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum DirEdit {
    /// Create a single new directory (`#create`, fails `#exists` if already present).
    Create,
    /// Create a directory and any missing parent directories inside the grant (`#createParents`).
    CreateParents,
    /// Remove an empty directory (`#remove`, fails `#exists` if non-empty, never follows symlink).
    Remove,
    /// Recursively remove a directory tree via anti-TOCTOU `openat`/`unlinkat` (`#removeTree`).
    RemoveTree,
}

impl DirEdit {
    /// Canonical surface Zed atom name (without leading `#`).
    #[must_use]
    pub const fn atom_name(self) -> &'static str {
        match self {
            Self::Create => "create",
            Self::CreateParents => "createParents",
            Self::Remove => "remove",
            Self::RemoveTree => "removeTree",
        }
    }
}

/// One deterministic directory entry returned by [`super::SandboxedFs::list_dir`].
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct DirEntry {
    /// Validated UTF-8 filename (never `.` or `..`).
    pub name: String,
    /// Entry type classified via `AT_SYMLINK_NOFOLLOW`.
    pub kind: FileKind,
}

/// Structured filesystem error carrying canonical [`IoReason`] classification.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum FsError {
    /// Operation denied by [`crate::PortCaps`] or symlink escape outside startup-pinned grant roots.
    #[error("permission denied for {capability} on `{target}`")]
    PermissionDenied {
        /// Capability or operation name.
        capability: &'static str,
        /// Target path rejected.
        target: String,
    },
    /// Operating-system or name-validation failure mapped into the closed 17-variant [`IoReason`].
    #[error("I/O error during {op} on `{path}` ({reason}): {text}")]
    Io {
        /// Operation name.
        op: &'static str,
        /// Target path.
        path: String,
        /// Closed canonical [`IoReason`].
        reason: IoReason,
        /// Diagnostic message detail.
        text: String,
    },
    /// Operation would exceed the configured byte or entry budget before allocation.
    #[error("filesystem budget exceeded: required {bytes}, remaining limit {limit}")]
    BudgetExceeded {
        /// Required bytes or entries.
        bytes: usize,
        /// Remaining budget limit.
        limit: usize,
    },
}

impl FsError {
    /// Constructs a [`FsError::Io`] with [`IoReason::BadName`].
    #[must_use]
    pub fn bad_name(op: &'static str, path: &str, text: &str) -> Self {
        Self::Io {
            op,
            path: path.to_owned(),
            reason: IoReason::BadName,
            text: text.to_owned(),
        }
    }

    /// Returns `true` iff this error represents a missing path (`#notFound`).
    #[must_use]
    pub const fn is_not_found(&self) -> bool {
        matches!(
            self,
            Self::Io {
                reason: IoReason::NotFound,
                ..
            }
        )
    }

    /// Returns the canonical [`IoReason`] associated with this error.
    #[must_use]
    pub const fn reason(&self) -> IoReason {
        match self {
            Self::PermissionDenied { .. } => IoReason::Denied,
            Self::Io { reason, .. } => *reason,
            Self::BudgetExceeded { .. } => IoReason::Limit,
        }
    }

    /// Maps this error to its canonical built-in failure atom [`Word`].
    #[must_use]
    pub const fn to_atom(&self) -> Word {
        let id = match self {
            Self::PermissionDenied { .. } => builtin_atom::PERMISSION_DENIED,
            Self::Io {
                reason: IoReason::NotFound,
                ..
            } => builtin_atom::NOT_FOUND,
            Self::Io { .. } => builtin_atom::IO_ERROR,
            Self::BudgetExceeded { .. } => builtin_atom::ALLOC_FAILED,
        };
        Word::atom(id)
    }

    /// Converts this error into the crate-wide [`PortError`] representation.
    #[must_use]
    pub fn to_port_error(&self) -> PortError {
        match self {
            Self::PermissionDenied { capability, target } => PortError::PermissionDenied {
                capability,
                target: target.clone(),
            },
            Self::Io {
                path,
                reason: IoReason::NotFound,
                ..
            } => PortError::NotFound { path: path.clone() },
            Self::Io {
                op, reason, text, ..
            } => PortError::Io {
                op,
                detail: format!("{reason}: {text}"),
            },
            Self::BudgetExceeded { bytes, limit } => PortError::BudgetExceeded {
                bytes: *bytes,
                limit: *limit,
            },
        }
    }
}

pub(crate) fn map_io_err(op: &'static str, path: &str, err: &io::Error) -> FsError {
    let reason = match IoReason::from_io_error(err) {
        Ok(r) => r,
        Err(IoReasonFault::Interrupted) => IoReason::Busy,
        Err(IoReasonFault::BadFileDescriptor | IoReasonFault::BadAddress) => {
            IoReason::Other(err.raw_os_error().unwrap_or(-1))
        }
    };
    FsError::Io {
        op,
        path: path.to_owned(),
        reason,
        text: err.to_string(),
    }
}

/// Validates a single directory entry name, rejecting empty, `.`, `..`, NUL, `/`, and `\`
/// as [`IoReason::BadName`] (`#badName`, `design/03-06 §6.3`).
pub fn validate_entry_name(name: &str) -> Result<(), FsError> {
    if name.is_empty()
        || name == "."
        || name == ".."
        || name.contains('\0')
        || name.contains('/')
        || name.contains('\\')
    {
        return Err(FsError::bad_name(
            "fs.name",
            name,
            "entry name must be non-empty and exclude `.`, `..`, NUL, `/`, and `\\`",
        ));
    }
    Ok(())
}

/// Trait abstracting durable byte sinks that report errors on explicit `close`
/// (`design/03-06 §6.2` close-failure durability).
pub trait DurableCloseWrite: Write {
    /// Synchronizes written file data to durable storage (`fsync`/`sync_data`).
    fn sync_durable(&self) -> io::Result<()>;

    /// Explicitly closes the underlying descriptor and surfaces any late `close(2)` error.
    fn close_durable(self) -> io::Result<()>;
}

/// Writes `bytes` to `sink`, flushes, calls `sync_durable`, and checks `close_durable`
/// (retrying `EINTR` on write/flush/sync, never repeating `close`).
pub fn write_and_close_durable<W: DurableCloseWrite>(
    mut sink: W,
    path: &str,
    bytes: &[u8],
) -> Result<(), FsError> {
    let write_res = retry_on_eintr(|| sink.write_all(bytes))
        .and_then(|()| retry_on_eintr(|| sink.flush()))
        .and_then(|()| retry_on_eintr(|| sink.sync_durable()));
    if let Err(err) = write_res {
        let _ = sink.close_durable();
        return Err(map_io_err("fs.write", path, &err));
    }
    if let Err(err) = sink.close_durable()
        && err.kind() != io::ErrorKind::Interrupted
    {
        return Err(map_io_err("fs.close", path, &err));
    }
    Ok(())
}
