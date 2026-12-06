//! Fail-closed fault and error types surfaced at the process-isolated FFI boundary.

#![forbid(unsafe_code)]

use thiserror::Error;

use crate::ffi_arena::FfiArenaError;
use crate::ffi_handle::{FailureAtom, FfiHandleError};

/// Fail-closed fault and error values surfaced at the process-isolated FFI boundary.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum IsolateFailure {
    /// Isolated child was killed by an OS signal (`SIGSEGV`, `SIGABRT`, `SIGILL`, etc.).
    #[error("isolated worker terminated by signal {sig} (#{})", atom.atom_name())]
    Signal {
        /// POSIX signal number observed via `waitpid`.
        sig: i32,
        /// Surfaced Zed failure atom (`FailureAtom::Signal`).
        atom: FailureAtom,
    },
    /// Isolated child exited with a non-zero exit status code.
    #[error("isolated worker exited with code {code} (#{})", atom.atom_name())]
    Exit {
        /// Non-zero child exit status (`1..=255`).
        code: i32,
        /// Surfaced Zed failure atom (`FailureAtom::Exit`).
        atom: FailureAtom,
    },
    /// Isolated worker boundary lost (broken IPC, EOF, crash, or post-death call).
    #[error("isolated worker lost (#{}): {reason}", atom.atom_name())]
    Lost {
        /// Diagnostic cause of worker loss.
        reason: String,
        /// Surfaced Zed failure atom (`FailureAtom::Lost`).
        atom: FailureAtom,
    },
    /// Isolated call exceeded its `CLOCK_MONOTONIC` deadline and the child group was reaped.
    #[error("isolated worker call timed out after {timeout_ms} ms (#{})", atom.atom_name())]
    Timeout {
        /// Configured wall-clock deadline in milliseconds.
        timeout_ms: u64,
        /// Surfaced Zed failure atom (`FailureAtom::Lost`).
        atom: FailureAtom,
    },
    /// Resource limit violation (OOM, payload ceiling, or CPU limit).
    #[error("isolated worker resource limit `{kind}` exceeded: {detail}")]
    ResourceLimit {
        /// Logical limit name.
        kind: &'static str,
        /// Violation detail.
        detail: String,
        /// Surfaced Zed failure atom (`FailureAtom::Lost`).
        atom: FailureAtom,
    },
    /// OS sandbox enforcement failure or sandboxed policy rejection.
    #[error("isolated worker sandbox violation ({mechanism}): {detail}")]
    SandboxViolation {
        /// Sandbox mechanism (`landlock`, `seccomp`, `dumpable`, `rlimit`).
        mechanism: &'static str,
        /// Failure detail.
        detail: String,
        /// Surfaced Zed failure atom.
        atom: FailureAtom,
    },
    /// Framed binary IPC wire format or sequence mismatch.
    #[error("isolated IPC protocol error: {detail}")]
    ProtocolError {
        /// Protocol mismatch description.
        detail: String,
    },
    /// Invalid configuration parameter rejected fail-closed before spawn.
    #[error("invalid isolate config `{field}`: {reason}")]
    InvalidConfig {
        /// Rejected field name.
        field: &'static str,
        /// Static diagnostic reason.
        reason: &'static str,
    },
    /// Underlying `ffi_arena` DAG serialization or validation error.
    #[error("isolated arena marshaling error: {0}")]
    Arena(#[from] FfiArenaError),
    /// Underlying `ffi_handle` registry error during handle-loss cleanup.
    #[error("isolated handle registry error: {0}")]
    Handle(#[from] FfiHandleError),
    /// OS I/O error outside normal child crash containment.
    #[error("isolated OS I/O error in `{op}`: {detail}")]
    Io {
        /// Operation label.
        op: &'static str,
        /// OS error message.
        detail: String,
    },
}

impl IsolateFailure {
    /// Returns the canonical surface Zed [`FailureAtom`] for this boundary failure.
    #[must_use]
    pub fn failure_atom(&self) -> FailureAtom {
        match self {
            Self::Signal { atom, .. }
            | Self::Exit { atom, .. }
            | Self::Lost { atom, .. }
            | Self::Timeout { atom, .. }
            | Self::ResourceLimit { atom, .. }
            | Self::SandboxViolation { atom, .. } => atom.clone(),
            Self::Io { .. } => FailureAtom::IoError,
            Self::ProtocolError { .. }
            | Self::InvalidConfig { .. }
            | Self::Arena(_)
            | Self::Handle(_) => FailureAtom::Lost,
        }
    }
}
