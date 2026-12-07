//! Value types, exit codes, stop policies, spawn specs, and error mapping for
//! [`super::ProcHost`] (`R5-01a/net-proc`, `design/03-06 §§6.4–6.5`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::io;

use thiserror::Error;

use crate::heap::RtError;
use crate::iter_drop::ResourceError;
use crate::port_cap::PortError;
use crate::port_types::IoReason;
use crate::word::{Word, builtin_atom};

/// Default polite stop grace period (`10 s`, `design/03-06 §6.5`).
pub const DEFAULT_STOP_GRACE_NS: u64 = 10_000_000_000;
/// Default uninterruptible-child warning delay (`2 s`, `design/03-06 §6.5`).
pub const DEFAULT_WARN_AFTER_NS: u64 = 2_000_000_000;

/// Validated process exit code in `0..=255` with reserved runtime exit semantics
/// (`design/03-06 §6.4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExitCode(u8);

impl ExitCode {
    /// Clean successful process termination (`0`).
    pub const OK: Self = Self(0);
    /// Reserved runtime code: unhandled bubbled failure or `stdout`/`stderr` close failure (`1`).
    pub const UNHANDLED_FAILURE: Self = Self(1);
    /// Reserved runtime code: CLI usage or non-UTF-8 argument error (`2`).
    pub const CLI_USAGE: Self = Self(2);
    /// Reserved runtime code: stack overflow, OOM, or exceeded `main` resource limit (`3`).
    pub const LIMIT_OR_FAULT: Self = Self(3);

    /// Constructs an [`ExitCode`] directly from `u8` (`0..=255`).
    #[must_use]
    pub const fn from_u8(code: u8) -> Self {
        Self(code)
    }

    /// Validates that a signed exit status lies in `0..=255`.
    #[must_use]
    pub const fn from_raw(code: i32) -> Option<Self> {
        if code >= 0 && code <= 255 {
            Some(Self(code as u8))
        } else {
            None
        }
    }

    /// Returns the numeric `0..=255` exit status.
    #[must_use]
    pub const fn code(self) -> u8 {
        self.0
    }

    /// Returns `true` iff exit status is `0`.
    #[must_use]
    pub const fn is_ok(self) -> bool {
        self.0 == 0
    }

    /// Returns `true` iff this code is one of Zed's reserved runtime exit statuses (`1`, `2`, `3`).
    #[must_use]
    pub const fn is_reserved_runtime(self) -> bool {
        matches!(self.0, 1..=3)
    }
}

/// Attribution of a child out-of-memory termination (`design/03-06 §6.5`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum OomCause {
    /// Child hit its configured `@limits(memory:)` cgroup ceiling (`#limit`).
    Limit,
    /// Host or parent system OOM killer terminated the child (`#system`).
    System,
}

/// Normative child termination status (`design/03-06 §6.5`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ProcStatus {
    /// Child exited cleanly with status `0` (`#ok`).
    Ok,
    /// Child exited with non-zero code in `1..=255` (`#exit(code)`).
    Exit(ExitCode),
    /// Child was terminated by signal number (`#signal(sig)`).
    Signal(i32),
    /// Child terminated due to OOM (`#outOfMemory(#limit | #system)`).
    OutOfMemory(OomCause),
    /// Child exceeded its configured timeout and was stopped (`#timeout`).
    Timeout,
}

impl ProcStatus {
    /// Returns `true` iff the child succeeded (`#ok`).
    #[must_use]
    pub const fn is_ok(self) -> bool {
        matches!(self, Self::Ok)
    }

    /// Maps this process status to its canonical built-in atom [`Word`].
    #[must_use]
    pub const fn to_atom(self) -> Word {
        let id = match self {
            Self::Ok => builtin_atom::OK,
            Self::Timeout => builtin_atom::TIMEOUT,
            Self::OutOfMemory(_) => builtin_atom::OUT_OF_MEMORY,
            Self::Exit(_) | Self::Signal(_) => builtin_atom::IO_ERROR,
        };
        Word::atom(id)
    }
}

/// Child termination policy (`with kill(#term, grace:)` or `with kill(#kill)`, `design/03-06 §6.5`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum KillPolicy {
    /// Send `SIGTERM` + `SIGCONT`, wait `grace_ns > 0` on `CLOCK_MONOTONIC`, then `SIGKILL`.
    Term {
        /// Strictly positive running-time grace duration in nanoseconds (`> 0`).
        grace_ns: u64,
        /// Optional delay before warning about uninterruptible children.
        warn_after_ns: Option<u64>,
    },
    /// Send `SIGKILL` immediately to the isolated process group.
    ImmediateKill,
}

impl Default for KillPolicy {
    fn default() -> Self {
        Self::Term {
            grace_ns: DEFAULT_STOP_GRACE_NS,
            warn_after_ns: Some(DEFAULT_WARN_AFTER_NS),
        }
    }
}

impl KillPolicy {
    /// Builds a polite `SIGTERM` + `SIGCONT` stop policy, rejecting `grace_ns == 0`
    /// (`design/03-06 §6.5` statically requires `grace > 0`).
    pub const fn term(grace_ns: u64, warn_after_ns: Option<u64>) -> Result<Self, ProcError> {
        if grace_ns == 0 {
            return Err(ProcError::InvalidGrace);
        }
        Ok(Self::Term {
            grace_ns,
            warn_after_ns,
        })
    }
}

/// Declarative spawn specification for direct (shell-free) child execution.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpawnSpec {
    /// Normalized absolute executable path (never shell-expanded).
    pub executable: String,
    /// Explicit argument vector passed directly to `execve`.
    pub args: Vec<String>,
    /// Explicit allowlisted child environment variables (parent env is always cleared).
    pub env: BTreeMap<String, String>,
    /// Optional working directory (validated against [`crate::PortCaps::read_paths`]).
    pub cwd: Option<String>,
    /// Stop policy executed on timeout, budget abort, drop, or Step-2 stop-release.
    pub kill_policy: KillPolicy,
    /// Optional cumulative `stdout + stderr` byte ceiling (composed with `RtHeap::remaining_budget`).
    pub max_output_bytes: Option<usize>,
    /// Optional `CLOCK_MONOTONIC` wall-running timeout in nanoseconds for [`super::ProcHost::run`].
    pub timeout_ns: Option<u64>,
}

impl SpawnSpec {
    /// Creates a minimal spawn specification for `executable` with empty args and empty env.
    #[must_use]
    pub fn new(executable: impl Into<String>) -> Self {
        Self {
            executable: executable.into(),
            args: Vec::new(),
            env: BTreeMap::new(),
            cwd: None,
            kill_policy: KillPolicy::default(),
            max_output_bytes: None,
            timeout_ns: None,
        }
    }

    /// Appends arguments to the spawn specification.
    #[must_use]
    pub fn with_args<I, S>(mut self, args: I) -> Self
    where
        I: IntoIterator<Item = S>,
        S: Into<String>,
    {
        self.args.extend(args.into_iter().map(Into::into));
        self
    }

    /// Inserts one explicit environment variable into the allowlisted child environment.
    #[must_use]
    pub fn with_env(mut self, key: impl Into<String>, val: impl Into<String>) -> Self {
        self.env.insert(key.into(), val.into());
        self
    }

    /// Configures an optional working directory validated against read path grants.
    #[must_use]
    pub fn with_cwd(mut self, cwd: impl Into<String>) -> Self {
        self.cwd = Some(cwd.into());
        self
    }

    /// Configures the child stop policy.
    #[must_use]
    pub const fn with_kill_policy(mut self, policy: KillPolicy) -> Self {
        self.kill_policy = policy;
        self
    }

    /// Configures the cumulative `stdout + stderr` byte capture budget.
    #[must_use]
    pub const fn with_max_output_bytes(mut self, max_bytes: usize) -> Self {
        self.max_output_bytes = Some(max_bytes);
        self
    }

    /// Configures the `CLOCK_MONOTONIC` run timeout in nanoseconds.
    #[must_use]
    pub const fn with_timeout_ns(mut self, timeout_ns: u64) -> Self {
        self.timeout_ns = Some(timeout_ns);
        self
    }
}

/// Captured bounded output and termination status from [`super::ProcHost::run`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RunOutput {
    /// Captured `stdout` bytes.
    pub stdout: Vec<u8>,
    /// Captured `stderr` bytes.
    pub stderr: Vec<u8>,
    /// Child termination status (`#ok`, `#exit`, `#signal`, `#timeout`, `#outOfMemory`).
    pub status: ProcStatus,
}

/// Error returned by capability-checked process spawn and execution operations.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ProcError {
    /// Executable, environment variable, or working directory lacked a [`crate::PortCaps`] grant.
    #[error("permission denied for {capability} on `{target}`")]
    PermissionDenied {
        /// Capability category (`"proc.spawn"`, `"proc.env"`, or `"fs.read"`).
        capability: &'static str,
        /// Rejected target string.
        target: String,
    },
    /// Stop grace period was zero (`grace > 0` required per `design/03-06 §6.5`).
    #[error("kill(#term, grace:) requires strictly positive grace duration (> 0 ns)")]
    InvalidGrace,
    /// Cumulative captured `stdout + stderr` exceeded configured or heap memory budget.
    #[error("process output of {bytes} bytes exceeds remaining budget ({limit} bytes)")]
    BudgetExceeded {
        /// Observed cumulative output bytes.
        bytes: usize,
        /// Remaining permitted byte budget.
        limit: usize,
    },
    /// Underlying OS process or pipe I/O failure mapped to canonical [`IoReason`].
    #[error("process I/O error during {op} on `{target}` ({reason}): {text}")]
    Io {
        /// Operation name.
        op: &'static str,
        /// Target executable or operation description.
        target: String,
        /// Closed canonical [`IoReason`].
        reason: IoReason,
        /// Diagnostic error detail.
        text: String,
    },
    /// Registered child process slot was already stopped/reaped or invalid.
    #[error("process resource handle slot {slot} is already closed")]
    ClosedHandle {
        /// Table slot index.
        slot: usize,
    },
    /// Resource finalizer registry error.
    #[error(transparent)]
    Resource(#[from] ResourceError),
}

impl ProcError {
    /// Returns `Some(RtError::OutOfMemory)` when this failure is a budget violation.
    #[must_use]
    pub const fn to_rt_error(&self) -> Option<RtError> {
        match self {
            Self::BudgetExceeded { bytes, .. } => Some(RtError::OutOfMemory { bytes: *bytes }),
            _ => None,
        }
    }

    /// Maps this error to its canonical built-in failure atom [`Word`].
    #[must_use]
    pub const fn to_atom(&self) -> Word {
        let id = match self {
            Self::PermissionDenied { .. } => builtin_atom::PERMISSION_DENIED,
            Self::InvalidGrace => builtin_atom::INVALID_LIMIT,
            Self::BudgetExceeded { .. } => builtin_atom::ALLOC_FAILED,
            Self::Io { .. } | Self::ClosedHandle { .. } | Self::Resource(_) => {
                builtin_atom::IO_ERROR
            }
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
            Self::BudgetExceeded { bytes, limit } => PortError::BudgetExceeded {
                bytes: *bytes,
                limit: *limit,
            },
            Self::InvalidGrace => PortError::InvalidPath {
                path: "grace_ns=0".to_owned(),
            },
            Self::Io {
                op, reason, text, ..
            } => PortError::Io {
                op,
                detail: format!("{reason}: {text}"),
            },
            Self::ClosedHandle { slot } => PortError::Io {
                op: "proc.handle",
                detail: format!("closed handle slot {slot}"),
            },
            Self::Resource(err) => PortError::Io {
                op: "proc.registry",
                detail: err.to_string(),
            },
        }
    }
}

pub(crate) fn map_proc_res<T>(
    res: io::Result<T>,
    op: &'static str,
    target: &str,
) -> Result<T, ProcError> {
    match res {
        Ok(v) => Ok(v),
        Err(err) => Err(map_proc_io(op, target, &err)),
    }
}

pub(crate) fn map_proc_io(op: &'static str, target: &str, err: &io::Error) -> ProcError {
    let reason = IoReason::from_io_error(err)
        .unwrap_or_else(|_| IoReason::Other(err.raw_os_error().unwrap_or(0)));
    ProcError::Io {
        op,
        target: target.to_owned(),
        reason,
        text: err.to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn map_proc_io_internal_os_faults_are_non_retryable_other() {
        let efault = io::Error::from_raw_os_error(14);
        let err = map_proc_io("proc.spawn", "/bin/true", &efault);
        assert!(matches!(
            err,
            ProcError::Io {
                reason: IoReason::Other(14),
                ..
            }
        ));
        assert!(!IoReason::Other(14).is_retryable());
        let eintr = io::Error::new(io::ErrorKind::Interrupted, "interrupted");
        let err2 = map_proc_io("proc.wait", "/bin/true", &eintr);
        assert!(matches!(
            err2,
            ProcError::Io {
                reason: IoReason::Other(0),
                ..
            }
        ));
    }
}
