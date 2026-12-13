//! Scripted deterministic fault injection covering all 17 canonical [`IoReason`]
//! variants plus `#timeout`, `#full`, `#breakerOpen`, `#collision`, `#permissionDenied`,
//! and `#allocFailed` (`R5-01a/test-doubles`, `design/03-06 §§6.2, 6.10`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, VecDeque};

use crate::port_cap::PortError;
use crate::port_fs::FsError;
use crate::port_net::NetError;
use crate::port_policy::PolicyError;
use crate::port_proc::ProcError;
use crate::port_types::{IoReason, PortAck};
use crate::store::StoreError;
use crate::word::{Word, builtin_atom};

/// Port operation target receiving scripted fault outcomes from [`FaultScript`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FaultTarget {
    /// `stdin` line read.
    Stdin,
    /// `stdout` write.
    Stdout,
    /// `stderr` write.
    Stderr,
    /// `clock` query.
    Clock,
    /// File read (`fs.read`).
    FsRead,
    /// File write (`fs.write`).
    FsWrite,
    /// Directory list or mutation (`fs.dir`).
    FsDir,
    /// File or symlink delete (`fs.delete`).
    FsDelete,
    /// Outbound TCP connect.
    NetConnect,
    /// Local TCP/UDP listen or bind.
    NetListen,
    /// Outbound TCP/UDP send.
    NetSend,
    /// Inbound TCP/UDP receive.
    NetRecv,
    /// Direct child process execution.
    ProcRun,
    /// Store row read.
    StoreGet,
    /// Store transaction commit.
    StoreCommit,
    /// Structured log emission.
    Log,
    /// Deterministic POSIX signal polling.
    Signal,
}

/// Deterministic fault injectable by [`FaultScript`] into in-memory port doubles
/// and real [`crate::port_policy`] resilience state machines.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MockFault {
    /// Any of the 17 closed [`IoReason`] variants (`#notFound`..=`#other(code)`).
    Io(IoReason),
    /// Configured deadline expired (`#timeout`).
    Timeout,
    /// Bounded queue or concurrency capacity exhausted (`#full`).
    Full,
    /// Circuit breaker fast-failed the operation (`#breakerOpen`).
    BreakerOpen {
        /// Remaining cooldown nanoseconds before half-open probe.
        retry_after_ns: u64,
    },
    /// Optimistic store write or unique-index collision (`#collision`).
    Collision {
        /// Conflicting primary key.
        key: String,
    },
    /// Capability or OS permission denial (`#permissionDenied`).
    PermissionDenied {
        /// Capability category name.
        capability: &'static str,
        /// Denied target path or endpoint.
        target: String,
    },
    /// Memory or buffer budget exhaustion (`#allocFailed`).
    BudgetExceeded {
        /// Required byte count.
        bytes: usize,
        /// Remaining permitted limit.
        limit: usize,
    },
}

impl MockFault {
    /// Converts this fault to its canonical built-in failure atom [`Word`].
    #[must_use]
    pub const fn to_atom_word(&self) -> Word {
        match self {
            Self::Io(reason) => reason.to_atom_word(),
            Self::Timeout => Word::atom(builtin_atom::TIMEOUT),
            Self::Full => Word::atom(builtin_atom::FULL),
            Self::BreakerOpen { .. } => Word::atom(builtin_atom::BREAKER_OPEN),
            Self::Collision { .. } => Word::atom(builtin_atom::COLLISION),
            Self::PermissionDenied { .. } => Word::atom(builtin_atom::PERMISSION_DENIED),
            Self::BudgetExceeded { .. } => Word::atom(builtin_atom::ALLOC_FAILED),
        }
    }

    /// Converts this fault into a [`PortAck`] for output push semantics.
    #[must_use]
    pub const fn to_port_ack(&self) -> PortAck {
        match self {
            Self::Io(reason) => PortAck::IoError(*reason),
            Self::Timeout => PortAck::Timeout,
            Self::Full => PortAck::Full,
            Self::BreakerOpen { .. } => PortAck::IoError(IoReason::Busy),
            Self::Collision { .. } => PortAck::IoError(IoReason::Exists),
            Self::PermissionDenied { .. } => PortAck::IoError(IoReason::Denied),
            Self::BudgetExceeded { .. } => PortAck::IoError(IoReason::Limit),
        }
    }

    /// Converts this fault into a [`PolicyError`] anchored at monotonic timestamp `now_ns`.
    #[must_use]
    pub const fn to_policy_error(&self, now_ns: u64) -> PolicyError {
        match self {
            Self::Io(reason) => PolicyError::Io(*reason),
            Self::Timeout => PolicyError::Timeout {
                deadline_ns: now_ns,
                observed_ns: now_ns,
            },
            Self::Full => PolicyError::Full { capacity: 0 },
            Self::BreakerOpen { retry_after_ns } => PolicyError::BreakerOpen {
                retry_after_ns: *retry_after_ns,
            },
            Self::Collision { .. } => PolicyError::Io(IoReason::Exists),
            Self::PermissionDenied { .. } => PolicyError::Io(IoReason::Denied),
            Self::BudgetExceeded { .. } => PolicyError::Io(IoReason::Limit),
        }
    }

    /// Converts this fault into a crate-wide [`PortError`].
    #[must_use]
    pub fn to_port_error(&self, op: &'static str, target: &str) -> PortError {
        match self {
            Self::Io(IoReason::NotFound) => PortError::NotFound {
                path: target.to_owned(),
            },
            Self::Io(reason) => PortError::Io {
                op,
                detail: format!("{reason}"),
            },
            Self::Timeout => PortError::Io {
                op,
                detail: "#timeout".to_owned(),
            },
            Self::Full => PortError::Io {
                op,
                detail: "#full".to_owned(),
            },
            Self::BreakerOpen { retry_after_ns } => PortError::Io {
                op,
                detail: format!("#breakerOpen({retry_after_ns}ns)"),
            },
            Self::Collision { key } => PortError::Io {
                op,
                detail: format!("#collision({key})"),
            },
            Self::PermissionDenied {
                capability,
                target: denied,
            } => PortError::PermissionDenied {
                capability,
                target: denied.clone(),
            },
            Self::BudgetExceeded { bytes, limit } => PortError::BudgetExceeded {
                bytes: *bytes,
                limit: *limit,
            },
        }
    }

    /// Converts this fault into a structured [`FsError`].
    #[must_use]
    pub fn to_fs_error(&self, op: &'static str, path: &str) -> FsError {
        match self {
            Self::PermissionDenied { capability, target } => FsError::PermissionDenied {
                capability,
                target: target.clone(),
            },
            Self::BudgetExceeded { bytes, limit } => FsError::BudgetExceeded {
                bytes: *bytes,
                limit: *limit,
            },
            Self::Io(reason) => FsError::Io {
                op,
                path: path.to_owned(),
                reason: *reason,
                text: format!("injected fault {reason}"),
            },
            other => {
                let reason = match other.to_port_ack() {
                    PortAck::IoError(r) => r,
                    PortAck::Timeout => IoReason::Lost,
                    PortAck::Full | PortAck::Ok => IoReason::Limit,
                };
                FsError::Io {
                    op,
                    path: path.to_owned(),
                    reason,
                    text: format!("injected fault {other:?}"),
                }
            }
        }
    }

    /// Converts this fault into a structured [`NetError`].
    #[must_use]
    pub fn to_net_error(&self, op: &'static str, addr: &str) -> NetError {
        match self {
            Self::PermissionDenied { capability, target } => NetError::PermissionDenied {
                capability,
                target: target.clone(),
            },
            Self::Timeout => NetError::Timeout {
                op,
                addr: addr.to_owned(),
            },
            Self::BudgetExceeded { bytes, limit } => NetError::BudgetExceeded {
                bytes: *bytes,
                limit: *limit,
            },
            Self::Io(reason) => NetError::Io {
                op,
                addr: addr.to_owned(),
                reason: *reason,
                text: format!("injected fault {reason}"),
            },
            other => NetError::Io {
                op,
                addr: addr.to_owned(),
                reason: IoReason::Busy,
                text: format!("injected fault {other:?}"),
            },
        }
    }

    /// Converts this fault into a structured [`ProcError`].
    #[must_use]
    pub fn to_proc_error(&self, op: &'static str, executable: &str) -> ProcError {
        match self {
            Self::PermissionDenied { capability, target } => ProcError::PermissionDenied {
                capability,
                target: target.clone(),
            },
            Self::BudgetExceeded { bytes, limit } => ProcError::BudgetExceeded {
                bytes: *bytes,
                limit: *limit,
            },
            Self::Io(reason) => ProcError::Io {
                op,
                target: executable.to_owned(),
                reason: *reason,
                text: format!("injected fault {reason}"),
            },
            other => ProcError::Io {
                op,
                target: executable.to_owned(),
                reason: IoReason::Busy,
                text: format!("injected fault {other:?}"),
            },
        }
    }

    /// Converts this fault into a structured [`StoreError`].
    #[must_use]
    pub fn to_store_error(&self, default_key: &str) -> StoreError {
        match self {
            Self::Collision { key } => StoreError::Collision {
                key: key.clone(),
                detail: "injected store collision".to_owned(),
            },
            Self::Io(IoReason::NotFound) => StoreError::NotFound {
                key: default_key.to_owned(),
            },
            other => StoreError::ContractMismatch {
                detail: format!("injected store fault {other:?}"),
            },
        }
    }
}

/// Deterministic FIFO queue of scripted fault/success outcomes per [`FaultTarget`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FaultScript {
    queues: BTreeMap<FaultTarget, VecDeque<Option<MockFault>>>,
}

impl FaultScript {
    /// Creates an empty fault script (every port operation executes normally).
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Appends one injected fault to `target`'s FIFO script queue.
    pub fn push_fault(&mut self, target: FaultTarget, fault: MockFault) {
        self.queues
            .entry(target)
            .or_default()
            .push_back(Some(fault));
    }

    /// Appends one pass-through (`Ok`) step to `target`'s FIFO script queue.
    pub fn push_ok(&mut self, target: FaultTarget) {
        self.queues.entry(target).or_default().push_back(None);
    }

    /// Appends an ordered sequence of `Some(fault)` / `None` (pass-through) outcomes.
    pub fn push_sequence(
        &mut self,
        target: FaultTarget,
        seq: impl IntoIterator<Item = Option<MockFault>>,
    ) {
        self.queues.entry(target).or_default().extend(seq);
    }

    /// Pops the next scripted outcome for `target` (`None` means execute normally).
    pub fn next_fault(&mut self, target: FaultTarget) -> Option<MockFault> {
        self.queues.get_mut(&target)?.pop_front().flatten()
    }

    /// Returns the number of queued script steps remaining for `target`.
    #[must_use]
    pub fn pending_len(&self, target: FaultTarget) -> usize {
        self.queues.get(&target).map_or(0, VecDeque::len)
    }
}
