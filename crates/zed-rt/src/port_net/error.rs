//! Error types, budget checks, and [`IoReason`] mapping for [`super::NetHost`]
//! (`R5-01a/net-proc`, `design/03-06 §6.2`).

#![forbid(unsafe_code)]

use std::io::{self, ErrorKind};

use thiserror::Error;

use crate::heap::{RtError, RtHeap};
use crate::iter_drop::ResourceError;
use crate::port_cap::PortError;
use crate::port_types::IoReason;
use crate::word::{Word, builtin_atom};

/// Error returned by capability-checked TCP/UDP port operations.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum NetError {
    /// Endpoint was not authorized by [`crate::PortCaps::net_connect`] or [`crate::PortCaps::net_listen`].
    #[error("permission denied for {capability} on `{target}`")]
    PermissionDenied {
        /// Capability category (`"net.connect"` or `"net.listen"`).
        capability: &'static str,
        /// Rejected endpoint address.
        target: String,
    },
    /// Underlying socket I/O error mapped into the closed 17-variant [`IoReason`].
    #[error("network I/O error during {op} on `{addr}` ({reason}): {text}")]
    Io {
        /// Operation name.
        op: &'static str,
        /// Socket address context.
        addr: String,
        /// Closed canonical [`IoReason`].
        reason: IoReason,
        /// Diagnostic error detail.
        text: String,
    },
    /// Configured connect, read, or write timeout expired (`#timeout`).
    #[error("network timeout during {op} on `{addr}`")]
    Timeout {
        /// Operation name.
        op: &'static str,
        /// Socket address context.
        addr: String,
    },
    /// Required socket buffer exceeded `max_bytes` or [`RtHeap::remaining_budget`] (`#allocFailed`).
    #[error("network buffer of {bytes} bytes exceeds remaining budget ({limit} bytes)")]
    BudgetExceeded {
        /// Required buffer size in bytes.
        bytes: usize,
        /// Remaining permitted byte budget.
        limit: usize,
    },
    /// Registered socket handle was already closed or belonged to a different handle kind.
    #[error("network resource handle slot {slot} is closed or incompatible")]
    ClosedHandle {
        /// Table slot index.
        slot: usize,
    },
    /// Resource finalizer registry rejected handle registration or dependency edge.
    #[error(transparent)]
    Resource(#[from] ResourceError),
}

impl NetError {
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
            Self::Timeout { .. } => builtin_atom::TIMEOUT,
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
            Self::Timeout { op, addr } => PortError::Io {
                op,
                detail: format!("#timeout on {addr}"),
            },
            Self::Io {
                op, reason, text, ..
            } => PortError::Io {
                op,
                detail: format!("{reason}: {text}"),
            },
            Self::ClosedHandle { slot } => PortError::Io {
                op: "net.handle",
                detail: format!("closed handle slot {slot}"),
            },
            Self::Resource(err) => PortError::Io {
                op: "net.registry",
                detail: err.to_string(),
            },
        }
    }
}

pub(super) fn check_alloc_budget(
    needed: usize,
    max_bytes: usize,
    heap: Option<&RtHeap>,
) -> Result<(), NetError> {
    let limit = match heap.and_then(RtHeap::remaining_budget) {
        Some(rem) => max_bytes.min(rem),
        None => max_bytes,
    };
    if needed > limit {
        return Err(NetError::BudgetExceeded {
            bytes: needed,
            limit,
        });
    }
    Ok(())
}

pub(super) fn map_net_res<T>(
    res: io::Result<T>,
    op: &'static str,
    addr: &str,
    expect_timeout: bool,
) -> Result<T, NetError> {
    match res {
        Ok(val) => Ok(val),
        Err(err) => Err(map_net_io(op, addr, &err, expect_timeout)),
    }
}

pub(super) fn map_net_io(
    op: &'static str,
    addr: &str,
    err: &io::Error,
    expect_timeout: bool,
) -> NetError {
    if expect_timeout && matches!(err.kind(), ErrorKind::TimedOut | ErrorKind::WouldBlock) {
        return NetError::Timeout {
            op,
            addr: addr.to_owned(),
        };
    }
    let reason = IoReason::from_io_error(err)
        .unwrap_or_else(|_| IoReason::Other(err.raw_os_error().unwrap_or(0)));
    NetError::Io {
        op,
        addr: addr.to_owned(),
        reason,
        text: err.to_string(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn map_net_io_internal_os_faults_are_non_retryable_other() {
        let ebadf = io::Error::from_raw_os_error(9);
        let err = map_net_io("net.read", "127.0.0.1:0", &ebadf, false);
        assert!(matches!(
            err,
            NetError::Io {
                reason: IoReason::Other(9),
                ..
            }
        ));
        assert!(!IoReason::Other(9).is_retryable());
        let eintr = io::Error::new(ErrorKind::Interrupted, "interrupted");
        let err2 = map_net_io("net.read", "127.0.0.1:0", &eintr, false);
        assert!(matches!(
            err2,
            NetError::Io {
                reason: IoReason::Other(0),
                ..
            }
        ));
    }
}
