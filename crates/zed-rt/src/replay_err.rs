//! Exhaustive [`PortError`] <-> [`ReplayEvent`] classification and decoding.

use crate::port_cap::PortError;
use crate::replay_codec::{
    PORT_ERR_BUDGET_EXCEEDED, PORT_ERR_INVALID_PATH, PORT_ERR_IO, PORT_ERR_NOT_FOUND,
    PORT_ERR_PERMISSION_DENIED, PORT_ERR_REPLAY_MISMATCH, ReplayEvent,
};

const KNOWN_CAPABILITIES: [&str; 20] = [
    "stdin",
    "stdout",
    "stderr",
    "clock",
    "fs.read",
    "fs.write",
    "fs.dir",
    "net.connect",
    "net.listen",
    "proc.spawn",
    "proc.env",
    "env",
    "log",
    "pmu",
    "signal",
    "store",
    "stdin.read_line",
    "stdout.write",
    "stderr.write",
    "clock.now",
];

pub(crate) fn static_capability(cap: &str, fallback: &'static str) -> &'static str {
    KNOWN_CAPABILITIES
        .iter()
        .copied()
        .find(|&known| known == cap)
        .unwrap_or(fallback)
}

fn classify_port_error(err: &PortError) -> (u8, &'static str, String) {
    match err {
        PortError::PermissionDenied { capability, target } => {
            (PORT_ERR_PERMISSION_DENIED, *capability, target.clone())
        }
        PortError::NotFound { path } => (PORT_ERR_NOT_FOUND, "", path.clone()),
        PortError::InvalidPath { path } => (PORT_ERR_INVALID_PATH, "", path.clone()),
        PortError::Io { detail, .. } => (PORT_ERR_IO, "", detail.clone()),
        PortError::BudgetExceeded { bytes, limit } => {
            (PORT_ERR_BUDGET_EXCEEDED, "", format!("{bytes}:{limit}"))
        }
        PortError::ReplayMismatch { index, detail } => {
            (PORT_ERR_REPLAY_MISMATCH, "", format!("{index}:{detail}"))
        }
        PortError::CorruptReplayLog { offset, detail } => (
            PORT_ERR_IO,
            "",
            format!("corrupt replay log at {offset}: {detail}"),
        ),
    }
}

pub(crate) fn encode_port_error_event(
    op: &'static str,
    target: &str,
    err: &PortError,
) -> ReplayEvent {
    match err {
        PortError::BudgetExceeded { bytes, limit } => ReplayEvent::BudgetExceeded {
            op: op.to_owned(),
            target: target.to_owned(),
            bytes: *bytes as u64,
            limit: *limit as u64,
        },
        PortError::PermissionDenied {
            capability,
            target: err_target,
        } => ReplayEvent::PermissionError {
            op: op.to_owned(),
            capability: (*capability).to_owned(),
            target: err_target.clone(),
        },
        other => {
            let (kind, _, detail) = classify_port_error(other);
            ReplayEvent::PortError {
                op: op.to_owned(),
                target: target.to_owned(),
                kind,
                detail,
            }
        }
    }
}

pub(crate) fn encode_write_error_event(
    op: &'static str,
    target: &str,
    bytes: &[u8],
    err: &PortError,
) -> ReplayEvent {
    let (kind, capability, detail) = classify_port_error(err);
    ReplayEvent::WriteError {
        op: op.to_owned(),
        target: target.to_owned(),
        bytes: bytes.to_vec(),
        kind,
        capability: capability.to_owned(),
        detail,
    }
}

pub(crate) fn decode_port_error_event(
    op: &'static str,
    target: &str,
    kind: u8,
    capability: &str,
    detail: &str,
) -> PortError {
    match kind {
        PORT_ERR_PERMISSION_DENIED => PortError::PermissionDenied {
            capability: static_capability(capability, op),
            target: if detail.is_empty() {
                target.to_owned()
            } else {
                detail.to_owned()
            },
        },
        PORT_ERR_NOT_FOUND => PortError::NotFound {
            path: if detail.is_empty() {
                target.to_owned()
            } else {
                detail.to_owned()
            },
        },
        PORT_ERR_BUDGET_EXCEEDED => {
            let (b, l) = detail
                .split_once(':')
                .and_then(|(a, b)| Some((a.parse().ok()?, b.parse().ok()?)))
                .unwrap_or((0, 0));
            PortError::BudgetExceeded { bytes: b, limit: l }
        }
        PORT_ERR_INVALID_PATH => PortError::InvalidPath {
            path: detail.to_owned(),
        },
        PORT_ERR_REPLAY_MISMATCH => {
            let (index, msg) = detail
                .split_once(':')
                .and_then(|(i, m)| Some((i.parse().ok()?, m.to_owned())))
                .unwrap_or_else(|| (0, detail.to_owned()));
            PortError::ReplayMismatch { index, detail: msg }
        }
        _ => PortError::Io {
            op,
            detail: detail.to_owned(),
        },
    }
}
