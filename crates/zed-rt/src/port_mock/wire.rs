//! Low-level bounds-checked binary decoder and `ZEDRLOG3` wave-boundary & R5 event
//! payload definitions (`R5-01a/test-doubles`, `design/03-06 §6.10`, `design/05-05 §5.1`).

#![forbid(unsafe_code)]

use crate::port_cap::PortError;
use crate::port_fs::{DirEdit, DirEntry};
use crate::port_log::LogMode;
use crate::port_proc::ProcStatus;
use crate::port_types::{IoReason, PortAck};
use crate::replay_codec::{PORT_ERR_IO, PORT_ERR_REPLAY_MISMATCH};
use crate::store::StoreRow;

/// Wire framing version of a binary replay log.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ReplayFormatVersion {
    /// Legacy `ZEDRLOG1` format (R1 events only, no initial monotonic anchor).
    V1,
    /// `ZEDRLOG2` format (R1 events + optional initial monotonic clock anchor).
    V2,
    /// `ZEDRLOG3` format (R1 + wave boundaries + all R5 capability port & policy events).
    V3,
}

/// Deterministic wave-boundary stamp `(wave_epoch, arrival_seq)` recorded in `ZEDRLOG3`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ReplayWaveStamp {
    /// Monotonically increasing wave epoch identifier.
    pub wave_epoch: u64,
    /// Deterministic arrival sequence number within `wave_epoch`.
    pub arrival_seq: u64,
}

impl ReplayWaveStamp {
    /// Constructs a wave stamp from `(wave_epoch, arrival_seq)`.
    #[must_use]
    pub const fn new(wave_epoch: u64, arrival_seq: u64) -> Self {
        Self {
            wave_epoch,
            arrival_seq,
        }
    }
}

/// Directory and file-deletion operation kind captured in `ZEDRLOG3`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReplayFsDirOp {
    /// Sorted directory listing (`fs::dir[path]`).
    List,
    /// Directory edit mutation (`#create`, `#createParents`, `#remove`, `#removeTree`).
    Edit(DirEdit),
    /// Regular file or symlink deletion (`fs::file[path] <- #delete`).
    Delete,
}

/// Recorded R5 filesystem directory/delete event (`ZEDRLOG3` tag 12).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FsDirEvent {
    /// Operation kind.
    pub op: ReplayFsDirOp,
    /// Normalized virtual or sandboxed target path.
    pub path: String,
    /// Sorted directory entries returned on successful `List` (empty otherwise).
    pub entries: Vec<DirEntry>,
    /// Optional canonical [`IoReason`] failure observed during the operation.
    pub reason: Option<IoReason>,
}

/// Network socket operation kind captured in `ZEDRLOG3`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReplayNetOp {
    /// Outbound TCP connection establishment.
    TcpConnect,
    /// Local TCP listener bind/listen.
    TcpListen,
    /// Outbound TCP payload send.
    TcpSend,
    /// Inbound TCP payload receive.
    TcpRecv,
    /// Outbound UDP datagram send.
    UdpSend,
    /// Inbound UDP datagram receive.
    UdpRecv,
}

/// Recorded R5 network operation event (`ZEDRLOG3` tag 13).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NetEvent {
    /// Socket operation kind.
    pub op: ReplayNetOp,
    /// Target or local endpoint string (`host:port`).
    pub addr: String,
    /// Sent or received payload bytes.
    pub payload: Vec<u8>,
    /// Observed acknowledgment or failure atom (`#ok`, `#ioError`, `#timeout`, `#full`).
    pub ack: PortAck,
}

/// Recorded R5 child process execution event (`ZEDRLOG3` tag 14).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProcEvent {
    /// Normalized absolute executable path.
    pub executable: String,
    /// Explicit direct argument vector.
    pub args: Vec<String>,
    /// Captured `stdout` bytes.
    pub stdout: Vec<u8>,
    /// Captured `stderr` bytes.
    pub stderr: Vec<u8>,
    /// Normative child termination status.
    pub status: ProcStatus,
}

/// Store operation kind captured in `ZEDRLOG3`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReplayStoreOp {
    /// Key lookup (`Store::get`).
    Get,
    /// Atomic transaction commit writing a row.
    CommitPut,
    /// Atomic transaction commit deleting a row.
    CommitDelete,
    /// Explicit transaction rollback or Step-2 `onAbort`.
    Rollback,
}

/// Recorded R5 transactional store event (`ZEDRLOG3` tag 15).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreEvent {
    /// Store operation kind.
    pub op: ReplayStoreOp,
    /// Primary key targeted by the operation.
    pub key: String,
    /// Observed store generation after the operation.
    pub generation: u64,
    /// Row read or written, or `None` when absent/deleted/rolled back.
    pub row: Option<StoreRow>,
    /// `true` iff the operation terminated with optimistic `#collision`.
    pub collision: bool,
}

/// Recorded R5 structured log emission or cancellation marker (`ZEDRLOG3` tag 16).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LogEvent {
    /// Emission discipline (`Precise` or `AsObserved`).
    pub mode: LogMode,
    /// Canonical keypath coordinates.
    pub keypath: Vec<u64>,
    /// Rendered `<keypath> <escaped>\n` line.
    pub rendered: String,
    /// `true` iff this record is a speculative `<region> discarded` marker.
    pub discarded: bool,
}

/// Recorded deterministic `seededRandom` Threefish-256 draw (`ZEDRLOG3` tag 17).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RandomEvent {
    /// Keypath coordinates used to derive the draw key.
    pub keypath: Vec<u64>,
    /// Monotonic per-keypath draw sequence index.
    pub draw_index: u64,
    /// Exact bytes produced by the draw.
    pub bytes: Vec<u8>,
}

/// Port resilience combinator kind captured in `ZEDRLOG3`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReplayPolicyKind {
    /// `@timeout(d)` deadline check.
    Timeout,
    /// `retry(n, backoff:)` policy decision.
    Retry,
    /// `hedge(timeout:)` raced hedge decision.
    Hedge,
    /// `breaker(failures:, open:)` state transition.
    Breaker,
    /// `rate(n, per:)` token-bucket decision.
    RateLimit,
    /// `bound(n)` queue/concurrency decision.
    Bound,
}

/// Deterministic resilience policy outcome captured in `ZEDRLOG3`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ReplayPolicyOutcome {
    /// Policy admitted or completed the operation cleanly (`#ok`).
    Ok,
    /// Policy timed out (`#timeout`).
    Timeout,
    /// Bounded queue or concurrency limit rejected the operation (`#full`).
    Full,
    /// Circuit breaker fast-failed the operation (`#breakerOpen`).
    BreakerOpen,
    /// Token-bucket rate limiter rejected the call with backpressure (`#full`).
    RateLimited,
    /// Underlying port I/O error carrying a canonical [`IoReason`].
    IoError(IoReason),
    /// Static or dynamic contract mismatch (`#contractMismatch`).
    ContractMismatch,
}

/// Recorded R5 port resilience policy event (`ZEDRLOG3` tag 18).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PolicyEvent {
    /// Resilience combinator kind.
    pub kind: ReplayPolicyKind,
    /// Target port or operation label.
    pub target: String,
    /// Virtual monotonic clock timestamp in nanoseconds when the decision occurred.
    pub clock_ns: u64,
    /// Deterministic policy outcome.
    pub outcome: ReplayPolicyOutcome,
}

pub(crate) fn push_bytes(out: &mut Vec<u8>, data: &[u8]) {
    out.extend_from_slice(&(data.len() as u64).to_le_bytes());
    out.extend_from_slice(data);
}

pub(crate) fn push_opt_bytes(out: &mut Vec<u8>, opt: Option<&[u8]>) {
    match opt {
        Some(data) => {
            out.push(1);
            push_bytes(out, data);
        }
        None => out.push(0),
    }
}

pub(crate) fn push_tag_pair(out: &mut Vec<u8>, tag: u8, a: &[u8], b: &[u8]) {
    out.push(tag);
    push_bytes(out, a);
    push_bytes(out, b);
}

/// Bounds-checked binary cursor used across `ZEDRLOG1`, `ZEDRLOG2`, and `ZEDRLOG3`.
pub(crate) struct Decoder<'a> {
    bytes: &'a [u8],
    pub(crate) pos: usize,
}

impl<'a> Decoder<'a> {
    pub(crate) const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    pub(crate) const fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }

    pub(crate) fn read_slice(
        &mut self,
        len: usize,
        detail: &'static str,
    ) -> Result<&'a [u8], PortError> {
        let end = self
            .pos
            .checked_add(len)
            .filter(|&e| e <= self.bytes.len())
            .ok_or(PortError::CorruptReplayLog {
                offset: self.pos,
                detail,
            })?;
        let slice = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    pub(crate) fn read_fixed<const N: usize>(
        &mut self,
        detail: &'static str,
    ) -> Result<[u8; N], PortError> {
        let slice = self.read_slice(N, detail)?;
        let mut buf = [0u8; N];
        buf.copy_from_slice(slice);
        Ok(buf)
    }

    pub(crate) fn read_u8(&mut self, detail: &'static str) -> Result<u8, PortError> {
        Ok(self.read_fixed::<1>(detail)?[0])
    }

    pub(crate) fn read_i32(&mut self, detail: &'static str) -> Result<i32, PortError> {
        Ok(i32::from_le_bytes(self.read_fixed::<4>(detail)?))
    }

    pub(crate) fn read_i64(&mut self, detail: &'static str) -> Result<i64, PortError> {
        Ok(i64::from_le_bytes(self.read_fixed::<8>(detail)?))
    }

    pub(crate) fn read_u64(&mut self, detail: &'static str) -> Result<u64, PortError> {
        Ok(u64::from_le_bytes(self.read_fixed::<8>(detail)?))
    }

    pub(crate) fn read_checked_count(
        &mut self,
        min_item_bytes: usize,
        detail: &'static str,
    ) -> Result<usize, PortError> {
        let start = self.pos;
        let raw = self.read_u64(detail)?;
        let count = usize::try_from(raw)
            .ok()
            .filter(|&c| {
                c.checked_mul(min_item_bytes)
                    .is_some_and(|need| need <= self.remaining())
            })
            .ok_or(PortError::CorruptReplayLog {
                offset: start,
                detail,
            })?;
        Ok(count)
    }

    pub(crate) fn read_vec(&mut self, detail: &'static str) -> Result<Vec<u8>, PortError> {
        let len_u64 = self.read_u64(detail)?;
        let len = usize::try_from(len_u64).unwrap_or(usize::MAX);
        Ok(self.read_slice(len, detail)?.to_vec())
    }

    pub(crate) fn read_string(&mut self, detail: &'static str) -> Result<String, PortError> {
        let start = self.pos;
        let raw = self.read_vec(detail)?;
        String::from_utf8(raw).map_err(|_| PortError::CorruptReplayLog {
            offset: start,
            detail: "invalid UTF-8 string in replay log",
        })
    }

    pub(crate) fn read_flag(&mut self, detail: &'static str) -> Result<bool, PortError> {
        let start = self.pos;
        match self.read_u8(detail)? {
            0 => Ok(false),
            1 => Ok(true),
            _ => Err(PortError::CorruptReplayLog {
                offset: start,
                detail: "invalid boolean flag in replay log",
            }),
        }
    }

    pub(crate) fn read_err_kind(&mut self) -> Result<u8, PortError> {
        let start = self.pos;
        let kind = self.read_u8("missing port_error kind")?;
        if (PORT_ERR_IO..=PORT_ERR_REPLAY_MISMATCH).contains(&kind) {
            Ok(kind)
        } else {
            Err(PortError::CorruptReplayLog {
                offset: start,
                detail: "unknown port_error kind",
            })
        }
    }
}
