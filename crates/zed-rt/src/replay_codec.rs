//! Lossless versioned binary encoding and bounds-checked decoding for [`ReplayLog`].

use crate::port_cap::{ClockReading, PortError};
use crate::port_mock::codec_v3::{
    decode_v3_event, encode_v3_event, is_v3_event, is_v3_tag, zedrlog3_checksum,
};
use crate::port_mock::wire::{Decoder, push_bytes, push_opt_bytes, push_tag_pair};
pub use crate::port_mock::wire::{
    FsDirEvent, LogEvent, NetEvent, PolicyEvent, ProcEvent, RandomEvent, ReplayFormatVersion,
    ReplayFsDirOp, ReplayNetOp, ReplayPolicyKind, ReplayPolicyOutcome, ReplayStoreOp,
    ReplayWaveStamp, StoreEvent,
};

const REPLAY_MAGIC_V1: [u8; 8] = *b"ZEDRLOG1";
const REPLAY_MAGIC_V2: [u8; 8] = *b"ZEDRLOG2";
const REPLAY_HEADER_V3: [u8; 8] = *b"ZEDRLOG3";

const TAG_STDIN_READ: u8 = 1;
const TAG_FILE_READ: u8 = 2;
const TAG_CLOCK_NOW: u8 = 3;
const TAG_STDOUT_WRITE: u8 = 4;
const TAG_STDERR_WRITE: u8 = 5;
const TAG_FILE_WRITE: u8 = 6;
const TAG_PORT_ERROR: u8 = 7;
const TAG_BUDGET_EXCEEDED: u8 = 8;
const TAG_WRITE_ERROR: u8 = 9;
const TAG_PERMISSION_ERROR: u8 = 10;

/// Recorded non-capability inner-host I/O error kind discriminant.
pub const PORT_ERR_IO: u8 = 1;
/// Recorded OS-level permission error discriminant.
pub const PORT_ERR_PERMISSION_DENIED: u8 = 2;
/// Recorded missing-path error discriminant.
pub const PORT_ERR_NOT_FOUND: u8 = 3;
/// Recorded heap-budget exhaustion error discriminant.
pub const PORT_ERR_BUDGET_EXCEEDED: u8 = 4;
/// Recorded invalid-path error discriminant.
pub const PORT_ERR_INVALID_PATH: u8 = 5;
/// Recorded nested replay-mismatch error discriminant.
pub const PORT_ERR_REPLAY_MISMATCH: u8 = 6;

/// One recorded R1 port interaction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ReplayEvent {
    /// Line read from `stdin` (`None` represents EOF).
    StdinRead {
        /// Line content without trailing newline, or `None` at EOF.
        line: Option<String>,
    },
    /// File read at normalized `path` (`None` represents `#notFound`).
    FileRead {
        /// Normalized file path.
        path: String,
        /// Raw bytes returned, or `None` if the file was missing.
        content: Option<Vec<u8>>,
    },
    /// Clock timestamp reading.
    ClockNow(ClockReading),
    /// Bytes written to `stdout`.
    StdoutWrite {
        /// Written payload bytes.
        bytes: Vec<u8>,
    },
    /// Bytes written to `stderr`.
    StderrWrite {
        /// Written payload bytes.
        bytes: Vec<u8>,
    },
    /// File write at normalized `path`.
    FileWrite {
        /// Normalized file path.
        path: String,
        /// Written payload bytes.
        bytes: Vec<u8>,
    },
    /// Non-capability inner-host port failure recorded for faithful replay.
    PortError {
        /// Operation tag (`stdin.read_line`, `stdout.write`, `stderr.write`,
        /// `fs.read`, `fs.write`, `clock.now`).
        op: String,
        /// Normalized path or empty string for stream/clock ops.
        target: String,
        /// Error kind (`PORT_ERR_IO`..=`PORT_ERR_REPLAY_MISMATCH`).
        kind: u8,
        /// Diagnostic error detail string.
        detail: String,
    },
    /// Recorded bounded-read heap budget rejection preserving exact `(bytes, limit)`.
    BudgetExceeded {
        /// Operation tag (`stdin.read_line`, `fs.read`, `clock.now`).
        op: String,
        /// Normalized path or empty string for stream ops.
        target: String,
        /// Observed payload size in bytes.
        bytes: u64,
        /// Configured remaining heap byte limit.
        limit: u64,
    },
    /// Recorded write failure capturing the exact attempted payload bytes.
    WriteError {
        /// Write operation tag (`stdout.write`, `stderr.write`, `fs.write`).
        op: String,
        /// Normalized file path or empty string for `stdout`/`stderr`.
        target: String,
        /// Exact bytes the program attempted to write.
        bytes: Vec<u8>,
        /// Error kind (`PORT_ERR_IO`..=`PORT_ERR_REPLAY_MISMATCH`).
        kind: u8,
        /// Original capability category when `kind == PORT_ERR_PERMISSION_DENIED`.
        capability: String,
        /// Diagnostic error detail string.
        detail: String,
    },
    /// Recorded non-write permission failure preserving original `capability` and `target`.
    PermissionError {
        /// Operation tag (`stdin.read_line`, `fs.read`, `clock.now`).
        op: String,
        /// Original [`PortError::PermissionDenied`] capability string.
        capability: String,
        /// Denied target path or port name.
        target: String,
    },
    /// Wave-boundary marker `(wave_epoch, arrival_seq)` plus input batch digest (`ZEDRLOG3`).
    WaveBoundary {
        /// Deterministic wave boundary stamp.
        stamp: ReplayWaveStamp,
        /// Digest of wave inputs observed at the boundary.
        input_digest: u64,
    },
    /// Recorded R5 directory listing/edit or file deletion event (`ZEDRLOG3`).
    FsDir(FsDirEvent),
    /// Recorded R5 network connect/listen/send/recv interaction (`ZEDRLOG3`).
    Net(NetEvent),
    /// Recorded R5 child process execution record (`ZEDRLOG3`).
    Proc(ProcEvent),
    /// Recorded R5 transactional store operation (`ZEDRLOG3`).
    Store(StoreEvent),
    /// Recorded R5 structured log emission or speculative discard marker (`ZEDRLOG3`).
    Log(LogEvent),
    /// Recorded deterministic `seededRandom` Threefish-256 draw (`ZEDRLOG3`).
    Random(RandomEvent),
    /// Recorded R5 port resilience policy decision (`ZEDRLOG3`).
    Policy(PolicyEvent),
}

/// Ordered sequence of [`ReplayEvent`]s with lossless versioned binary encoding.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ReplayLog {
    pub(crate) initial_monotonic_ns: Option<u64>,
    pub(crate) events: Vec<ReplayEvent>,
}

impl ReplayLog {
    /// Creates an empty replay log.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            initial_monotonic_ns: None,
            events: Vec::new(),
        }
    }

    /// Creates a replay log from pre-built events.
    #[must_use]
    pub const fn from_events(events: Vec<ReplayEvent>) -> Self {
        Self {
            initial_monotonic_ns: None,
            events,
        }
    }

    /// Sets the session-start monotonic clock anchor.
    #[must_use]
    pub const fn with_initial_monotonic_ns(mut self, monotonic_ns: u64) -> Self {
        self.initial_monotonic_ns = Some(monotonic_ns);
        self
    }

    /// Returns the recorded session-start monotonic clock anchor, if present.
    #[must_use]
    pub const fn initial_monotonic_ns(&self) -> Option<u64> {
        self.initial_monotonic_ns
    }

    /// Appends one event to the log.
    pub fn push(&mut self, event: ReplayEvent) {
        self.events.push(event);
    }

    /// Borrowed slice of recorded events.
    #[must_use]
    pub fn events(&self) -> &[ReplayEvent] {
        &self.events
    }

    /// Number of recorded events.
    #[must_use]
    pub fn len(&self) -> usize {
        self.events.len()
    }

    /// Returns `true` if the log contains zero events.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.events.is_empty()
    }

    /// Returns `true` iff this log contains wave-boundary or R5 events requiring `ZEDRLOG3`.
    #[must_use]
    pub fn requires_v3(&self) -> bool {
        self.events.iter().any(is_v3_event)
    }

    /// Serializes the replay log into a self-describing lossless binary frame.
    ///
    /// Uses `ZEDRLOG3` automatically whenever wave-boundary or R5 events are present,
    /// and preserves `ZEDRLOG2` framing for pure R1 logs.
    #[must_use]
    pub fn encode(&self) -> Vec<u8> {
        if self.requires_v3() {
            self.encode_v3()
        } else {
            self.encode_with_header(&REPLAY_MAGIC_V2)
        }
    }

    /// Serializes the replay log unconditionally using `ZEDRLOG3` framing.
    #[must_use]
    pub fn encode_v3(&self) -> Vec<u8> {
        self.encode_with_header(&REPLAY_HEADER_V3)
    }

    fn encode_with_header(&self, header: &[u8; 8]) -> Vec<u8> {
        let overhead =
            17 + if self.initial_monotonic_ns.is_some() {
                8
            } else {
                0
            } + if header == &REPLAY_HEADER_V3 { 8 } else { 0 };
        let body: usize = self
            .events
            .iter()
            .map(crate::replay_ext_rec::encoded_event_len)
            .fold(0, usize::saturating_add);
        let mut out = Vec::with_capacity(overhead + body);
        out.extend_from_slice(header);
        match self.initial_monotonic_ns {
            Some(ns) => {
                out.push(1);
                out.extend_from_slice(&ns.to_le_bytes());
            }
            None => out.push(0),
        }
        out.extend_from_slice(&(self.events.len() as u64).to_le_bytes());
        for ev in &self.events {
            encode_event(&mut out, ev);
        }
        if header == &REPLAY_HEADER_V3 {
            out.extend_from_slice(&zedrlog3_checksum(&out).to_le_bytes());
        }
        out
    }

    /// Deserializes a `ZEDRLOG1`, `ZEDRLOG2`, or `ZEDRLOG3` binary replay log with full
    /// bounds, discriminant, anti-OOM, and UTF-8 validation.
    pub fn decode(bytes: &[u8]) -> Result<Self, PortError> {
        Self::decode_with_version(bytes).map(|(log, _)| log)
    }

    /// Deserializes a replay log and reports its detected [`ReplayFormatVersion`].
    pub fn decode_with_version(bytes: &[u8]) -> Result<(Self, ReplayFormatVersion), PortError> {
        let mut dec = Decoder::new(bytes);
        let header = dec.read_fixed::<8>("missing replay magic header")?;
        let (version, initial_monotonic_ns) =
            if header == REPLAY_HEADER_V3 || header == REPLAY_MAGIC_V2 {
                let init = if dec.read_flag("missing initial_monotonic_ns presence flag")? {
                    Some(dec.read_u64("truncated initial_monotonic_ns")?)
                } else {
                    None
                };
                let ver = if header == REPLAY_HEADER_V3 {
                    ReplayFormatVersion::V3
                } else {
                    ReplayFormatVersion::V2
                };
                (ver, init)
            } else if header == REPLAY_MAGIC_V1 {
                (ReplayFormatVersion::V1, None)
            } else {
                return Err(PortError::CorruptReplayLog {
                    offset: 0,
                    detail: "invalid replay magic header",
                });
            };
        let count_u64 = dec.read_u64("missing event count")?;
        let count = match usize::try_from(count_u64) {
            Ok(c) if c <= dec.remaining() => c,
            _ => {
                return Err(PortError::CorruptReplayLog {
                    offset: dec.pos,
                    detail: "declared event count exceeds remaining input",
                });
            }
        };
        let allow_v3 = version == ReplayFormatVersion::V3;
        let mut events = Vec::with_capacity(count.min(dec.remaining() / 2));
        for _ in 0..count {
            events.push(decode_event(&mut dec, allow_v3)?);
        }
        if allow_v3 {
            let digest_pos = dec.pos;
            let stored = dec.read_u64("truncated ZEDRLOG3 integrity checksum")?;
            if stored != zedrlog3_checksum(&bytes[..digest_pos]) {
                return Err(PortError::CorruptReplayLog {
                    offset: digest_pos,
                    detail: "ZEDRLOG3 integrity checksum mismatch",
                });
            }
        }
        if dec.remaining() != 0 {
            return Err(PortError::CorruptReplayLog {
                offset: dec.pos,
                detail: "unexpected trailing bytes in replay log",
            });
        }
        Ok((
            Self {
                initial_monotonic_ns,
                events,
            },
            version,
        ))
    }
}

fn encode_event(out: &mut Vec<u8>, ev: &ReplayEvent) {
    match ev {
        ReplayEvent::StdinRead { line } => {
            out.push(TAG_STDIN_READ);
            push_opt_bytes(out, line.as_deref().map(str::as_bytes));
        }
        ReplayEvent::FileRead { path, content } => {
            out.push(TAG_FILE_READ);
            push_bytes(out, path.as_bytes());
            push_opt_bytes(out, content.as_deref());
        }
        ReplayEvent::ClockNow(r) => {
            out.push(TAG_CLOCK_NOW);
            out.extend_from_slice(&r.wall_ns.to_le_bytes());
            out.extend_from_slice(&r.monotonic_ns.to_le_bytes());
        }
        ReplayEvent::StdoutWrite { bytes } => {
            out.push(TAG_STDOUT_WRITE);
            push_bytes(out, bytes);
        }
        ReplayEvent::StderrWrite { bytes } => {
            out.push(TAG_STDERR_WRITE);
            push_bytes(out, bytes);
        }
        ReplayEvent::FileWrite { path, bytes } => {
            push_tag_pair(out, TAG_FILE_WRITE, path.as_bytes(), bytes);
        }
        ReplayEvent::PortError {
            op,
            target,
            kind,
            detail,
        } => {
            push_tag_pair(out, TAG_PORT_ERROR, op.as_bytes(), target.as_bytes());
            out.push(*kind);
            push_bytes(out, detail.as_bytes());
        }
        ReplayEvent::BudgetExceeded {
            op,
            target,
            bytes,
            limit,
        } => {
            push_tag_pair(out, TAG_BUDGET_EXCEEDED, op.as_bytes(), target.as_bytes());
            out.extend_from_slice(&bytes.to_le_bytes());
            out.extend_from_slice(&limit.to_le_bytes());
        }
        ReplayEvent::WriteError {
            op,
            target,
            bytes,
            kind,
            capability,
            detail,
        } => {
            push_tag_pair(out, TAG_WRITE_ERROR, op.as_bytes(), target.as_bytes());
            push_bytes(out, bytes);
            out.push(*kind);
            push_bytes(out, capability.as_bytes());
            push_bytes(out, detail.as_bytes());
        }
        ReplayEvent::PermissionError {
            op,
            capability,
            target,
        } => {
            push_tag_pair(
                out,
                TAG_PERMISSION_ERROR,
                op.as_bytes(),
                capability.as_bytes(),
            );
            push_bytes(out, target.as_bytes());
        }
        other => encode_v3_event(out, other),
    }
}

fn decode_event(dec: &mut Decoder<'_>, allow_v3: bool) -> Result<ReplayEvent, PortError> {
    let tag_pos = dec.pos;
    let tag = dec.read_u8("missing event tag")?;
    match tag {
        TAG_STDIN_READ => {
            let line = if dec.read_flag("missing stdin presence flag")? {
                Some(dec.read_string("truncated stdin line")?)
            } else {
                None
            };
            Ok(ReplayEvent::StdinRead { line })
        }
        TAG_FILE_READ => {
            let path = dec.read_string("truncated file_read path")?;
            let content = if dec.read_flag("missing file_read presence flag")? {
                Some(dec.read_vec("truncated file_read content")?)
            } else {
                None
            };
            Ok(ReplayEvent::FileRead { path, content })
        }
        TAG_CLOCK_NOW => Ok(ReplayEvent::ClockNow(ClockReading {
            wall_ns: dec.read_u64("truncated clock wall_ns")?,
            monotonic_ns: dec.read_u64("truncated clock monotonic_ns")?,
        })),
        TAG_STDOUT_WRITE => Ok(ReplayEvent::StdoutWrite {
            bytes: dec.read_vec("truncated stdout bytes")?,
        }),
        TAG_STDERR_WRITE => Ok(ReplayEvent::StderrWrite {
            bytes: dec.read_vec("truncated stderr bytes")?,
        }),
        TAG_FILE_WRITE => Ok(ReplayEvent::FileWrite {
            path: dec.read_string("truncated file_write path")?,
            bytes: dec.read_vec("truncated file_write bytes")?,
        }),
        TAG_PORT_ERROR => Ok(ReplayEvent::PortError {
            op: dec.read_string("truncated port_error op")?,
            target: dec.read_string("truncated port_error target")?,
            kind: dec.read_err_kind()?,
            detail: dec.read_string("truncated port_error detail")?,
        }),
        TAG_BUDGET_EXCEEDED => Ok(ReplayEvent::BudgetExceeded {
            op: dec.read_string("truncated budget_exceeded op")?,
            target: dec.read_string("truncated budget_exceeded target")?,
            bytes: dec.read_u64("truncated budget_exceeded bytes")?,
            limit: dec.read_u64("truncated budget_exceeded limit")?,
        }),
        TAG_WRITE_ERROR => Ok(ReplayEvent::WriteError {
            op: dec.read_string("truncated write_error op")?,
            target: dec.read_string("truncated write_error target")?,
            bytes: dec.read_vec("truncated write_error bytes")?,
            kind: dec.read_err_kind()?,
            capability: dec.read_string("truncated write_error capability")?,
            detail: dec.read_string("truncated write_error detail")?,
        }),
        TAG_PERMISSION_ERROR => Ok(ReplayEvent::PermissionError {
            op: dec.read_string("truncated permission_error op")?,
            capability: dec.read_string("truncated permission_error capability")?,
            target: dec.read_string("truncated permission_error target")?,
        }),
        other if is_v3_tag(other) => {
            if !allow_v3 {
                return Err(PortError::CorruptReplayLog {
                    offset: tag_pos,
                    detail: "v3 replay event tag requires ZEDRLOG3 header",
                });
            }
            decode_v3_event(other, tag_pos, dec)
        }
        _ => Err(PortError::CorruptReplayLog {
            offset: tag_pos,
            detail: "unknown replay event tag",
        }),
    }
}
