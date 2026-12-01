//! Lossless versioned binary encoding and bounds-checked decoding for [`ReplayLog`].

use crate::port_cap::{ClockReading, PortError};

const REPLAY_MAGIC: [u8; 8] = *b"ZEDRLOG1";

const TAG_STDIN_READ: u8 = 1;
const TAG_FILE_READ: u8 = 2;
const TAG_CLOCK_NOW: u8 = 3;
const TAG_STDOUT_WRITE: u8 = 4;
const TAG_STDERR_WRITE: u8 = 5;
const TAG_FILE_WRITE: u8 = 6;
const TAG_PORT_ERROR: u8 = 7;

/// Recorded non-capability inner-host error kind discriminant.
pub const PORT_ERR_IO: u8 = 1;
/// Recorded OS-level permission error discriminant.
pub const PORT_ERR_PERMISSION_DENIED: u8 = 2;
/// Recorded missing-path error discriminant.
pub const PORT_ERR_NOT_FOUND: u8 = 3;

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
        /// Operation tag (`stdin.read_line`, `stdout.write`, `stderr.write`, `fs.read`, `fs.write`, `clock.now`).
        op: String,
        /// Normalized path or empty string for stream/clock ops.
        target: String,
        /// Error kind (`PORT_ERR_IO`, `PORT_ERR_PERMISSION_DENIED`, `PORT_ERR_NOT_FOUND`).
        kind: u8,
        /// Diagnostic error detail string.
        detail: String,
    },
}

/// Ordered sequence of [`ReplayEvent`]s with lossless versioned binary encoding.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ReplayLog {
    pub(crate) events: Vec<ReplayEvent>,
}

impl ReplayLog {
    /// Creates an empty replay log.
    #[must_use]
    pub const fn new() -> Self {
        Self { events: Vec::new() }
    }

    /// Creates a replay log from pre-built events.
    #[must_use]
    pub const fn from_events(events: Vec<ReplayEvent>) -> Self {
        Self { events }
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

    /// Serializes the replay log into a self-describing lossless binary frame.
    #[must_use]
    pub fn encode(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(16 + self.events.len().saturating_mul(20));
        out.extend_from_slice(&REPLAY_MAGIC);
        out.extend_from_slice(&(self.events.len() as u64).to_le_bytes());
        for ev in &self.events {
            encode_event(&mut out, ev);
        }
        out
    }

    /// Deserializes a binary replay log with full bounds, tag, and UTF-8 validation.
    pub fn decode(bytes: &[u8]) -> Result<Self, PortError> {
        let mut dec = Decoder::new(bytes);
        let magic = dec.read_fixed::<8>("missing replay magic header")?;
        if magic != REPLAY_MAGIC {
            return Err(PortError::CorruptReplayLog {
                offset: 0,
                detail: "invalid replay magic header",
            });
        }
        let count_u64 = dec.read_u64("missing event count")?;
        let count = usize::try_from(count_u64)
            .ok()
            .filter(|&c| c <= dec.remaining())
            .ok_or(PortError::CorruptReplayLog {
                offset: dec.pos,
                detail: "declared event count exceeds remaining input",
            })?;
        let mut events = Vec::with_capacity(count.min(4096));
        for _ in 0..count {
            events.push(decode_event(&mut dec)?);
        }
        if dec.remaining() != 0 {
            return Err(PortError::CorruptReplayLog {
                offset: dec.pos,
                detail: "unexpected trailing bytes in replay log",
            });
        }
        Ok(Self { events })
    }
}

fn push_bytes(out: &mut Vec<u8>, data: &[u8]) {
    out.extend_from_slice(&(data.len() as u64).to_le_bytes());
    out.extend_from_slice(data);
}

fn encode_event(out: &mut Vec<u8>, ev: &ReplayEvent) {
    match ev {
        ReplayEvent::StdinRead { line } => {
            out.push(TAG_STDIN_READ);
            match line {
                Some(s) => {
                    out.push(1);
                    push_bytes(out, s.as_bytes());
                }
                None => out.push(0),
            }
        }
        ReplayEvent::FileRead { path, content } => {
            out.push(TAG_FILE_READ);
            push_bytes(out, path.as_bytes());
            match content {
                Some(data) => {
                    out.push(1);
                    push_bytes(out, data);
                }
                None => out.push(0),
            }
        }
        ReplayEvent::ClockNow(reading) => {
            out.push(TAG_CLOCK_NOW);
            out.extend_from_slice(&reading.wall_ns.to_le_bytes());
            out.extend_from_slice(&reading.monotonic_ns.to_le_bytes());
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
            out.push(TAG_FILE_WRITE);
            push_bytes(out, path.as_bytes());
            push_bytes(out, bytes);
        }
        ReplayEvent::PortError {
            op,
            target,
            kind,
            detail,
        } => {
            out.push(TAG_PORT_ERROR);
            push_bytes(out, op.as_bytes());
            push_bytes(out, target.as_bytes());
            out.push(*kind);
            push_bytes(out, detail.as_bytes());
        }
    }
}

struct Decoder<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Decoder<'a> {
    const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    const fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }

    fn read_slice(&mut self, len: usize, detail: &'static str) -> Result<&'a [u8], PortError> {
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

    fn read_fixed<const N: usize>(&mut self, detail: &'static str) -> Result<[u8; N], PortError> {
        let slice = self.read_slice(N, detail)?;
        let mut buf = [0u8; N];
        buf.copy_from_slice(slice);
        Ok(buf)
    }

    fn read_u8(&mut self, detail: &'static str) -> Result<u8, PortError> {
        Ok(self.read_fixed::<1>(detail)?[0])
    }

    fn read_u64(&mut self, detail: &'static str) -> Result<u64, PortError> {
        Ok(u64::from_le_bytes(self.read_fixed::<8>(detail)?))
    }

    fn read_vec(&mut self, detail: &'static str) -> Result<Vec<u8>, PortError> {
        let len_u64 = self.read_u64(detail)?;
        let len = usize::try_from(len_u64).map_err(|_| PortError::CorruptReplayLog {
            offset: self.pos,
            detail,
        })?;
        Ok(self.read_slice(len, detail)?.to_vec())
    }

    fn read_string(&mut self, detail: &'static str) -> Result<String, PortError> {
        let start = self.pos;
        let raw = self.read_vec(detail)?;
        String::from_utf8(raw).map_err(|_| PortError::CorruptReplayLog {
            offset: start,
            detail: "invalid UTF-8 string in replay log",
        })
    }

    fn read_flag(&mut self, detail: &'static str) -> Result<bool, PortError> {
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
}

fn decode_event(dec: &mut Decoder<'_>) -> Result<ReplayEvent, PortError> {
    let tag_pos = dec.pos;
    match dec.read_u8("missing event tag")? {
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
        TAG_CLOCK_NOW => {
            let wall_ns = dec.read_u64("truncated clock wall_ns")?;
            let monotonic_ns = dec.read_u64("truncated clock monotonic_ns")?;
            Ok(ReplayEvent::ClockNow(ClockReading {
                wall_ns,
                monotonic_ns,
            }))
        }
        TAG_STDOUT_WRITE => Ok(ReplayEvent::StdoutWrite {
            bytes: dec.read_vec("truncated stdout bytes")?,
        }),
        TAG_STDERR_WRITE => Ok(ReplayEvent::StderrWrite {
            bytes: dec.read_vec("truncated stderr bytes")?,
        }),
        TAG_FILE_WRITE => {
            let path = dec.read_string("truncated file_write path")?;
            let bytes = dec.read_vec("truncated file_write bytes")?;
            Ok(ReplayEvent::FileWrite { path, bytes })
        }
        TAG_PORT_ERROR => {
            let op = dec.read_string("truncated port_error op")?;
            let target = dec.read_string("truncated port_error target")?;
            let kind = dec.read_u8("missing port_error kind")?;
            let detail = dec.read_string("truncated port_error detail")?;
            Ok(ReplayEvent::PortError {
                op,
                target,
                kind,
                detail,
            })
        }
        _ => Err(PortError::CorruptReplayLog {
            offset: tag_pos,
            detail: "unknown replay event tag",
        }),
    }
}

pub(crate) fn encode_port_error_event(
    op: &'static str,
    target: &str,
    err: &PortError,
) -> ReplayEvent {
    let (kind, detail) = match err {
        PortError::PermissionDenied { target: t, .. } => (PORT_ERR_PERMISSION_DENIED, t.clone()),
        PortError::NotFound { path } => (PORT_ERR_NOT_FOUND, path.clone()),
        PortError::Io { detail, .. } => (PORT_ERR_IO, detail.clone()),
        other => (PORT_ERR_IO, other.to_string()),
    };
    ReplayEvent::PortError {
        op: op.to_owned(),
        target: target.to_owned(),
        kind,
        detail,
    }
}

pub(crate) fn decode_port_error_event(
    op: &'static str,
    target: &str,
    kind: u8,
    detail: &str,
) -> PortError {
    match kind {
        PORT_ERR_PERMISSION_DENIED => PortError::PermissionDenied {
            capability: op,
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
        _ => PortError::Io {
            op,
            detail: detail.to_owned(),
        },
    }
}
