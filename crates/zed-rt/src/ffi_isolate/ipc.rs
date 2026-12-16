//! Bounded `O(N)` length-framed binary IPC over [`crate::ffi_arena`] with
//! BLAKE3 integrity checking and deterministic [`HandleLossTracker`] cleanup
//! over [`crate::ffi_handle::FfiHandleRegistry`].

#![forbid(unsafe_code)]

use std::io::{self, Read, Write};

use crate::ffi_arena::{FfiArenaLimits, decode_dag_arena, encode_dag_arena};
use crate::ffi_handle::{FailureAtom, HandleId};
use crate::heap::RtHeap;
use crate::owned::{OwnedWord, WordRef};
use crate::port_types::retry_on_eintr;

use super::error::IsolateFailure;
pub use super::loss::HandleLossTracker;

/// 8-byte wire magic prefix for framed isolated-worker IPC packets.
pub const IPC_FRAME_MAGIC: [u8; 8] = *b"ZEDIPC01";
/// Current wire protocol version.
pub const IPC_FRAME_VERSION: u16 = 1;
/// Fixed IPC header length in bytes (8-byte aligned, includes 32-byte BLAKE3 digest).
pub const IPC_FRAME_HEADER_BYTES: usize = 64;
/// Maximum number of [`HandleId`] references carried in a single IPC frame.
pub const MAX_FRAME_HANDLES: usize = 4096;
/// Framed BLAKE3 domain tag for IPC packet integrity digests.
pub const IPC_HASH_DOMAIN: &str = "zed.rt.ffi_isolate.ipc.v1";

/// Wire message kind for isolated worker IPC.
#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IsolateFrameKind {
    /// Host -> Child initialization packet carrying serialized `CompiledSandboxPolicy`.
    Init = 1,
    /// Child -> Host handshake packet carrying serialized `SandboxReport`.
    Handshake = 2,
    /// Host -> Child foreign call request carrying opcode, handles, and `FfiArenaBuf` bytes.
    Request = 3,
    /// Child -> Host successful foreign call reply carrying `FfiArenaBuf` bytes.
    ResponseOk = 4,
    /// Child -> Host contained fault/error reply carrying UTF-8 diagnostic bytes.
    ResponseFault = 5,
    /// Host -> Child orderly shutdown request.
    Shutdown = 6,
}

impl IsolateFrameKind {
    /// Decodes a wire discriminant byte, failing closed on unknown values.
    #[must_use]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            1 => Some(Self::Init),
            2 => Some(Self::Handshake),
            3 => Some(Self::Request),
            4 => Some(Self::ResponseOk),
            5 => Some(Self::ResponseFault),
            6 => Some(Self::Shutdown),
            _ => None,
        }
    }
}

/// Decoded bounded binary IPC frame exchanged between host and isolated child worker.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IsolateFrame {
    /// Message kind (`Init`, `Handshake`, `Request`, `ResponseOk`, `ResponseFault`, `Shutdown`).
    pub kind: IsolateFrameKind,
    /// Monotonic request/response sequence number matched across call boundaries.
    pub seq: u64,
    /// Foreign operation / dispatch opcode.
    pub opcode: u32,
    /// Foreign [`HandleId`]s referenced by this call.
    pub handles: Vec<HandleId>,
    /// Opaque bounded payload (`FfiArenaBuf` bytes, policy bytes, report bytes, or UTF-8 fault).
    pub payload: Vec<u8>,
}

impl IsolateFrame {
    /// Constructs a framed message with the given fields.
    #[must_use]
    pub const fn new(
        kind: IsolateFrameKind,
        seq: u64,
        opcode: u32,
        handles: Vec<HandleId>,
        payload: Vec<u8>,
    ) -> Self {
        Self {
            kind,
            seq,
            opcode,
            handles,
            payload,
        }
    }
}

/// Parsed and validated 64-byte frame header (prior to body allocation).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct DecodedFrameHeader {
    pub(super) kind: IsolateFrameKind,
    pub(super) seq: u64,
    pub(super) opcode: u32,
    pub(super) handle_count: usize,
    pub(super) payload_len: usize,
    pub(super) digest: [u8; 32],
}

impl DecodedFrameHeader {
    pub(super) const fn body_len(self) -> usize {
        self.handle_count * 8 + self.payload_len
    }
}

/// Validates and decodes the 64-byte header prefix BEFORE allocating any body buffer.
pub(super) fn decode_frame_header(
    hdr: &[u8; IPC_FRAME_HEADER_BYTES],
    max_payload_bytes: usize,
) -> Result<DecodedFrameHeader, IsolateFailure> {
    if hdr[0..8] != IPC_FRAME_MAGIC {
        return Err(IsolateFailure::ProtocolError {
            detail: "invalid IPC frame magic prefix".to_owned(),
        });
    }
    let version = u16::from_le_bytes([hdr[8], hdr[9]]);
    if version != IPC_FRAME_VERSION {
        return Err(IsolateFailure::ProtocolError {
            detail: format!("unsupported IPC frame version {version}"),
        });
    }
    let kind = IsolateFrameKind::from_u8(hdr[10]).ok_or_else(|| IsolateFailure::ProtocolError {
        detail: format!("unknown IPC frame kind {}", hdr[10]),
    })?;
    if hdr[11] != 0 {
        return Err(IsolateFailure::ProtocolError {
            detail: format!("non-zero reserved IPC flags 0x{:02x}", hdr[11]),
        });
    }
    let seq = u64::from_le_bytes([
        hdr[12], hdr[13], hdr[14], hdr[15], hdr[16], hdr[17], hdr[18], hdr[19],
    ]);
    let opcode = u32::from_le_bytes([hdr[20], hdr[21], hdr[22], hdr[23]]);
    let handle_count = u32::from_le_bytes([hdr[24], hdr[25], hdr[26], hdr[27]]) as usize;
    let payload_len = u32::from_le_bytes([hdr[28], hdr[29], hdr[30], hdr[31]]) as usize;
    if handle_count > MAX_FRAME_HANDLES {
        return Err(IsolateFailure::ResourceLimit {
            kind: "frame_handles",
            detail: format!("handle count {handle_count} exceeds {MAX_FRAME_HANDLES}"),
            atom: FailureAtom::Lost,
        });
    }
    if payload_len > max_payload_bytes {
        return Err(IsolateFailure::ResourceLimit {
            kind: "max_payload_bytes",
            detail: format!("payload length {payload_len} exceeds ceiling {max_payload_bytes}"),
            atom: FailureAtom::Lost,
        });
    }
    let mut digest = [0u8; 32];
    digest.copy_from_slice(&hdr[32..64]);
    Ok(DecodedFrameHeader {
        kind,
        seq,
        opcode,
        handle_count,
        payload_len,
        digest,
    })
}

/// Encodes `frame` in `O(N)` into `out` (reusing existing capacity) with a framed BLAKE3 digest.
pub fn encode_frame_into(
    frame: &IsolateFrame,
    max_payload_bytes: usize,
    out: &mut Vec<u8>,
) -> Result<(), IsolateFailure> {
    if frame.handles.len() > MAX_FRAME_HANDLES {
        return Err(IsolateFailure::ResourceLimit {
            kind: "frame_handles",
            detail: format!(
                "handle count {} exceeds {MAX_FRAME_HANDLES}",
                frame.handles.len()
            ),
            atom: FailureAtom::Lost,
        });
    }
    if frame.payload.len() > max_payload_bytes {
        return Err(IsolateFailure::ResourceLimit {
            kind: "max_payload_bytes",
            detail: format!(
                "payload length {} exceeds ceiling {max_payload_bytes}",
                frame.payload.len()
            ),
            atom: FailureAtom::Lost,
        });
    }
    let Ok(payload_u32) = u32::try_from(frame.payload.len()) else {
        return Err(IsolateFailure::ResourceLimit {
            kind: "max_payload_bytes",
            detail: format!("payload length {} exceeds u32::MAX", frame.payload.len()),
            atom: FailureAtom::Lost,
        });
    };
    let Some(total) = frame
        .handles
        .len()
        .checked_mul(8)
        .and_then(|h| h.checked_add(IPC_FRAME_HEADER_BYTES))
        .and_then(|b| b.checked_add(frame.payload.len()))
    else {
        return Err(IsolateFailure::ResourceLimit {
            kind: "max_payload_bytes",
            detail: "IPC frame total size overflow".to_owned(),
            atom: FailureAtom::Lost,
        });
    };
    out.clear();
    out.reserve(total);
    out.extend_from_slice(&IPC_FRAME_MAGIC);
    out.extend_from_slice(&IPC_FRAME_VERSION.to_le_bytes());
    out.push(frame.kind as u8);
    out.push(0);
    out.extend_from_slice(&frame.seq.to_le_bytes());
    out.extend_from_slice(&frame.opcode.to_le_bytes());
    out.extend_from_slice(&(frame.handles.len() as u32).to_le_bytes());
    out.extend_from_slice(&payload_u32.to_le_bytes());
    let digest_pos = out.len();
    out.extend_from_slice(&[0u8; 32]);
    for h in &frame.handles {
        out.extend_from_slice(&h.slot.to_le_bytes());
        out.extend_from_slice(&h.generation.to_le_bytes());
    }
    out.extend_from_slice(&frame.payload);
    let digest = compute_frame_digest(&out[0..32], &out[IPC_FRAME_HEADER_BYTES..]);
    out[digest_pos..digest_pos + 32].copy_from_slice(&digest);
    Ok(())
}

/// Decodes and integrity-verifies a complete framed IPC packet from `bytes` in `O(N)`.
pub fn decode_frame_slice(
    bytes: &[u8],
    max_payload_bytes: usize,
) -> Result<IsolateFrame, IsolateFailure> {
    if bytes.len() < IPC_FRAME_HEADER_BYTES {
        return Err(IsolateFailure::ProtocolError {
            detail: format!(
                "truncated IPC frame: expected at least {IPC_FRAME_HEADER_BYTES} bytes, got {}",
                bytes.len()
            ),
        });
    }
    let mut hdr_arr = [0u8; IPC_FRAME_HEADER_BYTES];
    hdr_arr.copy_from_slice(&bytes[0..IPC_FRAME_HEADER_BYTES]);
    let hdr = decode_frame_header(&hdr_arr, max_payload_bytes)?;
    let expected_total = IPC_FRAME_HEADER_BYTES + hdr.body_len();
    if bytes.len() != expected_total {
        return Err(IsolateFailure::ProtocolError {
            detail: format!(
                "IPC frame byte length mismatch: expected {expected_total}, got {}",
                bytes.len()
            ),
        });
    }
    decode_verified_body(&hdr_arr[0..32], hdr, &bytes[IPC_FRAME_HEADER_BYTES..])
}

pub(super) fn decode_verified_body(
    header_prefix: &[u8],
    hdr: DecodedFrameHeader,
    body: &[u8],
) -> Result<IsolateFrame, IsolateFailure> {
    let actual_digest = compute_frame_digest(header_prefix, body);
    if actual_digest != hdr.digest {
        return Err(IsolateFailure::ProtocolError {
            detail: "IPC frame BLAKE3 digest mismatch".to_owned(),
        });
    }
    let handle_bytes = hdr.handle_count * 8;
    let mut handles = Vec::with_capacity(hdr.handle_count);
    for chunk in body[..handle_bytes].as_chunks::<8>().0 {
        let slot = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
        let generation = u32::from_le_bytes([chunk[4], chunk[5], chunk[6], chunk[7]]);
        handles.push(HandleId::new(slot, generation));
    }
    Ok(IsolateFrame {
        kind: hdr.kind,
        seq: hdr.seq,
        opcode: hdr.opcode,
        handles,
        payload: body[handle_bytes..].to_vec(),
    })
}

/// Writes a bounded encoded IPC frame to `w`, retrying on `EINTR` and mapping pipe closure to `#lost`.
pub fn write_frame<W: Write>(
    w: &mut W,
    frame: &IsolateFrame,
    max_payload_bytes: usize,
) -> Result<(), IsolateFailure> {
    write_frame_dyn(w, frame, max_payload_bytes)
}

fn write_frame_dyn(
    w: &mut dyn Write,
    frame: &IsolateFrame,
    max_payload_bytes: usize,
) -> Result<(), IsolateFailure> {
    let mut buf = Vec::new();
    encode_frame_into(frame, max_payload_bytes, &mut buf)?;
    let write_res =
        retry_on_eintr(|| w.write_all(&buf)).and_then(|()| retry_on_eintr(|| w.flush()));
    match write_res {
        Ok(()) => Ok(()),
        Err(err) => Err(map_stream_io_err("ipc.write", err)),
    }
}

/// Reads a single bounded IPC frame from `r`, enforcing `max_payload_bytes` BEFORE allocating body bytes.
pub fn read_frame<R: Read>(
    r: &mut R,
    max_payload_bytes: usize,
) -> Result<IsolateFrame, IsolateFailure> {
    read_frame_dyn(r, max_payload_bytes)
}

fn read_frame_dyn(
    r: &mut dyn Read,
    max_payload_bytes: usize,
) -> Result<IsolateFrame, IsolateFailure> {
    let mut hdr_arr = [0u8; IPC_FRAME_HEADER_BYTES];
    read_exact_retry(r, &mut hdr_arr)?;
    let hdr = decode_frame_header(&hdr_arr, max_payload_bytes)?;
    let mut body = vec![0u8; hdr.body_len()];
    if !body.is_empty() {
        read_exact_retry(r, &mut body)?;
    }
    decode_verified_body(&hdr_arr[0..32], hdr, &body)
}

/// Serializes `arg_word` via `encode_dag_arena` (`O(N)` DAG-preserving) into a bounded `Request` frame.
pub fn encode_call_request(
    seq: u64,
    opcode: u32,
    handles: Vec<HandleId>,
    heap: &RtHeap,
    arg_word: WordRef<'_>,
    arena_limits: &FfiArenaLimits,
    max_payload_bytes: usize,
) -> Result<IsolateFrame, IsolateFailure> {
    let arena_buf = encode_dag_arena(heap, arg_word, arena_limits)?;
    if arena_buf.as_bytes().len() > max_payload_bytes {
        return Err(IsolateFailure::ResourceLimit {
            kind: "max_payload_bytes",
            detail: format!(
                "encoded arena length {} exceeds ceiling {max_payload_bytes}",
                arena_buf.as_bytes().len()
            ),
            atom: FailureAtom::Lost,
        });
    }
    Ok(IsolateFrame::new(
        IsolateFrameKind::Request,
        seq,
        opcode,
        handles,
        arena_buf.into_bytes(),
    ))
}

/// Decodes a `Request` or `ResponseOk` frame's `FfiArenaBuf` payload onto `heap` in `O(N)`.
pub fn decode_call_payload(
    frame: &IsolateFrame,
    heap: &mut RtHeap,
    arena_limits: &FfiArenaLimits,
) -> Result<OwnedWord, IsolateFailure> {
    Ok(decode_dag_arena(heap, &frame.payload, arena_limits)?)
}

fn compute_frame_digest(header_prefix: &[u8], body: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(IPC_HASH_DOMAIN.as_bytes());
    h.update(&[0]);
    h.update(header_prefix);
    h.update(body);
    *h.finalize().as_bytes()
}

fn read_exact_retry(r: &mut dyn Read, mut dst: &mut [u8]) -> Result<(), IsolateFailure> {
    while !dst.is_empty() {
        match r.read(dst) {
            Ok(0) => {
                return Err(IsolateFailure::Lost {
                    reason: "unexpected EOF on isolated worker IPC pipe".to_owned(),
                    atom: FailureAtom::Lost,
                });
            }
            Ok(n) => dst = &mut dst[n..],
            Err(err) if err.kind() == io::ErrorKind::Interrupted => continue,
            Err(err) => return Err(map_stream_io_err("ipc.read", err)),
        }
    }
    Ok(())
}

fn map_stream_io_err(op: &'static str, err: io::Error) -> IsolateFailure {
    match err.kind() {
        io::ErrorKind::BrokenPipe
        | io::ErrorKind::UnexpectedEof
        | io::ErrorKind::ConnectionReset => IsolateFailure::Lost {
            reason: format!("{op}: {err}"),
            atom: FailureAtom::Lost,
        },
        _ => IsolateFailure::Io {
            op,
            detail: err.to_string(),
        },
    }
}
