//! Deterministic canonical binary wire framing (`b"ZRPC"`) with pinned
//! [`RpcWireSchemaDigest`] and BLAKE3-256 integrity checksums.

#![forbid(unsafe_code)]

use zed_hash::Hasher;

use super::types::{DOM_RPC_FRAME_WIRE, RpcSplitError, RpcWireSchemaDigest};

/// 4-byte wire magic prefix identifying canonical Zed auto-RPC frames.
pub const RPC_WIRE_MAGIC: [u8; 4] = *b"ZRPC";

/// Wire framing protocol version.
pub const RPC_WIRE_VERSION: u8 = 1;

/// Fixed byte length of the wire frame header (`magic[4] + ver[1] + kind[1] + route_len[2] + payload_len[4] + digest[32]`).
pub const RPC_WIRE_HEADER_BYTES: usize = 44;

/// Fixed byte length of the trailing BLAKE3-256 frame integrity checksum.
const RPC_WIRE_CHECKSUM_BYTES: usize = 32;

/// Direction/role tag carried by each [`RpcWireFrame`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RpcFrameKind {
    /// Client-to-Server request frame.
    Request = 1,
    /// Server-to-Client normal response frame.
    Response = 2,
    /// Server-to-Client typed error frame.
    Error = 3,
}

impl RpcFrameKind {
    /// Decodes a wire discriminant byte fail-closed.
    #[must_use]
    pub const fn from_tag(tag: u8) -> Option<Self> {
        match tag {
            1 => Some(Self::Request),
            2 => Some(Self::Response),
            3 => Some(Self::Error),
            _ => None,
        }
    }

    /// Wire discriminant byte.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        self as u8
    }
}

/// Framed RPC message transferred across a process/network boundary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RpcWireFrame {
    /// Message direction/role.
    pub kind: RpcFrameKind,
    /// Pinned 32-byte wire schema digest (`#rpcSchemaMismatch`).
    pub schema_digest: RpcWireSchemaDigest,
    /// UTF-8 canonical route identifier.
    pub route_id: String,
    /// Bijective grammar-encoded request or response payload bytes.
    pub payload: Vec<u8>,
}

fn compute_frame_checksum(body: &[u8]) -> [u8; 32] {
    let mut h = Hasher::with_domain(DOM_RPC_FRAME_WIRE);
    h.write_bytes(body);
    *h.finish().as_bytes()
}

/// Encodes `frame` into canonical big-endian framed wire bytes with a trailing
/// BLAKE3-256 integrity checksum.
pub fn encode_wire_frame(frame: &RpcWireFrame) -> Result<Vec<u8>, RpcSplitError> {
    if frame.route_id.is_empty() {
        return Err(RpcSplitError::FrameMalformed {
            detail: "wire frame route_id must not be empty".to_owned(),
        });
    }
    let route_bytes = frame.route_id.as_bytes();
    if route_bytes.len() > usize::from(u16::MAX) || frame.payload.len() > u32::MAX as usize {
        return Err(RpcSplitError::FrameMalformed {
            detail: "wire frame route_id or payload exceeds protocol length limit".to_owned(),
        });
    }
    let route_len = route_bytes.len() as u16;
    let payload_len = frame.payload.len() as u32;
    let total = RPC_WIRE_HEADER_BYTES
        .saturating_add(route_bytes.len())
        .saturating_add(frame.payload.len())
        .saturating_add(RPC_WIRE_CHECKSUM_BYTES);
    let mut out = Vec::with_capacity(total);
    out.extend_from_slice(&RPC_WIRE_MAGIC);
    out.push(RPC_WIRE_VERSION);
    out.push(frame.kind.tag());
    out.extend_from_slice(&route_len.to_be_bytes());
    out.extend_from_slice(&payload_len.to_be_bytes());
    out.extend_from_slice(frame.schema_digest.as_bytes());
    out.extend_from_slice(route_bytes);
    out.extend_from_slice(&frame.payload);
    let checksum = compute_frame_checksum(&out);
    out.extend_from_slice(&checksum);
    Ok(out)
}

/// Decodes and integrity-checks a canonical framed RPC wire buffer fail-closed,
/// rejecting truncated inputs, trailing bytes, unknown versions, invalid tags,
/// bad UTF-8 route names, and 1-bit checksum corruption.
pub fn decode_wire_frame(bytes: &[u8]) -> Result<RpcWireFrame, RpcSplitError> {
    let min_len = RPC_WIRE_HEADER_BYTES + RPC_WIRE_CHECKSUM_BYTES;
    if bytes.len() < min_len {
        return Err(RpcSplitError::FrameMalformed {
            detail: format!(
                "frame length {} smaller than minimum {min_len}",
                bytes.len()
            ),
        });
    }
    if bytes[0..4] != RPC_WIRE_MAGIC {
        return Err(RpcSplitError::FrameMalformed {
            detail: "invalid RPC wire magic prefix".to_owned(),
        });
    }
    if bytes[4] != RPC_WIRE_VERSION {
        return Err(RpcSplitError::FrameMalformed {
            detail: format!("unsupported RPC wire version {}", bytes[4]),
        });
    }
    let Some(kind) = RpcFrameKind::from_tag(bytes[5]) else {
        return Err(RpcSplitError::FrameMalformed {
            detail: format!("invalid RPC frame kind tag {}", bytes[5]),
        });
    };
    let route_len_u16 = u16::from_be_bytes([bytes[6], bytes[7]]);
    if route_len_u16 == 0 {
        return Err(RpcSplitError::FrameMalformed {
            detail: "wire frame route_id length must be >= 1".to_owned(),
        });
    }
    let payload_len_u32 = u32::from_be_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]);
    let body_end_u64 =
        (RPC_WIRE_HEADER_BYTES as u64) + u64::from(route_len_u16) + u64::from(payload_len_u32);
    let expected_total_u64 = body_end_u64 + (RPC_WIRE_CHECKSUM_BYTES as u64);
    if (bytes.len() as u64) != expected_total_u64 {
        return Err(RpcSplitError::FrameMalformed {
            detail: format!(
                "wire frame byte length mismatch: expected {expected_total_u64}, got {}",
                bytes.len()
            ),
        });
    }
    let route_len = usize::from(route_len_u16);
    let body_end = body_end_u64 as usize;
    let expected_total = expected_total_u64 as usize;
    let body = &bytes[..body_end];
    let wire_checksum = &bytes[body_end..expected_total];
    let computed = compute_frame_checksum(body);
    if wire_checksum != computed.as_slice() {
        return Err(RpcSplitError::FrameMalformed {
            detail: "wire frame BLAKE3 checksum mismatch".to_owned(),
        });
    }
    let mut digest = [0u8; 32];
    digest.copy_from_slice(&bytes[12..44]);
    let route_end = RPC_WIRE_HEADER_BYTES + route_len;
    let route_id = std::str::from_utf8(&bytes[RPC_WIRE_HEADER_BYTES..route_end])
        .map_err(|_| RpcSplitError::FrameMalformed {
            detail: "wire frame route_id is not valid UTF-8".to_owned(),
        })?
        .to_owned();
    let payload = bytes[route_end..body_end].to_vec();
    Ok(RpcWireFrame {
        kind,
        schema_digest: RpcWireSchemaDigest(digest),
        route_id,
        payload,
    })
}
