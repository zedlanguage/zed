//! Deterministic canonical binary wire framing (`b"ZRPC"`) with pre-allocation
//! frame bounds, monotonic replay-protection nonces, pinned [`RpcWireSchemaDigest`],
//! and BLAKE3-256 integrity checksums.

#![forbid(unsafe_code)]

use zed_hash::Hasher;
use zed_syntax::user_grammar::{CompiledUserGrammar, ParsedDocument};

use super::types::{
    CompiledRouteCodec, DOM_RPC_FRAME_WIRE, RpcSplitError, RpcWireCodecMode, RpcWireSchemaDigest,
};

/// 4-byte wire magic prefix identifying canonical Zed auto-RPC frames.
pub const RPC_WIRE_MAGIC: [u8; 4] = *b"ZRPC";

/// Wire framing protocol version (includes monotonic 64-bit replay-protection nonce).
pub const RPC_WIRE_VERSION: u8 = 2;

/// Global hard upper bound on RPC wire frame payload bytes (`16 MiB`), enforced
/// strictly before any heap allocation during decoding.
pub const MAX_RPC_WIRE_FRAME_BYTES: usize = 16 * 1024 * 1024;

/// Fixed byte length of the wire frame header
/// (`magic[4] + ver[1] + kind[1] + route_len[2] + payload_len[4] + nonce[8] + digest[32]`).
pub const RPC_WIRE_HEADER_BYTES: usize = 52;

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
    /// Strictly monotonic per-session sequence/replay-protection nonce (`>= 1`).
    pub nonce: u64,
    /// Pinned 32-byte wire schema digest (`#rpcSchemaMismatch`).
    pub schema_digest: RpcWireSchemaDigest,
    /// UTF-8 canonical route identifier.
    pub route_id: String,
    /// Bijective grammar-encoded request or response payload bytes.
    pub payload: Vec<u8>,
}

/// Zero-allocation parsed view of a wire frame header validated prior to payload copy.
pub(super) struct WireFrameHeader<'a> {
    pub(super) kind: RpcFrameKind,
    pub(super) nonce: u64,
    pub(super) schema_digest: RpcWireSchemaDigest,
    pub(super) route_id: &'a str,
    pub(super) payload_len: usize,
    pub(super) route_end: usize,
    pub(super) body_end: usize,
}

fn compute_frame_checksum(body: &[u8]) -> [u8; 32] {
    let mut h = Hasher::with_domain(DOM_RPC_FRAME_WIRE);
    h.write_bytes(body);
    *h.finish().as_bytes()
}

/// Encodes `frame` into canonical big-endian framed wire bytes with a monotonic
/// replay-protection nonce and trailing BLAKE3-256 integrity checksum.
pub fn encode_wire_frame(frame: &RpcWireFrame) -> Result<Vec<u8>, RpcSplitError> {
    if frame.route_id.is_empty() {
        return Err(RpcSplitError::FrameMalformed {
            detail: "wire frame route_id must not be empty".to_owned(),
        });
    }
    let route_bytes = frame.route_id.as_bytes();
    if route_bytes.len() > usize::from(u16::MAX) || frame.payload.len() > MAX_RPC_WIRE_FRAME_BYTES {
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
    out.extend_from_slice(&frame.nonce.to_be_bytes());
    out.extend_from_slice(frame.schema_digest.as_bytes());
    out.extend_from_slice(route_bytes);
    out.extend_from_slice(&frame.payload);
    let checksum = compute_frame_checksum(&out);
    out.extend_from_slice(&checksum);
    Ok(out)
}

fn parse_header_prefix(bytes: &[u8]) -> Result<u16, RpcSplitError> {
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
    let route_len_u16 = u16::from_be_bytes([bytes[6], bytes[7]]);
    if route_len_u16 == 0 {
        return Err(RpcSplitError::FrameMalformed {
            detail: "wire frame route_id length must be >= 1".to_owned(),
        });
    }
    Ok(route_len_u16)
}

/// Parses and validates the fixed wire frame header, declared payload bound, and
/// UTF-8 route slice with zero heap allocation on the happy path.
pub(super) fn peek_wire_frame_header(
    bytes: &[u8],
    max_payload_bytes: usize,
) -> Result<WireFrameHeader<'_>, RpcSplitError> {
    let route_len_u16 = parse_header_prefix(bytes)?;
    let payload_len_u32 = u32::from_be_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]);
    let effective_max = max_payload_bytes.min(MAX_RPC_WIRE_FRAME_BYTES);
    if (payload_len_u32 as usize) > effective_max {
        return Err(RpcSplitError::FrameMalformed {
            detail: format!(
                "wire frame declared payload length {payload_len_u32} exceeds max_frame_bytes {effective_max}"
            ),
        });
    }
    let Some(kind) = RpcFrameKind::from_tag(bytes[5]) else {
        return Err(RpcSplitError::FrameMalformed {
            detail: format!("invalid RPC frame kind tag {}", bytes[5]),
        });
    };
    let nonce = u64::from_be_bytes([
        bytes[12], bytes[13], bytes[14], bytes[15], bytes[16], bytes[17], bytes[18], bytes[19],
    ]);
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
    let route_end = RPC_WIRE_HEADER_BYTES + usize::from(route_len_u16);
    let body_end = body_end_u64 as usize;
    let body = &bytes[..body_end];
    let wire_checksum = &bytes[body_end..expected_total_u64 as usize];
    let expected_checksum = compute_frame_checksum(body);
    let mut diff = 0u8;
    for (&a, &b) in wire_checksum.iter().zip(expected_checksum.iter()) {
        diff |= a ^ b;
    }
    if diff != 0 {
        return Err(RpcSplitError::FrameMalformed {
            detail: "wire frame BLAKE3 checksum mismatch".to_owned(),
        });
    }
    let route_id = std::str::from_utf8(&bytes[RPC_WIRE_HEADER_BYTES..route_end]).map_err(|_| {
        RpcSplitError::FrameMalformed {
            detail: "wire frame route_id is not valid UTF-8".to_owned(),
        }
    })?;
    let mut digest = [0u8; 32];
    digest.copy_from_slice(&bytes[20..52]);
    Ok(WireFrameHeader {
        kind,
        nonce,
        schema_digest: RpcWireSchemaDigest(digest),
        route_id,
        payload_len: payload_len_u32 as usize,
        route_end,
        body_end,
    })
}

/// Decodes and integrity-checks a framed RPC wire buffer fail-closed, enforcing
/// `min(max_payload_bytes, MAX_RPC_WIRE_FRAME_BYTES)` strictly BEFORE allocating
/// payload or route buffers.
pub fn decode_wire_frame_bounded(
    bytes: &[u8],
    max_payload_bytes: usize,
) -> Result<RpcWireFrame, RpcSplitError> {
    let hdr = peek_wire_frame_header(bytes, max_payload_bytes)?;
    let route_id = hdr.route_id.to_owned();
    let payload = bytes[hdr.route_end..hdr.body_end].to_vec();
    Ok(RpcWireFrame {
        kind: hdr.kind,
        nonce: hdr.nonce,
        schema_digest: hdr.schema_digest,
        route_id,
        payload,
    })
}

/// Decodes and integrity-checks a canonical framed RPC wire buffer fail-closed
/// under the global [`MAX_RPC_WIRE_FRAME_BYTES`] cap.
pub fn decode_wire_frame(bytes: &[u8]) -> Result<RpcWireFrame, RpcSplitError> {
    decode_wire_frame_bounded(bytes, MAX_RPC_WIRE_FRAME_BYTES)
}

pub(super) fn build_checked_response_frame(
    grammar: &CompiledUserGrammar,
    route: &CompiledRouteCodec,
    nonce: u64,
    resp_doc: &ParsedDocument,
    server_digest: RpcWireSchemaDigest,
) -> Result<Vec<u8>, RpcSplitError> {
    let actual_root = resp_doc.sym_str(resp_doc.root_rule);
    if actual_root != route.response_rule {
        return Err(RpcSplitError::WireDecode {
            route: route.route_id.clone(),
            detail: format!(
                "response root rule `{actual_root}` does not match route response_rule `{}`",
                route.response_rule
            ),
        });
    }
    let resp_payload = encode_grammar_payload(grammar, route, resp_doc)?;
    if resp_payload.len() > route.max_payload_bytes {
        return Err(RpcSplitError::WireDecode {
            route: route.route_id.clone(),
            detail: format!(
                "server response payload {} bytes exceeds max_payload_bytes {}",
                resp_payload.len(),
                route.max_payload_bytes
            ),
        });
    }
    let resp_frame = RpcWireFrame {
        kind: RpcFrameKind::Response,
        nonce,
        schema_digest: server_digest,
        route_id: route.route_id.clone(),
        payload: resp_payload,
    };
    encode_wire_frame(&resp_frame)
}

pub(super) fn canonicalize_wire_payload(
    grammar: &CompiledUserGrammar,
    route: &CompiledRouteCodec,
    rule: &str,
    raw: &[u8],
) -> Result<Vec<u8>, RpcSplitError> {
    let doc = decode_grammar_payload(grammar, route, rule, raw)?;
    encode_grammar_payload(grammar, route, &doc)
}

pub(super) fn decode_grammar_payload(
    grammar: &CompiledUserGrammar,
    route: &CompiledRouteCodec,
    rule: &str,
    raw: &[u8],
) -> Result<ParsedDocument, RpcSplitError> {
    match route.wire_mode {
        RpcWireCodecMode::TextGrammar => {
            let text = std::str::from_utf8(raw).map_err(|_| RpcSplitError::WireDecode {
                route: route.route_id.clone(),
                detail: "text RPC wire payload is not valid UTF-8".to_owned(),
            })?;
            grammar
                .parse_text(rule, text)
                .map_err(|e| RpcSplitError::WireDecode {
                    route: route.route_id.clone(),
                    detail: e.to_string(),
                })
        }
        RpcWireCodecMode::BinaryGrammar => {
            grammar
                .parse_bytes(rule, raw)
                .map_err(|e| RpcSplitError::WireDecode {
                    route: route.route_id.clone(),
                    detail: e.to_string(),
                })
        }
    }
}

fn encode_grammar_payload(
    grammar: &CompiledUserGrammar,
    route: &CompiledRouteCodec,
    doc: &ParsedDocument,
) -> Result<Vec<u8>, RpcSplitError> {
    let encoded = match route.wire_mode {
        RpcWireCodecMode::TextGrammar => grammar.serialize_text(doc).map(String::into_bytes),
        RpcWireCodecMode::BinaryGrammar => grammar.serialize_bytes(doc),
    };
    match encoded {
        Ok(bytes) => Ok(bytes),
        Err(err) => Err(RpcSplitError::WireDecode {
            route: route.route_id.clone(),
            detail: err.to_string(),
        }),
    }
}
