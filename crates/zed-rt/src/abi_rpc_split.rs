//! C-ABI runtime wire framing and boundary dispatch for auto-split client/server
//! RPC (`R7-03b/rpc-split`, `design/05-04 §4.6`, `design/05-05 §6.3`, Corpus `#30`).

use std::sync::OnceLock;

use crate::abi::{ctx_mut, error_atom};
use crate::heap::{ObjTag, RtHeap};
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

pub use crate::abi_rpc_transport::{
    RtRpcClient, RtRpcError, RtRpcFrame, RtRpcLoopbackServer, RtRpcPipeClient, RtRpcTcpClient,
};

/// 4-byte wire magic prefix matching `zed_driver::rpc_split::RPC_WIRE_MAGIC`.
pub const RT_RPC_MAGIC: [u8; 4] = *b"ZRPC";
/// Wire framing version matching `zed_driver::rpc_split::RPC_WIRE_VERSION`.
pub const RT_RPC_VERSION: u8 = 2;
/// Fixed wire frame header byte length (`52` bytes).
pub const RT_RPC_HEADER_BYTES: usize = 52;
/// Trailing BLAKE3-256 frame integrity checksum length (`32` bytes).
pub const RT_RPC_CHECKSUM_BYTES: usize = 32;
/// Global hard upper bound on RPC wire payload bytes (`16 MiB`).
pub const RT_RPC_MAX_PAYLOAD_BYTES: usize = 16 * 1024 * 1024;
/// Custom framed domain tag identical to `zed_driver::rpc_split::DOM_RPC_FRAME_WIRE`.
pub const RT_RPC_FRAME_DOMAIN: &str = "zed.driver.rpc_wire_frame.v1";
/// Request frame discriminant tag (`1`).
pub const RT_RPC_KIND_REQUEST: u8 = 1;
/// Response frame discriminant tag (`2`).
pub const RT_RPC_KIND_RESPONSE: u8 = 2;
/// Error frame discriminant tag (`3`).
pub const RT_RPC_KIND_ERROR: u8 = 3;

/// Computes the byte-exact framed BLAKE3-256 integrity checksum matching
/// `zed_hash::Hasher::with_domain(DOM_RPC_FRAME_WIRE).write_bytes(body)`.
#[must_use]
pub fn rt_rpc_frame_checksum(body: &[u8]) -> [u8; 32] {
    static DOMAIN_PREFIX: OnceLock<blake3::Hasher> = OnceLock::new();
    let mut h = DOMAIN_PREFIX
        .get_or_init(|| {
            let mut base = blake3::Hasher::new();
            base.update(&[0x00]);
            base.update(&(RT_RPC_FRAME_DOMAIN.len() as u64).to_le_bytes());
            base.update(RT_RPC_FRAME_DOMAIN.as_bytes());
            base.update(&[0x09]);
            base
        })
        .clone();
    h.update(&(body.len() as u64).to_le_bytes());
    h.update(body);
    *h.finalize().as_bytes()
}

/// Encodes a canonical big-endian `ZRPC` v2 wire frame with trailing BLAKE3-256 checksum.
pub fn rt_encode_rpc_frame(
    kind: u8,
    nonce: u64,
    schema_digest: &[u8; 32],
    route_id: &str,
    payload: &[u8],
) -> Result<Vec<u8>, RtRpcError> {
    if !matches!(
        kind,
        RT_RPC_KIND_REQUEST | RT_RPC_KIND_RESPONSE | RT_RPC_KIND_ERROR
    ) {
        return Err(RtRpcError::MalformedFrame {
            detail: format!("invalid RPC frame kind {kind}"),
        });
    }
    let rb = route_id.as_bytes();
    if rb.is_empty() || rb.len() > usize::from(u16::MAX) {
        return Err(RtRpcError::MalformedFrame {
            detail: "route_id must be 1..=65535 UTF-8 bytes".to_owned(),
        });
    }
    if payload.len() > RT_RPC_MAX_PAYLOAD_BYTES {
        return Err(RtRpcError::MalformedFrame {
            detail: format!(
                "payload {} bytes exceeds max {}",
                payload.len(),
                RT_RPC_MAX_PAYLOAD_BYTES
            ),
        });
    }
    let total = RT_RPC_HEADER_BYTES
        .saturating_add(rb.len())
        .saturating_add(payload.len())
        .saturating_add(RT_RPC_CHECKSUM_BYTES);
    let mut hdr = [0u8; RT_RPC_HEADER_BYTES];
    hdr[0..4].copy_from_slice(&RT_RPC_MAGIC);
    hdr[4] = RT_RPC_VERSION;
    hdr[5] = kind;
    hdr[6..8].copy_from_slice(&(rb.len() as u16).to_be_bytes());
    hdr[8..12].copy_from_slice(&(payload.len() as u32).to_be_bytes());
    hdr[12..20].copy_from_slice(&nonce.to_be_bytes());
    hdr[20..52].copy_from_slice(schema_digest);
    let mut out = Vec::with_capacity(total);
    out.extend_from_slice(&hdr);
    out.extend_from_slice(rb);
    out.extend_from_slice(payload);
    let csum = rt_rpc_frame_checksum(&out);
    out.extend_from_slice(&csum);
    Ok(out)
}

/// Decodes and integrity-verifies a `ZRPC` v2 wire frame before copying payload bytes.
pub fn rt_decode_rpc_frame(bytes: &[u8], max_payload: usize) -> Result<RtRpcFrame, RtRpcError> {
    let min_len = RT_RPC_HEADER_BYTES + RT_RPC_CHECKSUM_BYTES;
    if bytes.len() < min_len || bytes[0..4] != RT_RPC_MAGIC || bytes[4] != RT_RPC_VERSION {
        return Err(RtRpcError::MalformedFrame {
            detail: "invalid ZRPC v2 frame prefix or length".to_owned(),
        });
    }
    let kind = bytes[5];
    if !matches!(
        kind,
        RT_RPC_KIND_REQUEST | RT_RPC_KIND_RESPONSE | RT_RPC_KIND_ERROR
    ) {
        return Err(RtRpcError::MalformedFrame {
            detail: format!("unknown ZRPC frame kind {kind}"),
        });
    }
    let route_len = usize::from(u16::from_be_bytes([bytes[6], bytes[7]]));
    let payload_len = u32::from_be_bytes([bytes[8], bytes[9], bytes[10], bytes[11]]) as usize;
    let bound = max_payload.min(RT_RPC_MAX_PAYLOAD_BYTES);
    if route_len == 0 || payload_len > bound {
        return Err(RtRpcError::MalformedFrame {
            detail: "invalid route length or payload exceeds bound".to_owned(),
        });
    }
    let route_end = RT_RPC_HEADER_BYTES.saturating_add(route_len);
    let body_end = route_end.saturating_add(payload_len);
    let total = body_end.saturating_add(RT_RPC_CHECKSUM_BYTES);
    if bytes.len() != total {
        return Err(RtRpcError::MalformedFrame {
            detail: format!("frame length {} != expected {total}", bytes.len()),
        });
    }
    if bytes[body_end..total] != rt_rpc_frame_checksum(&bytes[..body_end]) {
        return Err(RtRpcError::MalformedFrame {
            detail: "ZRPC BLAKE3 checksum mismatch".to_owned(),
        });
    }
    let nonce = u64::from_be_bytes([
        bytes[12], bytes[13], bytes[14], bytes[15], bytes[16], bytes[17], bytes[18], bytes[19],
    ]);
    let mut schema_digest = [0u8; 32];
    schema_digest.copy_from_slice(&bytes[20..52]);
    let route_id = std::str::from_utf8(&bytes[RT_RPC_HEADER_BYTES..route_end])
        .map_err(|_| RtRpcError::MalformedFrame {
            detail: "non-UTF-8 route_id in ZRPC frame".to_owned(),
        })?
        .to_owned();
    Ok(RtRpcFrame {
        kind,
        nonce,
        schema_digest,
        route_id,
        payload: bytes[route_end..body_end].to_vec(),
    })
}

fn read_bytes_or_str(heap: &RtHeap, word: Word) -> Option<Vec<u8>> {
    if word.is_small_bytes() {
        return heap.bytes_as_slice_inner(word).ok().map(|v| v.to_vec());
    }
    if word.is_small_str() {
        return heap.rope_to_string_inner(word).ok().map(String::into_bytes);
    }
    match heap.header_inner(word).ok()?.tag {
        ObjTag::BytesBuf | ObjTag::BytesSlice => {
            heap.bytes_as_slice_inner(word).ok().map(|v| v.to_vec())
        }
        ObjTag::RopeLeaf | ObjTag::RopeConcat => {
            heap.rope_to_string_inner(word).ok().map(String::into_bytes)
        }
        _ => None,
    }
}

const fn decode_hex_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        b'A'..=b'F' => Some(b - b'A' + 10),
        _ => None,
    }
}

fn parse_digest32_slice(raw: &[u8]) -> Option<[u8; 32]> {
    if let Ok(arr) = <[u8; 32]>::try_from(raw) {
        return Some(arr);
    }
    if raw.len() == 64 {
        let mut out = [0u8; 32];
        for (slot, &[hi_b, lo_b]) in out.iter_mut().zip(raw.as_chunks::<2>().0) {
            *slot = (decode_hex_nibble(hi_b)? << 4) | decode_hex_nibble(lo_b)?;
        }
        return Some(out);
    }
    None
}

fn read_digest32(heap: &RtHeap, word: Word) -> Option<[u8; 32]> {
    if let Ok(slice) = heap.bytes_as_slice_inner(word) {
        return parse_digest32_slice(&slice);
    }
    let raw = read_bytes_or_str(heap, word)?;
    parse_digest32_slice(&raw)
}

fn extract_route_and_digest(
    heap: &RtHeap,
    route: Word,
    digest: Word,
) -> Result<(String, [u8; 32]), Word> {
    let Some(digest_bytes) = read_digest32(heap, digest) else {
        return Err(Word::atom(builtin_atom::INVALID_LIMIT));
    };
    let Some(route_bytes) = read_bytes_or_str(heap, route) else {
        return Err(Word::atom(builtin_atom::TYPE_MISMATCH));
    };
    let Ok(route_str) = String::from_utf8(route_bytes) else {
        return Err(Word::atom(builtin_atom::INVALID_UTF8));
    };
    Ok((route_str, digest_bytes))
}

fn alloc_payload_word(heap: &mut RtHeap, payload: &[u8], as_utf8: u8) -> Word {
    let out = if as_utf8 != 0 {
        heap.alloc_rope_utf8(payload)
    } else {
        heap.alloc_bytes(payload)
    };
    match out {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

fn validate_decoded_frame(
    frame: &RtRpcFrame,
    expected_kind: u8,
    want_digest: &[u8; 32],
    want_route: &str,
) -> Result<(), Word> {
    if frame.kind != expected_kind {
        return Err(Word::atom(builtin_atom::INVALID_LIMIT));
    }
    if &frame.schema_digest != want_digest {
        return Err(Word::atom(builtin_atom::CONTRACT_MISMATCH));
    }
    if frame.route_id != want_route {
        return Err(Word::atom(builtin_atom::NOT_FOUND));
    }
    Ok(())
}

/// Encodes a canonical `ZRPC` v2 wire frame into an owned `BytesBuf` [`Word`].
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer;
/// all `(tag, payload)` pairs must form live words belonging to `ctx`.
#[expect(unsafe_code, reason = "C-ABI ZRPC v2 frame encoder entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_rpc_frame_encode(
    ctx: *mut RtContext,
    kind: u8,
    nonce: u64,
    digest_t: u64,
    digest_p: u64,
    route_t: u64,
    route_p: u64,
    payload_t: u64,
    payload_p: u64,
) -> Word {
    // SAFETY: Caller provides an exclusively borrowed live RtContext and valid Word pairs.
    let (Some(c), digest, route, payload) = (unsafe {
        (
            ctx_mut(ctx),
            Word::from_raw_parts(digest_t, digest_p),
            Word::from_raw_parts(route_t, route_p),
            Word::from_raw_parts(payload_t, payload_p),
        )
    }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let (route_str, digest_bytes) = match extract_route_and_digest(&c.heap, route, digest) {
        Ok(pair) => pair,
        Err(atom) => return atom,
    };
    let Some(payload_bytes) = read_bytes_or_str(&c.heap, payload) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let frame = match rt_encode_rpc_frame(kind, nonce, &digest_bytes, &route_str, &payload_bytes) {
        Ok(f) => f,
        Err(ref err) => return err.to_atom_word(),
    };
    match c.heap.alloc_bytes(&frame) {
        Ok(w) => w,
        Err(ref err) => error_atom(err),
    }
}

/// Decodes and validates a `ZRPC` v2 wire frame `BytesBuf` [`Word`].
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer;
/// all `(tag, payload)` pairs must form live words belonging to `ctx`.
#[expect(unsafe_code, reason = "C-ABI ZRPC v2 frame decoder entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_rpc_frame_decode(
    ctx: *mut RtContext,
    expected_kind: u8,
    digest_t: u64,
    digest_p: u64,
    route_t: u64,
    route_p: u64,
    last_nonce: u64,
    frame_t: u64,
    frame_p: u64,
    as_utf8: u8,
) -> Word {
    // SAFETY: Caller provides an exclusively borrowed live RtContext and valid Word pairs.
    let (Some(c), expected_digest, expected_route, frame_word) = (unsafe {
        (
            ctx_mut(ctx),
            Word::from_raw_parts(digest_t, digest_p),
            Word::from_raw_parts(route_t, route_p),
            Word::from_raw_parts(frame_t, frame_p),
        )
    }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let (want_route, want_digest) =
        match extract_route_and_digest(&c.heap, expected_route, expected_digest) {
            Ok(pair) => pair,
            Err(atom) => return atom,
        };
    let Some(frame_bytes) = read_bytes_or_str(&c.heap, frame_word) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let frame = match rt_decode_rpc_frame(&frame_bytes, RT_RPC_MAX_PAYLOAD_BYTES) {
        Ok(f) => f,
        Err(ref err) => return err.to_atom_word(),
    };
    if let Err(atom) = validate_decoded_frame(&frame, expected_kind, &want_digest, &want_route) {
        return atom;
    }
    if frame.nonce == 0 || frame.nonce <= last_nonce {
        return Word::atom(builtin_atom::CONTRACT_MISMATCH);
    }
    alloc_payload_word(&mut c.heap, &frame.payload, as_utf8)
}

/// Executes a full client->wire->server->wire->client `ZRPC` v2 round-trip over
/// `ctx`'s attached [`RtRpcClient`] transport (loopback TCP or deterministic pipe).
///
/// # Safety
/// `ctx` must be null or an exclusively borrowed live [`RtContext`] pointer;
/// all `(tag, payload)` pairs must form live words belonging to `ctx`.
#[expect(unsafe_code, reason = "C-ABI ZRPC v2 transport round-trip entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_rpc_call(
    ctx: *mut RtContext,
    route_t: u64,
    route_p: u64,
    digest_t: u64,
    digest_p: u64,
    payload_t: u64,
    payload_p: u64,
    as_utf8: u8,
) -> Word {
    // SAFETY: Caller provides an exclusively borrowed live RtContext and valid Word pairs.
    let (Some(c), route, digest, payload) = (unsafe {
        (
            ctx_mut(ctx),
            Word::from_raw_parts(route_t, route_p),
            Word::from_raw_parts(digest_t, digest_p),
            Word::from_raw_parts(payload_t, payload_p),
        )
    }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let (route_str, digest_bytes) = match extract_route_and_digest(&c.heap, route, digest) {
        Ok(pair) => pair,
        Err(atom) => return atom,
    };
    let Some(payload_bytes) = read_bytes_or_str(&c.heap, payload) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let Some(client) = c.rpc_client_mut() else {
        return Word::atom(builtin_atom::PERMISSION_DENIED);
    };
    let nonce = client.next_nonce();
    let req_wire = match rt_encode_rpc_frame(
        RT_RPC_KIND_REQUEST,
        nonce,
        &digest_bytes,
        &route_str,
        &payload_bytes,
    ) {
        Ok(w) => w,
        Err(ref err) => return err.to_atom_word(),
    };
    let resp_wire = match client.exchange_frame(&req_wire) {
        Ok(w) => w,
        Err(ref err) => return err.to_atom_word(),
    };
    let resp = match rt_decode_rpc_frame(&resp_wire, RT_RPC_MAX_PAYLOAD_BYTES) {
        Ok(f) => f,
        Err(ref err) => return err.to_atom_word(),
    };
    if let Err(atom) =
        validate_decoded_frame(&resp, RT_RPC_KIND_RESPONSE, &digest_bytes, &route_str)
    {
        return atom;
    }
    if let Err(ref err) = client.accept_response_nonce(resp.nonce) {
        return err.to_atom_word();
    }
    alloc_payload_word(&mut c.heap, &resp.payload, as_utf8)
}
