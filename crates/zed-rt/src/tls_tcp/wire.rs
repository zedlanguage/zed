//! RFC 8446 TLS 1.3 handshake wire message codecs (`ClientHello`, `ServerHello`,
//! `Certificate`, extensions, and SNI) (`R9-02c/ring2-crypto`).

#![forbid(unsafe_code)]

use crate::tls_chain::{ct_eq_bytes, is_valid_dns_hostname};
use crate::tls_tcp::TlsTcpError;
use crate::tls_tcp::record::TLS_CT_HANDSHAKE;

pub(crate) const HS_CLIENT_HELLO: u8 = 1;
pub(crate) const HS_SERVER_HELLO: u8 = 2;
pub(crate) const HS_ENCRYPTED_EXTENSIONS: u8 = 8;
pub(crate) const HS_CERTIFICATE: u8 = 11;
pub(crate) const HS_CERTIFICATE_VERIFY: u8 = 15;
pub(crate) const HS_FINISHED: u8 = 20;

const CIPHER_CHACHA20_POLY1305_SHA256: u16 = 0x1303;
const GROUP_X25519: u16 = 0x001d;
pub(crate) const SIG_RSA_PSS_RSAE_SHA256: u16 = 0x0804;
const TLS_VERSION_1_3: u16 = 0x0304;

/// RFC 8446 §4.1.3 HelloRetryRequest sentinel random (MUST be rejected in 1-RTT mode).
const HRR_MAGIC_RANDOM: [u8; 32] = [
    0xcf, 0x21, 0xad, 0x74, 0xe5, 0x9a, 0x61, 0x11, 0xbe, 0x1d, 0x8c, 0x02, 0x1e, 0x65, 0xb8, 0x91,
    0xc2, 0xa2, 0x11, 0x16, 0x7a, 0xbb, 0x8c, 0x5e, 0x07, 0x9e, 0x09, 0xe2, 0xc8, 0xa8, 0x33, 0x9c,
];

pub(crate) fn push_u16(buf: &mut Vec<u8>, v: u16) {
    buf.extend_from_slice(&v.to_be_bytes());
}

pub(crate) fn push_u24(buf: &mut Vec<u8>, v: usize) {
    buf.push(((v >> 16) & 0xff) as u8);
    buf.push(((v >> 8) & 0xff) as u8);
    buf.push((v & 0xff) as u8);
}

pub(crate) fn read_u16(b: &[u8], off: usize) -> Result<u16, TlsTcpError> {
    if off + 2 > b.len() {
        return Err(TlsTcpError::HandshakeFailure("truncated u16"));
    }
    Ok(u16::from_be_bytes([b[off], b[off + 1]]))
}

pub(crate) fn read_u24(b: &[u8], off: usize) -> Result<usize, TlsTcpError> {
    if off + 3 > b.len() {
        return Err(TlsTcpError::HandshakeFailure("truncated u24"));
    }
    Ok((usize::from(b[off]) << 16) | (usize::from(b[off + 1]) << 8) | usize::from(b[off + 2]))
}

pub(crate) fn wrap_hs_msg(kind: u8, body: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(4 + body.len());
    out.push(kind);
    push_u24(&mut out, body.len());
    out.extend_from_slice(body);
    out
}

pub(crate) fn wrap_plaintext_hs_record(hs_msg: &[u8]) -> Vec<u8> {
    let mut rec = Vec::with_capacity(5 + hs_msg.len());
    rec.push(TLS_CT_HANDSHAKE);
    rec.push(0x03);
    rec.push(0x03);
    push_u16(&mut rec, hs_msg.len() as u16);
    rec.extend_from_slice(hs_msg);
    rec
}

fn push_ext(buf: &mut Vec<u8>, ext_type: u16, data: &[u8]) {
    push_u16(buf, ext_type);
    push_u16(buf, data.len() as u16);
    buf.extend_from_slice(data);
}

pub(crate) fn encode_client_hello(
    random: &[u8; 32],
    x25519_pub: &[u8; 32],
    sni: Option<&str>,
) -> Vec<u8> {
    let mut exts = Vec::new();
    push_ext(&mut exts, 0x002b, &[0x02, 0x03, 0x04]);
    let mut ks = Vec::with_capacity(38);
    push_u16(&mut ks, 36);
    push_u16(&mut ks, GROUP_X25519);
    push_u16(&mut ks, 32);
    ks.extend_from_slice(x25519_pub);
    push_ext(&mut exts, 0x0033, &ks);
    push_ext(&mut exts, 0x000a, &[0x00, 0x02, 0x00, 0x1d]);
    push_ext(&mut exts, 0x000d, &[0x00, 0x02, 0x08, 0x04]);
    if let Some(host) = sni
        && is_valid_dns_hostname(host)
    {
        let hb = host.as_bytes();
        let mut sni_data = Vec::with_capacity(5 + hb.len());
        push_u16(&mut sni_data, (3 + hb.len()) as u16);
        sni_data.push(0x00);
        push_u16(&mut sni_data, hb.len() as u16);
        sni_data.extend_from_slice(hb);
        push_ext(&mut exts, 0x0000, &sni_data);
    }
    let mut body = Vec::with_capacity(44 + exts.len());
    body.extend_from_slice(&[0x03, 0x03]);
    body.extend_from_slice(random);
    body.push(0);
    body.extend_from_slice(&[0x00, 0x02, 0x13, 0x03]);
    body.extend_from_slice(&[0x01, 0x00]);
    push_u16(&mut body, exts.len() as u16);
    body.extend_from_slice(&exts);
    wrap_hs_msg(HS_CLIENT_HELLO, &body)
}

pub(crate) fn encode_server_hello(random: &[u8; 32], sid: &[u8], x25519_pub: &[u8; 32]) -> Vec<u8> {
    let mut exts = Vec::new();
    push_ext(&mut exts, 0x002b, &[0x03, 0x04]);
    let mut ks = Vec::with_capacity(36);
    push_u16(&mut ks, GROUP_X25519);
    push_u16(&mut ks, 32);
    ks.extend_from_slice(x25519_pub);
    push_ext(&mut exts, 0x0033, &ks);
    let mut body = Vec::with_capacity(42 + sid.len() + exts.len());
    body.extend_from_slice(&[0x03, 0x03]);
    body.extend_from_slice(random);
    body.push(sid.len() as u8);
    body.extend_from_slice(sid);
    push_u16(&mut body, CIPHER_CHACHA20_POLY1305_SHA256);
    body.push(0x00);
    push_u16(&mut body, exts.len() as u16);
    body.extend_from_slice(&exts);
    wrap_hs_msg(HS_SERVER_HELLO, &body)
}

pub(crate) struct ParsedHello {
    pub session_id: Vec<u8>,
    pub x25519_pub: [u8; 32],
    pub sni: Option<String>,
}

pub(crate) fn decode_hello_msg(
    msg: &[u8],
    expect_server: bool,
) -> Result<ParsedHello, TlsTcpError> {
    let expect_kind = if expect_server {
        HS_SERVER_HELLO
    } else {
        HS_CLIENT_HELLO
    };
    if msg.len() < 44 || msg[0] != expect_kind || read_u24(msg, 1)? != msg.len() - 4 {
        return Err(TlsTcpError::HandshakeFailure("malformed hello framing"));
    }
    if read_u16(msg, 4)? != 0x0303 {
        return Err(TlsTcpError::HandshakeFailure(
            "invalid hello legacy version",
        ));
    }
    if expect_server && ct_eq_bytes(&msg[6..38], &HRR_MAGIC_RANDOM) {
        return Err(TlsTcpError::HandshakeFailure(
            "unexpected HelloRetryRequest",
        ));
    }
    let sid_len = usize::from(msg[38]);
    if sid_len > 32 || 39 + sid_len + 4 > msg.len() {
        return Err(TlsTcpError::HandshakeFailure("invalid hello session_id"));
    }
    let session_id = msg[39..39 + sid_len].to_vec();
    let pos = check_hello_suite_and_comp(msg, 39 + sid_len, expect_server)?;
    let ext_len = usize::from(read_u16(msg, pos)?);
    if pos + 2 + ext_len != msg.len() {
        return Err(TlsTcpError::HandshakeFailure(
            "invalid hello extensions len",
        ));
    }
    parse_hello_extensions(&msg[pos + 2..], expect_server, session_id)
}

fn check_hello_suite_and_comp(
    msg: &[u8],
    mut pos: usize,
    expect_server: bool,
) -> Result<usize, TlsTcpError> {
    if expect_server {
        if read_u16(msg, pos)? != CIPHER_CHACHA20_POLY1305_SHA256 || msg[pos + 2] != 0 {
            return Err(TlsTcpError::HandshakeFailure(
                "server selected unsupported cipher suite",
            ));
        }
        return Ok(pos + 3);
    }
    let suites_len = usize::from(read_u16(msg, pos)?);
    pos += 2;
    if suites_len < 2 || !suites_len.is_multiple_of(2) || pos + suites_len + 2 > msg.len() {
        return Err(TlsTcpError::HandshakeFailure("invalid cipher_suites list"));
    }
    let has_suite = (0..suites_len / 2)
        .any(|i| read_u16(msg, pos + i * 2).is_ok_and(|c| c == CIPHER_CHACHA20_POLY1305_SHA256));
    if !has_suite {
        return Err(TlsTcpError::HandshakeFailure(
            "client did not offer TLS_CHACHA20_POLY1305_SHA256",
        ));
    }
    pos += suites_len;
    if msg[pos] != 1 || msg[pos + 1] != 0 {
        return Err(TlsTcpError::HandshakeFailure("invalid compression methods"));
    }
    Ok(pos + 2)
}

fn parse_hello_extensions(
    exts: &[u8],
    is_server: bool,
    session_id: Vec<u8>,
) -> Result<ParsedHello, TlsTcpError> {
    let (mut pos, mut has_tls13, mut share, mut sni) = (0usize, false, None, None);
    while pos < exts.len() {
        let kind = read_u16(exts, pos)?;
        let len = usize::from(read_u16(exts, pos + 2)?);
        let data = exts
            .get(pos + 4..pos + 4 + len)
            .ok_or(TlsTcpError::HandshakeFailure("truncated extension"))?;
        pos += 4 + len;
        match kind {
            0x002b => {
                has_tls13 = if is_server {
                    data.len() == 2 && read_u16(data, 0)? == TLS_VERSION_1_3
                } else {
                    data.len() >= 3
                        && usize::from(data[0]) == data.len() - 1
                        && (0..(data.len() - 1) / 2)
                            .any(|i| read_u16(data, 1 + i * 2).is_ok_and(|v| v == TLS_VERSION_1_3))
                };
            }
            0x0033 => share = Some(parse_key_share(data, is_server)?),
            0x0000 if !is_server => sni = parse_sni_extension(data)?,
            _ => {}
        }
    }
    let x25519_pub = share.ok_or(TlsTcpError::HandshakeFailure("missing X25519 key_share"))?;
    if !has_tls13 {
        return Err(TlsTcpError::HandshakeFailure("TLS 1.3 not negotiated"));
    }
    Ok(ParsedHello {
        session_id,
        x25519_pub,
        sni,
    })
}

fn parse_key_share(data: &[u8], is_server: bool) -> Result<[u8; 32], TlsTcpError> {
    let entries = if is_server {
        data
    } else {
        if data.len() < 2 || usize::from(read_u16(data, 0)?) != data.len() - 2 {
            return Err(TlsTcpError::HandshakeFailure("invalid client key_share"));
        }
        &data[2..]
    };
    let mut pos = 0usize;
    while pos < entries.len() {
        let group = read_u16(entries, pos)?;
        let klen = usize::from(read_u16(entries, pos + 2)?);
        let key_bytes = entries
            .get(pos + 4..pos + 4 + klen)
            .ok_or(TlsTcpError::HandshakeFailure("truncated key_share entry"))?;
        pos += 4 + klen;
        if group == GROUP_X25519 && klen == 32 {
            let mut out = [0u8; 32];
            out.copy_from_slice(key_bytes);
            return Ok(out);
        }
    }
    Err(TlsTcpError::HandshakeFailure("X25519 key_share absent"))
}

fn parse_sni_extension(data: &[u8]) -> Result<Option<String>, TlsTcpError> {
    if data.len() < 5 || usize::from(read_u16(data, 0)?) != data.len() - 2 {
        return Err(TlsTcpError::HandshakeFailure("malformed SNI extension"));
    }
    if data[2] != 0x00 {
        return Ok(None);
    }
    let nlen = usize::from(read_u16(data, 3)?);
    if 5 + nlen != data.len() {
        return Err(TlsTcpError::HandshakeFailure("malformed SNI name length"));
    }
    let name = std::str::from_utf8(&data[5..5 + nlen])
        .map_err(|_| TlsTcpError::HandshakeFailure("non-UTF8 SNI"))?;
    Ok(Some(name.to_owned()))
}

pub(crate) fn encode_cert_message(chain_der: &[Vec<u8>]) -> Result<Vec<u8>, TlsTcpError> {
    if chain_der.is_empty() {
        return Err(TlsTcpError::HandshakeFailure(
            "empty server certificate chain",
        ));
    }
    let mut entries = Vec::new();
    for der in chain_der {
        push_u24(&mut entries, der.len());
        entries.extend_from_slice(der);
        push_u16(&mut entries, 0);
    }
    let mut body = Vec::with_capacity(4 + entries.len());
    body.push(0);
    push_u24(&mut body, entries.len());
    body.extend_from_slice(&entries);
    Ok(wrap_hs_msg(HS_CERTIFICATE, &body))
}

pub(crate) fn decode_cert_message(body: &[u8]) -> Result<Vec<&[u8]>, TlsTcpError> {
    if body.len() < 4 || body[0] != 0 {
        return Err(TlsTcpError::HandshakeFailure("invalid Certificate header"));
    }
    let list_len = read_u24(body, 1)?;
    if 4 + list_len != body.len() {
        return Err(TlsTcpError::HandshakeFailure(
            "invalid Certificate list len",
        ));
    }
    let mut pos = 4usize;
    let mut chain = Vec::new();
    while pos < body.len() {
        let clen = read_u24(body, pos)?;
        pos += 3;
        let cert = body
            .get(pos..pos + clen)
            .ok_or(TlsTcpError::HandshakeFailure("truncated certificate entry"))?;
        pos += clen;
        let ext_len = usize::from(read_u16(body, pos)?);
        pos += 2 + ext_len;
        if pos > body.len() {
            return Err(TlsTcpError::HandshakeFailure("truncated cert extensions"));
        }
        chain.push(cert);
    }
    Ok(chain)
}
