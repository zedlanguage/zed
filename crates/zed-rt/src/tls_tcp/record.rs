//! RFC 8446 TLS 1.3 record layer (`TLS_CHACHA20_POLY1305_SHA256`) and bounded wire
//! frame I/O over capability-checked [`TcpSocketHandle`] (`R9-02c/ring2-crypto`).

#![forbid(unsafe_code)]

use crate::port_net::TcpSocketHandle;
use crate::tls_tcp::TlsTcpError;
use crate::tls_tcp::crypto::{chacha20_poly1305_open, chacha20_poly1305_seal, wipe_bytes};

/// TLS Alert content type (`21`).
pub const TLS_CT_ALERT: u8 = 21;
/// TLS Handshake content type (`22`).
pub const TLS_CT_HANDSHAKE: u8 = 22;
/// TLS Application Data content type (`23`).
pub const TLS_CT_APPLICATION_DATA: u8 = 23;
/// Maximum RFC 8446 plaintext fragment length (`16 KiB`).
pub const MAX_TLS_PLAINTEXT: usize = 16_384;
/// Maximum RFC 8446 encrypted ciphertext payload length (`16_384 + 256`).
pub const MAX_TLS_CIPHERTEXT: usize = 16_640;
/// Maximum accepted encrypted inner record length (`16_384 + 1 + 16`).
const MAX_TLS_INNER_ENC: usize = 16_401;

/// Computes the RFC 8446 §5.3 per-record 12-byte nonce (`iv XOR be64(seq)`).
///
/// Rejects `seq == u64::MAX` to forbid nonce wraparound.
pub fn tls_record_nonce(iv: &[u8; 12], seq: u64) -> Result<[u8; 12], TlsTcpError> {
    if seq == u64::MAX {
        return Err(TlsTcpError::SequenceOverflow);
    }
    let mut nonce = *iv;
    let seq_be = seq.to_be_bytes();
    for (dst, &sb) in nonce[4..12].iter_mut().zip(seq_be.iter()) {
        *dst ^= sb;
    }
    Ok(nonce)
}

/// Stateful per-direction TLS 1.3 record AEAD cipher keys and sequence numbers.
///
/// Automatically wipes keys and IVs on [`Drop`].
#[derive(Debug)]
pub struct TlsRecordLayer {
    write_key: [u8; 32],
    write_iv: [u8; 12],
    pub(super) write_seq: u64,
    read_key: [u8; 32],
    read_iv: [u8; 12],
    read_seq: u64,
}

impl TlsRecordLayer {
    /// Initializes a new record layer for one traffic epoch (sequence numbers start at `0`).
    #[must_use]
    pub const fn new(
        write_key: [u8; 32],
        write_iv: [u8; 12],
        read_key: [u8; 32],
        read_iv: [u8; 12],
    ) -> Self {
        Self {
            write_key,
            write_iv,
            write_seq: 0,
            read_key,
            read_iv,
            read_seq: 0,
        }
    }

    /// Returns the next outbound record sequence number.
    #[must_use]
    pub const fn write_seq(&self) -> u64 {
        self.write_seq
    }

    /// Returns the next expected inbound record sequence number.
    #[must_use]
    pub const fn read_seq(&self) -> u64 {
        self.read_seq
    }

    /// Seals one TLS 1.3 `TLSCiphertext` record with inner content type `inner_ct` and optional
    /// zero padding `pad_len`, authenticating the 5-byte outer record header.
    pub fn seal_record(
        &mut self,
        inner_ct: u8,
        plaintext: &[u8],
        pad_len: usize,
    ) -> Result<Vec<u8>, TlsTcpError> {
        if !matches!(
            inner_ct,
            TLS_CT_ALERT | TLS_CT_HANDSHAKE | TLS_CT_APPLICATION_DATA
        ) {
            return Err(TlsTcpError::InvalidRecord("unsupported inner content type"));
        }
        if inner_ct != TLS_CT_APPLICATION_DATA && plaintext.is_empty() {
            return Err(TlsTcpError::InvalidRecord(
                "empty handshake or alert record forbidden",
            ));
        }
        let inner_len = plaintext
            .len()
            .checked_add(1)
            .and_then(|v| v.checked_add(pad_len))
            .ok_or(TlsTcpError::RecordOverflow)?;
        if plaintext.len() > MAX_TLS_PLAINTEXT || inner_len > MAX_TLS_PLAINTEXT + 1 {
            return Err(TlsTcpError::RecordOverflow);
        }
        let nonce = tls_record_nonce(&self.write_iv, self.write_seq)?;
        let mut inner = Vec::with_capacity(inner_len);
        inner.extend_from_slice(plaintext);
        inner.push(inner_ct);
        inner.resize(inner_len, 0);
        let wire_payload_len = inner_len + 16;
        let hdr = [
            TLS_CT_APPLICATION_DATA,
            0x03,
            0x03,
            ((wire_payload_len >> 8) & 0xff) as u8,
            (wire_payload_len & 0xff) as u8,
        ];
        let (ct, tag) = chacha20_poly1305_seal(&self.write_key, &nonce, &hdr, &inner)
            .ok_or(TlsTcpError::RecordOverflow)?;
        wipe_bytes(&mut inner);
        self.write_seq += 1;
        let mut frame = Vec::with_capacity(5 + ct.len() + 16);
        frame.extend_from_slice(&hdr);
        frame.extend_from_slice(&ct);
        frame.extend_from_slice(&tag);
        Ok(frame)
    }

    /// Authenticates and decrypts one complete `TLSCiphertext` wire frame, returning
    /// `(inner_content_type, plaintext)`.
    pub fn open_record(&mut self, frame: &[u8]) -> Result<(u8, Vec<u8>), TlsTcpError> {
        if frame.len() < 5 {
            return Err(TlsTcpError::InvalidRecord("truncated TLS record header"));
        }
        if frame[0] != TLS_CT_APPLICATION_DATA {
            return Err(TlsTcpError::InvalidRecord("outer content type must be 23"));
        }
        if frame[1] != 0x03 || frame[2] != 0x03 {
            return Err(TlsTcpError::InvalidRecord("invalid legacy record version"));
        }
        let n = usize::from(u16::from_be_bytes([frame[3], frame[4]]));
        if n > MAX_TLS_CIPHERTEXT {
            return Err(TlsTcpError::RecordOverflow);
        }
        if frame.len() != 5 + n {
            return Err(TlsTcpError::InvalidRecord("truncated TLS record payload"));
        }
        if !(17..=MAX_TLS_INNER_ENC).contains(&n) {
            return Err(TlsTcpError::BadRecordMac);
        }
        let nonce = tls_record_nonce(&self.read_iv, self.read_seq)?;
        let hdr = &frame[..5];
        let ct = &frame[5..5 + n - 16];
        let mut tag = [0u8; 16];
        tag.copy_from_slice(&frame[5 + n - 16..5 + n]);
        let mut inner = chacha20_poly1305_open(&self.read_key, &nonce, hdr, ct, &tag)
            .ok_or(TlsTcpError::BadRecordMac)?;
        let Some(pos) = inner.iter().rposition(|&b| b != 0) else {
            wipe_bytes(&mut inner);
            return Err(TlsTcpError::BadRecordMac);
        };
        let inner_ct = inner[pos];
        if !matches!(
            inner_ct,
            TLS_CT_ALERT | TLS_CT_HANDSHAKE | TLS_CT_APPLICATION_DATA
        ) {
            wipe_bytes(&mut inner);
            return Err(TlsTcpError::BadRecordMac);
        }
        if pos == 0 && inner_ct != TLS_CT_APPLICATION_DATA {
            wipe_bytes(&mut inner);
            return Err(TlsTcpError::InvalidRecord(
                "empty decrypted handshake or alert record",
            ));
        }
        inner.truncate(pos);
        self.read_seq += 1;
        Ok((inner_ct, inner))
    }
}

impl Drop for TlsRecordLayer {
    fn drop(&mut self) {
        wipe_bytes(&mut self.write_key);
        wipe_bytes(&mut self.write_iv);
        wipe_bytes(&mut self.read_key);
        wipe_bytes(&mut self.read_iv);
    }
}

/// Reads exactly `exact_len` bytes from `sock`, failing closed on EOF before `exact_len`.
pub(crate) fn read_exact_from_socket(
    sock: &mut TcpSocketHandle,
    exact_len: usize,
) -> Result<Vec<u8>, TlsTcpError> {
    let mut out = Vec::with_capacity(exact_len);
    while out.len() < exact_len {
        let need = exact_len - out.len();
        let chunk = sock.read_chunk_bounded(need, None)?;
        if chunk.is_empty() {
            return Err(TlsTcpError::UnexpectedEof);
        }
        out.extend_from_slice(&chunk);
    }
    Ok(out)
}

/// Reads one complete 5-byte-framed TLS wire record from `sock` enforcing `MAX_TLS_CIPHERTEXT`.
pub(crate) fn read_tls_wire_record(sock: &mut TcpSocketHandle) -> Result<Vec<u8>, TlsTcpError> {
    let hdr = read_exact_from_socket(sock, 5)?;
    let ct = hdr[0];
    if !(20..=23).contains(&ct) {
        return Err(TlsTcpError::InvalidRecord("invalid TLS outer content type"));
    }
    let ver = u16::from_be_bytes([hdr[1], hdr[2]]);
    if ver != 0x0303 && !(ct == TLS_CT_HANDSHAKE && ver == 0x0301) {
        return Err(TlsTcpError::InvalidRecord("invalid TLS record version"));
    }
    let plen = usize::from(u16::from_be_bytes([hdr[3], hdr[4]]));
    if plen > MAX_TLS_CIPHERTEXT {
        return Err(TlsTcpError::RecordOverflow);
    }
    let body = read_exact_from_socket(sock, plen)?;
    let mut frame = Vec::with_capacity(5 + plen);
    frame.extend_from_slice(&hdr);
    frame.extend_from_slice(&body);
    Ok(frame)
}

/// Writes one complete TLS wire record to `sock`.
pub(crate) fn write_tls_wire_record(
    sock: &mut TcpSocketHandle,
    frame: &[u8],
) -> Result<(), TlsTcpError> {
    sock.write_all(frame)?;
    Ok(())
}
