//! Live capability-checked, taint-enforced TCP TLS 1.3 transport
//! (`TLS_CHACHA20_POLY1305_SHA256`, X25519, HKDF-SHA256, RFC 5280/6125 X.509
//! chain validation, and RAII key/socket teardown) (`R9-02c/ring2-crypto`).

#![forbid(unsafe_code)]

pub mod crypto;
mod handshake;
pub mod record;
mod wire;
mod x25519;

use std::net::{Shutdown, SocketAddr};
use std::time::Duration;

use thiserror::Error;

use crate::port_net::{NetError, NetHost, TcpListenerHandle, TcpSocketHandle};
use crate::tls_chain::{RsaPrivateKey, TlsChainError, TrustStore, VerifiedChain};
use crate::tls_tcp::handshake::{run_client_handshake, run_server_handshake};
use crate::tls_tcp::record::{
    MAX_TLS_PLAINTEXT, TLS_CT_ALERT, TLS_CT_APPLICATION_DATA, TlsRecordLayer, read_tls_wire_record,
    write_tls_wire_record,
};

pub use crypto::{
    X25519_BASEPOINT, chacha20_block, chacha20_poly1305_open, chacha20_poly1305_seal, chacha20_xor,
    derive_secret, finished_verify_data, hkdf_expand, hkdf_expand_label, hkdf_extract, hmac_sha256,
    poly1305_mac, wipe_bytes, x25519, x25519_public_key,
};
pub use record::{
    MAX_TLS_CIPHERTEXT, MAX_TLS_PLAINTEXT as TLS_MAX_PLAINTEXT_BYTES, TLS_CT_HANDSHAKE,
    TlsRecordLayer as TlsRecordState, tls_record_nonce,
};

/// Information-flow taint label enforced across TLS transport boundaries
/// (`design/04-04 §6.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum TlsTaintLabel {
    /// Statically verified or sanitized clean data (`#clean`).
    Clean,
    /// External network-originating untrusted data (`#untrusted`).
    Untrusted,
    /// Constant-time secret key material (`#secret`).
    Secret,
}

/// Decrypted TLS 1.3 application payload tagged with `#untrusted` taint on arrival.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TlsReceivedPayload {
    /// Authenticated plaintext bytes received from the remote TLS peer.
    pub bytes: Vec<u8>,
    /// Mandatory information-flow taint label (`TlsTaintLabel::Untrusted`).
    pub taint: TlsTaintLabel,
}

/// Typed fail-closed error enum for live TCP TLS 1.3 transport.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum TlsTcpError {
    /// Underlying capability-checked TCP port error (`#permissionDenied`, `#ioError`, `#timeout`).
    #[error(transparent)]
    Net(#[from] NetError),
    /// X.509 certificate chain or RFC 6125 hostname verification failure.
    #[error(transparent)]
    Cert(#[from] TlsChainError),
    /// Taint policy violation (e.g., `#untrusted` server name / SNI passed to TLS connect).
    #[error("TLS taint violation on `{field}`: expected #clean, got {actual:?}")]
    TaintViolation {
        /// Offending boundary field name.
        field: &'static str,
        /// Observed non-clean taint label.
        actual: TlsTaintLabel,
    },
    /// TLS 1.3 handshake framing, protocol negotiation, or `CertificateVerify` failure.
    #[error("TLS 1.3 handshake failed: {0}")]
    HandshakeFailure(&'static str),
    /// TLS 1.3 record framing or content-type violation.
    #[error("invalid TLS 1.3 record: {0}")]
    InvalidRecord(&'static str),
    /// TLS 1.3 record exceeded RFC 8446 size bounds.
    #[error("TLS 1.3 record size overflow")]
    RecordOverflow,
    /// TLS 1.3 64-bit record sequence number reached `u64::MAX`.
    #[error("TLS 1.3 record sequence number overflow")]
    SequenceOverflow,
    /// Constant-time Poly1305 AEAD tag or Finished MAC verification failed.
    #[error("TLS 1.3 record authentication failed (bad MAC)")]
    BadRecordMac,
    /// Remote peer closed the TCP stream before sending a complete TLS record or `close_notify`.
    #[error("unexpected EOF on TLS 1.3 TCP stream")]
    UnexpectedEof,
    /// Remote peer sent a fatal TLS alert `(level, description)`.
    #[error("received TLS alert level={level} description={description}")]
    PeerAlert {
        /// Alert level (`1` = warning, `2` = fatal).
        level: u8,
        /// RFC 8446 alert description code.
        description: u8,
    },
    /// Attempted I/O on a TLS stream that has already been closed.
    #[error("TLS 1.3 stream is closed")]
    StreamClosed,
}

/// Client configuration for establishing a live TCP TLS 1.3 connection.
#[derive(Clone, Debug)]
pub struct TlsClientConfig {
    /// Expected server DNS hostname or IP literal verified via RFC 6125.
    pub server_name: String,
    /// Information-flow taint label of `server_name` (MUST be [`TlsTaintLabel::Clean`]).
    pub server_name_taint: TlsTaintLabel,
    /// Explicit root CA trust store (zero ambient global roots).
    pub trust_store: TrustStore,
    /// Current UTC timestamp in `YYYYMMDDhhmmss` form for validity checks.
    pub now_utc: u64,
    /// Ephemeral 32-byte X25519 private key seed for this handshake.
    pub client_ephemeral_seed: [u8; 32],
    /// Optional TCP connect timeout.
    pub connect_timeout: Option<Duration>,
    /// Optional per-record socket read timeout.
    pub read_timeout: Option<Duration>,
    /// Optional per-record socket write timeout.
    pub write_timeout: Option<Duration>,
}

/// Server configuration for accepting live TCP TLS 1.3 connections.
#[derive(Clone, Debug)]
pub struct TlsServerConfig {
    /// Ordered DER certificate chain `[leaf, intermediate_1, ...]`.
    pub cert_chain_der: Vec<Vec<u8>>,
    /// Private RSA key matching `cert_chain_der[0]`'s public key.
    pub leaf_private_key: RsaPrivateKey,
    /// Ephemeral 32-byte X25519 private key seed for this handshake.
    pub server_ephemeral_seed: [u8; 32],
    /// Optional per-record socket read timeout.
    pub read_timeout: Option<Duration>,
    /// Optional per-record socket write timeout.
    pub write_timeout: Option<Duration>,
}

/// Capability-authorized TCP listener accepting live TLS 1.3 connections.
#[derive(Debug)]
pub struct TlsTcpListener {
    listener: TcpListenerHandle,
}

impl TlsTcpListener {
    /// Binds a loopback or capability-granted TCP listener via [`NetHost::listen`].
    pub fn bind(host: &NetHost, addr: SocketAddr) -> Result<Self, TlsTcpError> {
        let listener = host.listen(addr)?;
        Ok(Self { listener })
    }

    /// Returns the OS-assigned local socket address (e.g., ephemeral port after `127.0.0.1:0`).
    pub fn local_addr(&self) -> Result<SocketAddr, TlsTcpError> {
        self.listener.local_addr().map_err(Into::into)
    }

    /// Accepts one inbound TCP connection and completes the server-side TLS 1.3 handshake.
    pub fn accept_tls(&self, cfg: &TlsServerConfig) -> Result<TlsTcpStream, TlsTcpError> {
        let (mut sock, peer_addr) = self.listener.accept()?;
        configure_socket(&mut sock, cfg.read_timeout, cfg.write_timeout)?;
        let (records, client_sni) = run_server_handshake(&mut sock, cfg)?;
        Ok(TlsTcpStream {
            sock,
            peer_addr,
            records,
            verified_chain: None,
            peer_sni: client_sni,
            closed: false,
        })
    }

    /// Accepts one raw TCP connection without completing a TLS handshake (useful for peer framing).
    pub fn accept_raw(&self) -> Result<(TcpSocketHandle, SocketAddr), TlsTcpError> {
        self.listener.accept().map_err(Into::into)
    }
}

/// Live authenticated TLS 1.3 encrypted TCP stream (`TLS_CHACHA20_POLY1305_SHA256`).
///
/// Automatically wipes traffic keys and shuts down the underlying TCP socket on [`Drop`]
/// without panicking. Call [`Self::close`] for fallible `close_notify` teardown.
#[derive(Debug)]
pub struct TlsTcpStream {
    sock: TcpSocketHandle,
    peer_addr: SocketAddr,
    records: TlsRecordLayer,
    verified_chain: Option<VerifiedChain>,
    peer_sni: Option<String>,
    closed: bool,
}

impl TlsTcpStream {
    /// Connects to `addr` via capability-checked [`NetHost::connect`], verifies taint on
    /// `cfg.server_name`, and completes a full RFC 8446 TLS 1.3 client handshake.
    pub fn connect(
        host: &NetHost,
        addr: SocketAddr,
        cfg: &TlsClientConfig,
    ) -> Result<Self, TlsTcpError> {
        if cfg.server_name_taint != TlsTaintLabel::Clean {
            return Err(TlsTcpError::TaintViolation {
                field: "server_name",
                actual: cfg.server_name_taint,
            });
        }
        let mut sock = host.connect(addr, cfg.connect_timeout)?;
        configure_socket(&mut sock, cfg.read_timeout, cfg.write_timeout)?;
        let peer_addr = sock.peer_addr().unwrap_or(addr);
        let (records, verified) = run_client_handshake(&mut sock, cfg)?;
        Ok(Self {
            sock,
            peer_addr,
            records,
            verified_chain: Some(verified),
            peer_sni: Some(cfg.server_name.clone()),
            closed: false,
        })
    }

    /// Returns the remote socket address of this TLS connection.
    #[must_use]
    pub const fn peer_addr(&self) -> SocketAddr {
        self.peer_addr
    }

    /// Returns the verified peer X.509 chain summary (present on client connections).
    #[must_use]
    pub const fn verified_chain(&self) -> Option<&VerifiedChain> {
        self.verified_chain.as_ref()
    }

    /// Returns the negotiated SNI hostname, if present.
    #[must_use]
    pub fn peer_sni(&self) -> Option<&str> {
        self.peer_sni.as_deref()
    }

    /// Returns the current outbound application-data record sequence counter.
    #[must_use]
    pub const fn write_seq(&self) -> u64 {
        self.records.write_seq()
    }

    /// Returns the current inbound application-data record sequence counter.
    #[must_use]
    pub const fn read_seq(&self) -> u64 {
        self.records.read_seq()
    }

    fn send_record(&mut self, ct: u8, payload: &[u8]) -> Result<(), TlsTcpError> {
        let frame = self.records.seal_record(ct, payload, 0)?;
        write_tls_wire_record(&mut self.sock, &frame)
    }

    /// Encrypts and transmits `plaintext` as one or more TLS 1.3 application-data records.
    pub fn send_app_data(&mut self, plaintext: &[u8]) -> Result<usize, TlsTcpError> {
        if self.closed {
            return Err(TlsTcpError::StreamClosed);
        }
        if plaintext.is_empty() {
            self.send_record(TLS_CT_APPLICATION_DATA, &[])?;
            return Ok(0);
        }
        for chunk in plaintext.chunks(MAX_TLS_PLAINTEXT) {
            self.send_record(TLS_CT_APPLICATION_DATA, chunk)?;
        }
        Ok(plaintext.len())
    }

    /// Reads and authenticates the next TLS 1.3 application-data record.
    ///
    /// Returns `Ok(None)` on clean peer `close_notify`, or `Ok(Some(payload))` tagged with
    /// [`TlsTaintLabel::Untrusted`]. Rejects any tampered ciphertext/MAC fail-closed.
    pub fn recv_app_data(&mut self) -> Result<Option<TlsReceivedPayload>, TlsTcpError> {
        if self.closed {
            return Err(TlsTcpError::StreamClosed);
        }
        let wire = read_tls_wire_record(&mut self.sock)?;
        let (ct, pt) = self.records.open_record(&wire)?;
        match ct {
            TLS_CT_APPLICATION_DATA => Ok(Some(TlsReceivedPayload {
                bytes: pt,
                taint: TlsTaintLabel::Untrusted,
            })),
            TLS_CT_ALERT => {
                if pt.len() == 2 && pt[0] == 1 && pt[1] == 0 {
                    self.closed = true;
                    Ok(None)
                } else {
                    let level = pt.first().copied().unwrap_or(2);
                    let description = pt.get(1).copied().unwrap_or(80);
                    self.closed = true;
                    Err(TlsTcpError::PeerAlert { level, description })
                }
            }
            _ => Err(TlsTcpError::InvalidRecord(
                "unexpected post-handshake record content type",
            )),
        }
    }

    /// Sends an encrypted TLS 1.3 `close_notify` alert and shuts down the TCP socket cleanly.
    pub fn close(mut self) -> Result<(), TlsTcpError> {
        if !self.closed {
            self.closed = true;
            self.send_record(TLS_CT_ALERT, &[1, 0])?;
            let _ = self.sock.shutdown(Shutdown::Both);
        }
        Ok(())
    }
}

impl Drop for TlsTcpStream {
    fn drop(&mut self) {
        if !self.closed {
            self.closed = true;
            let _ = self.sock.shutdown(Shutdown::Both);
        }
    }
}

fn configure_socket(
    sock: &mut TcpSocketHandle,
    read_timeout: Option<Duration>,
    write_timeout: Option<Duration>,
) -> Result<(), TlsTcpError> {
    sock.set_nodelay(true)?;
    if read_timeout.is_some() {
        sock.set_read_timeout(read_timeout)?;
    }
    if write_timeout.is_some() {
        sock.set_write_timeout(write_timeout)?;
    }
    Ok(())
}

#[cfg(test)]
mod cov_tests;

#[cfg(test)]
mod stream_getter_cov_tests {
    use super::*;
    use crate::PortCaps;
    use crate::port_net::{NetGrant, NetHost, PortRange};

    #[test]
    fn tls_tcp_stream_getters_and_close_notify_eof() {
        let caps = PortCaps::deny_all()
            .allow_net_listen(NetGrant::loopback_v4(PortRange::any()))
            .allow_net_connect(NetGrant::loopback_v4(PortRange::any()));
        let host = NetHost::new(caps);
        if let Ok(listener) = TlsTcpListener::bind(&host, SocketAddr::from(([127, 0, 0, 1], 0)))
            && let Ok(addr) = listener.local_addr()
            && let Ok(c_sock) = host.connect(addr, None)
            && let Ok((s_sock, s_peer)) = listener.accept_raw()
        {
            let client = TlsTcpStream {
                sock: c_sock,
                peer_addr: addr,
                records: TlsRecordLayer::new([7u8; 32], [3u8; 12], [9u8; 32], [5u8; 12]),
                verified_chain: None,
                peer_sni: None,
                closed: false,
            };
            let mut server = TlsTcpStream {
                sock: s_sock,
                peer_addr: s_peer,
                records: TlsRecordLayer::new([9u8; 32], [5u8; 12], [7u8; 32], [3u8; 12]),
                verified_chain: None,
                peer_sni: None,
                closed: false,
            };
            assert_eq!(client.peer_addr(), addr);
            assert!(client.verified_chain().is_none());
            assert_eq!((client.write_seq(), client.read_seq()), (0, 0));
            assert!(client.close().is_ok());
            assert!(matches!(server.recv_app_data(), Ok(None)));
        }
    }
}
