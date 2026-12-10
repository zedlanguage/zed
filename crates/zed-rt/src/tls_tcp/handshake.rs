//! RFC 8446 TLS 1.3 1-RTT client/server handshake state machines over live TCP
//! (`TLS_CHACHA20_POLY1305_SHA256`, X25519, `rsa_pss_rsae_sha256`, full X.509
//! CA-chain & hostname verification) (`R9-02c/ring2-crypto`).

#![forbid(unsafe_code)]

use crate::codec_archive::sha256;
use crate::port_net::TcpSocketHandle;
use crate::tls_chain::{
    VerifiedChain, ct_eq_bytes, rsa_pss_sha256_sign, rsa_pss_sha256_verify,
    tls13_server_cert_verify_input, verify_certificate_chain,
};
use crate::tls_tcp::crypto::{
    derive_secret, finished_verify_data, hkdf_expand_label, hkdf_extract, wipe_bytes, x25519,
    x25519_public_key,
};
use crate::tls_tcp::record::{
    MAX_TLS_PLAINTEXT, TLS_CT_HANDSHAKE, TlsRecordLayer, read_tls_wire_record,
    write_tls_wire_record,
};
use crate::tls_tcp::wire::{
    HS_CERTIFICATE, HS_CERTIFICATE_VERIFY, HS_ENCRYPTED_EXTENSIONS, HS_FINISHED,
    SIG_RSA_PSS_RSAE_SHA256, decode_cert_message, decode_hello_msg, encode_cert_message,
    encode_client_hello, encode_server_hello, push_u16, read_u16, read_u24, wrap_hs_msg,
    wrap_plaintext_hs_record,
};
use crate::tls_tcp::{TlsClientConfig, TlsServerConfig, TlsTcpError};

fn derive_random(domain: &[u8], seed: &[u8; 32]) -> [u8; 32] {
    let mut inp = Vec::with_capacity(domain.len() + 32);
    inp.extend_from_slice(domain);
    inp.extend_from_slice(seed);
    sha256(&inp)
}

pub(super) struct HandshakeSecrets {
    pub(super) hs_secret: [u8; 32],
    pub(super) c_hs_traffic: [u8; 32],
    pub(super) s_hs_traffic: [u8; 32],
}

impl Drop for HandshakeSecrets {
    fn drop(&mut self) {
        wipe_bytes(&mut self.hs_secret);
        wipe_bytes(&mut self.c_hs_traffic);
        wipe_bytes(&mut self.s_hs_traffic);
    }
}

pub(super) fn derive_hs_secrets(
    own_priv: &[u8; 32],
    peer_pub: &[u8; 32],
    transcript_ch_sh: &[u8],
) -> Result<HandshakeSecrets, TlsTcpError> {
    let mut shared = x25519(own_priv, peer_pub);
    if ct_eq_bytes(&shared, &[0u8; 32]) {
        return Err(TlsTcpError::HandshakeFailure(
            "rejected low-order X25519 shared secret",
        ));
    }
    let mut early = hkdf_extract(&[0u8; 32], &[0u8; 32]);
    let mut derived = derive_secret(&early, b"derived", &[]);
    let hs_secret = hkdf_extract(&derived, &shared);
    let c_hs_traffic = derive_secret(&hs_secret, b"c hs traffic", transcript_ch_sh);
    let s_hs_traffic = derive_secret(&hs_secret, b"s hs traffic", transcript_ch_sh);
    wipe_bytes(&mut shared);
    wipe_bytes(&mut early);
    wipe_bytes(&mut derived);
    Ok(HandshakeSecrets {
        hs_secret,
        c_hs_traffic,
        s_hs_traffic,
    })
}

pub(super) fn traffic_key_iv(secret: &[u8; 32]) -> ([u8; 32], [u8; 12]) {
    let mut key = [0u8; 32];
    let mut iv = [0u8; 12];
    let _ = hkdf_expand_label(secret, b"key", &[], &mut key);
    let _ = hkdf_expand_label(secret, b"iv", &[], &mut iv);
    (key, iv)
}

fn derive_app_layer(hs_secret: &[u8; 32], tr_sfin: &[u8], is_server: bool) -> TlsRecordLayer {
    let mut derived = derive_secret(hs_secret, b"derived", &[]);
    let mut master = hkdf_extract(&derived, &[0u8; 32]);
    let mut c_ap = derive_secret(&master, b"c ap traffic", tr_sfin);
    let mut s_ap = derive_secret(&master, b"s ap traffic", tr_sfin);
    let (ck, civ) = traffic_key_iv(&c_ap);
    let (sk, siv) = traffic_key_iv(&s_ap);
    wipe_bytes(&mut derived);
    wipe_bytes(&mut master);
    wipe_bytes(&mut c_ap);
    wipe_bytes(&mut s_ap);
    if is_server {
        TlsRecordLayer::new(sk, siv, ck, civ)
    } else {
        TlsRecordLayer::new(ck, civ, sk, siv)
    }
}

fn send_hs_bytes(
    sock: &mut TcpSocketHandle,
    hs_layer: &mut TlsRecordLayer,
    data: &[u8],
) -> Result<(), TlsTcpError> {
    for chunk in data.chunks(MAX_TLS_PLAINTEXT) {
        let frame = hs_layer.seal_record(TLS_CT_HANDSHAKE, chunk, 0)?;
        write_tls_wire_record(sock, &frame)?;
    }
    Ok(())
}

pub(super) fn next_hs_msg(
    sock: &mut TcpSocketHandle,
    hs_layer: &mut TlsRecordLayer,
    buf: &mut Vec<u8>,
    expect_kind: u8,
) -> Result<Vec<u8>, TlsTcpError> {
    loop {
        if buf.len() >= 4 {
            let body_len = read_u24(buf, 1)?;
            let total = 4 + body_len;
            if buf.len() >= total {
                if buf[0] != expect_kind {
                    return Err(TlsTcpError::HandshakeFailure("unexpected handshake msg"));
                }
                let rest = buf.split_off(total);
                let msg = std::mem::replace(buf, rest);
                return Ok(msg);
            }
        }
        let wire = read_tls_wire_record(sock)?;
        let (ct, pt) = hs_layer.open_record(&wire)?;
        if ct != TLS_CT_HANDSHAKE {
            return Err(TlsTcpError::HandshakeFailure(
                "expected encrypted handshake record",
            ));
        }
        buf.extend_from_slice(&pt);
    }
}

pub(super) fn verify_server_cert_verify(
    cv_body: &[u8],
    verified: &VerifiedChain,
    transcript: &[u8],
) -> Result<(), TlsTcpError> {
    if cv_body.len() < 4 || read_u16(cv_body, 0)? != SIG_RSA_PSS_RSAE_SHA256 {
        return Err(TlsTcpError::HandshakeFailure(
            "unsupported CertificateVerify signature scheme",
        ));
    }
    let sig_len = usize::from(read_u16(cv_body, 2)?);
    if 4 + sig_len != cv_body.len() {
        return Err(TlsTcpError::HandshakeFailure(
            "malformed CertificateVerify signature length",
        ));
    }
    let sign_in = tls13_server_cert_verify_input(transcript);
    if !rsa_pss_sha256_verify(&verified.leaf.public_key, &sign_in, &cv_body[4..]) {
        return Err(TlsTcpError::HandshakeFailure(
            "CertificateVerify signature verification failed",
        ));
    }
    Ok(())
}

/// Executes the client side of a live RFC 8446 TLS 1.3 1-RTT handshake over `sock`.
pub(crate) fn run_client_handshake(
    sock: &mut TcpSocketHandle,
    cfg: &TlsClientConfig,
) -> Result<(TlsRecordLayer, VerifiedChain), TlsTcpError> {
    let client_pub = x25519_public_key(&cfg.client_ephemeral_seed);
    let client_rand = derive_random(b"zed-tls13-client-random", &cfg.client_ephemeral_seed);
    let ch_msg = encode_client_hello(&client_rand, &client_pub, Some(&cfg.server_name));
    write_tls_wire_record(sock, &wrap_plaintext_hs_record(&ch_msg))?;

    let sh_wire = read_tls_wire_record(sock)?;
    if sh_wire.len() < 9 || sh_wire[0] != TLS_CT_HANDSHAKE {
        return Err(TlsTcpError::HandshakeFailure("expected ServerHello record"));
    }
    let sh_msg = &sh_wire[5..];
    let parsed_sh = decode_hello_msg(sh_msg, true)?;
    if !parsed_sh.session_id.is_empty() {
        return Err(TlsTcpError::HandshakeFailure(
            "ServerHello session_id mismatch",
        ));
    }
    let mut transcript = Vec::with_capacity(ch_msg.len() + sh_msg.len());
    transcript.extend_from_slice(&ch_msg);
    transcript.extend_from_slice(sh_msg);
    let secrets = derive_hs_secrets(
        &cfg.client_ephemeral_seed,
        &parsed_sh.x25519_pub,
        &transcript,
    )?;
    let (ck, civ) = traffic_key_iv(&secrets.c_hs_traffic);
    let (sk, siv) = traffic_key_iv(&secrets.s_hs_traffic);
    let mut hs_layer = TlsRecordLayer::new(ck, civ, sk, siv);

    let mut hs_buf = Vec::new();
    let ee_msg = next_hs_msg(sock, &mut hs_layer, &mut hs_buf, HS_ENCRYPTED_EXTENSIONS)?;
    let cert_msg = next_hs_msg(sock, &mut hs_layer, &mut hs_buf, HS_CERTIFICATE)?;
    let cv_msg = next_hs_msg(sock, &mut hs_layer, &mut hs_buf, HS_CERTIFICATE_VERIFY)?;
    let sfin_msg = next_hs_msg(sock, &mut hs_layer, &mut hs_buf, HS_FINISHED)?;
    if !hs_buf.is_empty() {
        return Err(TlsTcpError::HandshakeFailure(
            "trailing server flight bytes",
        ));
    }

    let chain_slices = decode_cert_message(&cert_msg[4..])?;
    let verified = verify_certificate_chain(
        &chain_slices,
        &cfg.trust_store,
        &cfg.server_name,
        cfg.now_utc,
    )?;

    transcript.extend_from_slice(&ee_msg);
    transcript.extend_from_slice(&cert_msg);
    verify_server_cert_verify(&cv_msg[4..], &verified, &transcript)?;
    transcript.extend_from_slice(&cv_msg);
    let expect_sfin = finished_verify_data(&secrets.s_hs_traffic, &transcript);
    if sfin_msg.len() != 36 || !ct_eq_bytes(&sfin_msg[4..], &expect_sfin) {
        return Err(TlsTcpError::BadRecordMac);
    }
    transcript.extend_from_slice(&sfin_msg);

    let cfin_vd = finished_verify_data(&secrets.c_hs_traffic, &transcript);
    let cfin_msg = wrap_hs_msg(HS_FINISHED, &cfin_vd);
    send_hs_bytes(sock, &mut hs_layer, &cfin_msg)?;
    Ok((
        derive_app_layer(&secrets.hs_secret, &transcript, false),
        verified,
    ))
}

/// Executes the server side of a live RFC 8446 TLS 1.3 1-RTT handshake over `sock`.
pub(crate) fn run_server_handshake(
    sock: &mut TcpSocketHandle,
    cfg: &TlsServerConfig,
) -> Result<(TlsRecordLayer, Option<String>), TlsTcpError> {
    let ch_wire = read_tls_wire_record(sock)?;
    if ch_wire.len() < 9 || ch_wire[0] != TLS_CT_HANDSHAKE {
        return Err(TlsTcpError::HandshakeFailure("expected ClientHello record"));
    }
    let ch_msg = &ch_wire[5..];
    let parsed_ch = decode_hello_msg(ch_msg, false)?;

    let server_pub = x25519_public_key(&cfg.server_ephemeral_seed);
    let server_rand = derive_random(b"zed-tls13-server-random", &cfg.server_ephemeral_seed);
    let sh_msg = encode_server_hello(&server_rand, &parsed_ch.session_id, &server_pub);
    write_tls_wire_record(sock, &wrap_plaintext_hs_record(&sh_msg))?;

    let mut transcript = Vec::with_capacity(ch_msg.len() + sh_msg.len());
    transcript.extend_from_slice(ch_msg);
    transcript.extend_from_slice(&sh_msg);
    let secrets = derive_hs_secrets(
        &cfg.server_ephemeral_seed,
        &parsed_ch.x25519_pub,
        &transcript,
    )?;
    let (ck, civ) = traffic_key_iv(&secrets.c_hs_traffic);
    let (sk, siv) = traffic_key_iv(&secrets.s_hs_traffic);
    let mut hs_layer = TlsRecordLayer::new(sk, siv, ck, civ);

    let ee_msg = wrap_hs_msg(HS_ENCRYPTED_EXTENSIONS, &[0x00, 0x00]);
    let cert_msg = encode_cert_message(&cfg.cert_chain_der)?;
    transcript.extend_from_slice(&ee_msg);
    transcript.extend_from_slice(&cert_msg);

    let sign_in = tls13_server_cert_verify_input(&transcript);
    let pss_salt = derive_random(b"zed-tls13-cert-verify-salt", &cfg.server_ephemeral_seed);
    let sig = rsa_pss_sha256_sign(&cfg.leaf_private_key, &sign_in, &pss_salt)?;
    let mut cv_body = Vec::with_capacity(4 + sig.len());
    push_u16(&mut cv_body, SIG_RSA_PSS_RSAE_SHA256);
    push_u16(&mut cv_body, sig.len() as u16);
    cv_body.extend_from_slice(&sig);
    let cv_msg = wrap_hs_msg(HS_CERTIFICATE_VERIFY, &cv_body);
    transcript.extend_from_slice(&cv_msg);

    let sfin_vd = finished_verify_data(&secrets.s_hs_traffic, &transcript);
    let sfin_msg = wrap_hs_msg(HS_FINISHED, &sfin_vd);
    transcript.extend_from_slice(&sfin_msg);

    let mut flight =
        Vec::with_capacity(ee_msg.len() + cert_msg.len() + cv_msg.len() + sfin_msg.len());
    flight.extend_from_slice(&ee_msg);
    flight.extend_from_slice(&cert_msg);
    flight.extend_from_slice(&cv_msg);
    flight.extend_from_slice(&sfin_msg);
    send_hs_bytes(sock, &mut hs_layer, &flight)?;

    let mut hs_buf = Vec::new();
    let cfin_msg = next_hs_msg(sock, &mut hs_layer, &mut hs_buf, HS_FINISHED)?;
    if !hs_buf.is_empty() {
        return Err(TlsTcpError::HandshakeFailure(
            "trailing client Finished bytes",
        ));
    }
    let expect_cfin = finished_verify_data(&secrets.c_hs_traffic, &transcript);
    if cfin_msg.len() != 36 || !ct_eq_bytes(&cfin_msg[4..], &expect_cfin) {
        return Err(TlsTcpError::BadRecordMac);
    }
    Ok((
        derive_app_layer(&secrets.hs_secret, &transcript, true),
        parsed_ch.sni,
    ))
}
