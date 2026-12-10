use super::*;
use crate::tls_tcp::record::{
    MAX_TLS_PLAINTEXT, TLS_CT_ALERT, TLS_CT_APPLICATION_DATA, TLS_CT_HANDSHAKE, TlsRecordLayer,
    tls_record_nonce,
};
use crate::tls_tcp::wire::{
    decode_cert_message, decode_hello_msg, encode_cert_message, encode_client_hello,
    encode_server_hello, read_u16, read_u24,
};

#[test]
fn tls_tcp_record_wire_and_stream_error_coverage() {
    // 1. Nonce overflow & record seal/open error paths.
    assert!(matches!(
        tls_record_nonce(&[0u8; 12], u64::MAX),
        Err(TlsTcpError::SequenceOverflow)
    ));

    let k = [0x33u8; 32];
    let iv = [0x44u8; 12];
    let mut rec = TlsRecordLayer::new(k, iv, k, iv);
    assert!(rec.seal_record(0, b"hi", 0).is_err());
    assert!(rec.seal_record(TLS_CT_HANDSHAKE, b"", 0).is_err());
    assert!(rec.seal_record(TLS_CT_ALERT, b"", 0).is_err());
    assert!(
        rec.seal_record(TLS_CT_APPLICATION_DATA, b"a", usize::MAX)
            .is_err()
    );
    assert!(
        rec.seal_record(
            TLS_CT_APPLICATION_DATA,
            &vec![0u8; MAX_TLS_PLAINTEXT + 1],
            0
        )
        .is_err()
    );

    // Valid empty app data record + tampered MAC + truncated record + bad outer header.
    let frame = rec
        .seal_record(TLS_CT_APPLICATION_DATA, b"", 0)
        .expect("seal empty");
    assert!(rec.open_record(&frame[..4]).is_err());
    assert!(rec.open_record(&frame[..frame.len() - 1]).is_err());
    let mut bad_ct = frame.clone();
    bad_ct[0] = 99;
    assert!(rec.open_record(&bad_ct).is_err());
    let mut bad_mac = frame.clone();
    let last = bad_mac.len() - 1;
    bad_mac[last] ^= 0xff;
    assert!(matches!(
        rec.open_record(&bad_mac),
        Err(TlsTcpError::BadRecordMac)
    ));

    let (ct, pt) = rec.open_record(&frame).expect("open empty");
    assert_eq!(ct, TLS_CT_APPLICATION_DATA);
    assert!(pt.is_empty());

    // 2. Wire codec truncation & error paths for ClientHello, ServerHello, Certificate.
    assert!(read_u16(&[0u8], 0).is_err());
    assert!(read_u24(&[0u8, 1u8], 0).is_err());

    let ch = encode_client_hello(&[0x55; 32], &[0x66; 32], Some("api.example.com"));
    assert!(decode_hello_msg(&ch, false).is_ok());
    for cut in 0..ch.len() {
        assert!(decode_hello_msg(&ch[..cut], false).is_err());
    }

    let sh = encode_server_hello(&[0x77; 32], &[], &[0x88; 32]);
    assert!(decode_hello_msg(&sh, true).is_ok());
    for cut in 0..sh.len() {
        assert!(decode_hello_msg(&sh[..cut], true).is_err());
    }
    // Wrong message type for ServerHello/ClientHello.
    assert!(decode_hello_msg(&ch, true).is_err());
    assert!(decode_hello_msg(&sh, false).is_err());

    // HRR sentinel random rejected in 1-RTT mode.
    let hrr_random: [u8; 32] = [
        0xcf, 0x21, 0xad, 0x74, 0xe5, 0x9a, 0x61, 0x11, 0xbe, 0x1d, 0x8c, 0x02, 0x1e, 0x65, 0xb8,
        0x91, 0xc2, 0xa2, 0x11, 0x16, 0x7a, 0xbb, 0x8c, 0x5e, 0x07, 0x9e, 0x09, 0xe2, 0xc8, 0xa8,
        0x33, 0x9c,
    ];
    let hrr = encode_server_hello(&hrr_random, &[], &[0x88; 32]);
    assert!(decode_hello_msg(&hrr, true).is_err());

    // Certificate encode/decode + truncation.
    let cert_msg = encode_cert_message(&[vec![0x30, 0x03, 0x02, 0x01, 0x01]]).expect("cert msg");
    let cert_body = &cert_msg[4..];
    assert_eq!(decode_cert_message(cert_body).expect("dec cert").len(), 1);
    for cut in 0..cert_body.len() {
        assert!(decode_cert_message(&cert_body[..cut]).is_err());
    }

    // 3. Wire error branches: bad legacy version, bad sid, bad cipher/comp, bad extensions/key_share/SNI.
    let mut ch_bad_ver = ch.clone();
    ch_bad_ver[4] = 0x03;
    ch_bad_ver[5] = 0x01;
    assert!(decode_hello_msg(&ch_bad_ver, false).is_err());
    let mut ch_bad_sid = ch.clone();
    ch_bad_sid[38] = 33;
    assert!(decode_hello_msg(&ch_bad_sid, false).is_err());
    let mut sh_bad_suite = sh.clone();
    sh_bad_suite[39] ^= 0xff;
    assert!(decode_hello_msg(&sh_bad_suite, true).is_err());

    // Hand-craft ClientHello with wrong cipher suite, wrong compression, missing TLS 1.3, bad key_share, bad SNI.
    let build_ch_with = |suites: &[u8], comps: &[u8], exts: &[u8]| -> Vec<u8> {
        let mut body = vec![0x03, 0x03];
        body.extend_from_slice(&[0x11; 32]);
        body.push(0); // sid len
        crate::tls_tcp::wire::push_u16(&mut body, suites.len() as u16);
        body.extend_from_slice(suites);
        body.push(comps.len() as u8);
        body.extend_from_slice(comps);
        crate::tls_tcp::wire::push_u16(&mut body, exts.len() as u16);
        body.extend_from_slice(exts);
        crate::tls_tcp::wire::wrap_hs_msg(1, &body)
    };
    assert!(decode_hello_msg(&build_ch_with(&[0x00], &[0], &[]), false).is_err());
    assert!(decode_hello_msg(&build_ch_with(&[0x13, 0x01], &[0], &[]), false).is_err());
    assert!(decode_hello_msg(&build_ch_with(&[0x13, 0x03], &[1], &[]), false).is_err());
    // Missing key_share & TLS 1.3 version.
    assert!(decode_hello_msg(&build_ch_with(&[0x13, 0x03], &[0], &[]), false).is_err());
    // Bad SNI extension (too short, non-0 host type, bad length, non-UTF8).
    for bad_sni in [
        &[0x00, 0x00, 0x00, 0x02, 0x00, 0x00][..],
        &[0x00, 0x00, 0x00, 0x06, 0x00, 0x04, 0x01, 0x00, 0x01, b'a'][..],
        &[0x00, 0x00, 0x00, 0x06, 0x00, 0x04, 0x00, 0x00, 0x05, b'a'][..],
        &[0x00, 0x00, 0x00, 0x06, 0x00, 0x04, 0x00, 0x00, 0x01, 0xff][..],
    ] {
        assert!(decode_hello_msg(&build_ch_with(&[0x13, 0x03], &[0], bad_sni), false).is_err());
    }
    // Bad key_share extension (wrong length / non-X25519 group).
    let bad_ks_len = [0x00, 0x33, 0x00, 0x01, 0x00];
    assert!(decode_hello_msg(&build_ch_with(&[0x13, 0x03], &[0], &bad_ks_len), false).is_err());
    let non_x25519_ks = [
        0x00, 0x33, 0x00, 0x08, 0x00, 0x06, 0x00, 0x17, 0x00, 0x02, 1, 2,
    ];
    assert!(decode_hello_msg(&build_ch_with(&[0x13, 0x03], &[0], &non_x25519_ks), false).is_err());
    // Valid X25519 key_share without supported_versions -> TLS 1.3 not negotiated.
    let mut only_ks = vec![0x00, 0x33, 0x00, 0x26, 0x00, 0x24, 0x00, 0x1d, 0x00, 0x20];
    only_ks.extend_from_slice(&[0x42; 32]);
    assert!(decode_hello_msg(&build_ch_with(&[0x13, 0x03], &[0], &only_ks), false).is_err());

    // 4. Loopback TLS 1.3 handshake with timeouts, PeerAlert, and graceful close!
    use crate::port_cap::{NetGrant, PortCaps, PortRange};
    use crate::port_net::NetHost;
    use crate::tls_chain::builder::{X509BuildParams, build_signed_x509_v3_der};
    use crate::tls_chain::sig::{RsaPrivateKey, RsaPublicKey, X509SigAlg};
    use crate::tls_chain::{BasicConstraints, KeyUsage, TrustStore};
    use std::net::{IpAddr, Ipv4Addr, SocketAddr};
    use std::time::Duration;

    const RSA_E: &[u8] = &[0x01, 0x00, 0x01];
    const N_HEX: &str = "96711d0e65ccdbc9d447942689efde19deeb8dc535bf713ef64a86a08be9b703de4f0f117bd76a287d5beba231b44abd9fb93a665a72135401ae0260f59971ff3547fc5c60835269a7bfd648337c0619e6748213c0671f033bc7d550497ffdef840cb979ce1f684651c8c30f03c22589b3ca93b33bcdc3bb95f1c0446dba519688d73f6c65d837ee8e9f5540ab8f48a6234c80f492ac393577c7deb1e067d756ad1f9bef1abbff5c5616e3d096cc9c00c400eb4b833a11019979a847414a9e7e977824e0bda44869e8e97733d0f40e825a92d18e1085c079db58f7c6258d044daf12532892c2e80a1f8db341ee7ded6e38a69d2cb08b6804c1f29d0e6a7f0613";
    const D_HEX: &str = "11e5f134064e8213980ad00869bebce8cd09af3b3832c7915b11f0c46700ee422a8fb3563c2a9bb9a778692749cc8e5bd305e179cde6e67fc71761b71161291bd8c5f0b338d446d8c51960b004580c0dc6ca33b38fdf74e41897a4bc419255aeca420d4afd87e50b00ade6ef015e76c2d43e14a66d4604b46b99706b73b68800371966eab6e41930f31de38056bc1ef21f40771fbe0dc259fa92487b6e8f232d73a3d39a087c3e603c1b27f6c3c0e41f3e3d96a75692238c2b735c05130d5e65af0412f7ebdf363ae708feaf8133b54b6f9f9e296c7481a5bb3e83095c2fa5c962abe70157b674f7af9f6442e5a270cc7e1694f0ee0301e7da7866bc18cf5201";
    let unhex = |s: &str| -> Vec<u8> {
        s.as_bytes()
            .as_chunks::<2>()
            .0
            .iter()
            .map(|p| u8::from_str_radix(std::str::from_utf8(p).expect("u"), 16).expect("h"))
            .collect()
    };
    let n = unhex(N_HEX);
    let d = unhex(D_HEX);
    let pk = RsaPublicKey::from_be_bytes(&n, RSA_E).expect("pk");
    let sk = RsaPrivateKey::from_be_bytes(&n, RSA_E, &d).expect("sk");
    let cert_der = build_signed_x509_v3_der(
        &X509BuildParams {
            serial: 7,
            issuer_cn: "api.local",
            subject_cn: "api.local",
            not_before_utc: 20_250_101_000_000,
            not_after_utc: 20_400_101_000_000,
            subject_public_key: &pk,
            basic_constraints: Some(BasicConstraints {
                is_ca: true,
                path_len_constraint: Some(0),
            }),
            key_usage: Some(KeyUsage::from_raw_bits(0x84)),
            dns_sans: &["api.local"],
            ip_sans: &[IpAddr::V4(Ipv4Addr::LOCALHOST)],
            sig_alg: X509SigAlg::RsaPkcs1Sha256,
            pss_salt: [0x55; 32],
        },
        &sk,
    )
    .expect("cert");

    let caps = PortCaps::deny_all()
        .allow_net_listen(NetGrant::loopback_v4(PortRange::any()))
        .allow_net_connect(NetGrant::loopback_v4(PortRange::any()));
    let host = NetHost::new(caps.clone());
    let listener =
        TlsTcpListener::bind(&host, SocketAddr::from(([127, 0, 0, 1], 0))).expect("bind");
    let addr = listener.local_addr().expect("addr");
    let scfg = TlsServerConfig {
        cert_chain_der: vec![cert_der.clone()],
        leaf_private_key: sk,
        server_ephemeral_seed: [0x99; 32],
        read_timeout: Some(Duration::from_secs(5)),
        write_timeout: Some(Duration::from_secs(5)),
    };
    let srv = std::thread::spawn(move || {
        let mut stream = listener.accept_tls(&scfg).expect("accept_tls");
        assert_eq!(stream.peer_sni(), Some("api.local"));
        // Receive empty payload first, then "ping".
        let empty = stream.recv_app_data().expect("recv empty").expect("some");
        assert!(empty.bytes.is_empty());
        let msg = stream.recv_app_data().expect("recv").expect("some");
        assert_eq!(msg.bytes.as_slice(), b"ping");
        stream.send_app_data(b"pong").expect("send");
        // Send fatal alert (level=2, desc=40) to test PeerAlert branch on client.
        let frame = stream
            .records
            .seal_record(TLS_CT_ALERT, &[2, 40], 0)
            .expect("alert");
        crate::tls_tcp::record::write_tls_wire_record(&mut stream.sock, &frame).expect("w");
        stream.close().expect("close");

        // Second connection: send unexpected post-handshake TLS_CT_HANDSHAKE record, then drop unclosed!
        let mut s_unexp = listener.accept_tls(&scfg).expect("accept_tls 2");
        let bad_ct_frame = s_unexp
            .records
            .seal_record(TLS_CT_HANDSHAKE, &[1, 2, 3], 0)
            .expect("hs frame");
        crate::tls_tcp::record::write_tls_wire_record(&mut s_unexp.sock, &bad_ct_frame)
            .expect("w2");
        drop(s_unexp);
    });

    let mut store = TrustStore::new();
    store.add_root_der(&cert_der).expect("add root");
    let ccfg = TlsClientConfig {
        server_name: "api.local".to_owned(),
        server_name_taint: TlsTaintLabel::Clean,
        trust_store: store.clone(),
        now_utc: 20_300_101_000_000,
        client_ephemeral_seed: [0xaa; 32],
        connect_timeout: Some(Duration::from_secs(5)),
        read_timeout: Some(Duration::from_secs(5)),
        write_timeout: Some(Duration::from_secs(5)),
    };
    // Tainted SNI rejected fail-closed before socket connect.
    let mut bad_taint = ccfg.clone();
    bad_taint.server_name_taint = TlsTaintLabel::Untrusted;
    assert!(matches!(
        TlsTcpStream::connect(&host, addr, &bad_taint),
        Err(TlsTcpError::TaintViolation { .. })
    ));

    let mut cli = TlsTcpStream::connect(&host, addr, &ccfg).expect("connect");
    assert_eq!(cli.send_app_data(&[]).expect("send empty"), 0);
    cli.send_app_data(b"ping").expect("send ping");
    let reply = cli.recv_app_data().expect("recv pong").expect("some");
    assert_eq!(reply.bytes.as_slice(), b"pong");
    assert!(matches!(
        cli.recv_app_data(),
        Err(TlsTcpError::PeerAlert {
            level: 2,
            description: 40
        })
    ));
    // Stream is now closed -> both send_app_data and recv_app_data fail with StreamClosed.
    assert!(matches!(
        cli.send_app_data(b"after"),
        Err(TlsTcpError::StreamClosed)
    ));
    assert!(matches!(
        cli.recv_app_data(),
        Err(TlsTcpError::StreamClosed)
    ));
    cli.close().expect("close cli");

    // Second connection: triggers unexpected post-handshake CT (`InvalidRecord`) + Drop on unclosed stream.
    let mut cli2 = TlsTcpStream::connect(&host, addr, &ccfg).expect("connect 2");
    assert!(matches!(
        cli2.recv_app_data(),
        Err(TlsTcpError::InvalidRecord(_))
    ));
    drop(cli2);
    srv.join().expect("join");

    // 5. Raw wire record error branches on read_tls_wire_record (bad CT, bad version, overflow).
    let l2 = TlsTcpListener::bind(&host, SocketAddr::from(([127, 0, 0, 1], 0))).expect("bind2");
    let a2 = l2.local_addr().expect("a2");
    let s2 = std::thread::spawn(move || {
        for bad_hdr in [
            [99u8, 0x03, 0x03, 0x00, 0x01], // bad outer CT
            [23u8, 0x03, 0x02, 0x00, 0x01], // bad version
            [23u8, 0x03, 0x03, 0xff, 0xff], // overflow
        ] {
            let (mut sock, _) = l2.accept_raw().expect("acc raw");
            let _ = sock.write_all(&bad_hdr);
        }
    });
    for _ in 0..3 {
        let mut c = host.connect(a2, Some(Duration::from_secs(2))).expect("c");
        assert!(crate::tls_tcp::record::read_tls_wire_record(&mut c).is_err());
    }
    s2.join().expect("j2");

    // 6. Handshake non-ClientHello / non-ServerHello record rejection (handshake.rs lines 181 & 247).
    let l3 = TlsTcpListener::bind(&host, SocketAddr::from(([127, 0, 0, 1], 0))).expect("bind3");
    let a3 = l3.local_addr().expect("a3");
    let c3 = std::thread::spawn({
        let host_c = NetHost::new(caps.clone());
        move || {
            let mut s = host_c
                .connect(a3, Some(Duration::from_secs(2)))
                .expect("c3");
            let _ = s.write_all(&[23u8, 0x03, 0x03, 0x00, 0x01, 0x00]);
        }
    });
    let scfg_err = TlsServerConfig {
        cert_chain_der: vec![cert_der],
        leaf_private_key: RsaPrivateKey::from_be_bytes(&n, RSA_E, &d).expect("sk2"),
        server_ephemeral_seed: [0x99; 32],
        read_timeout: Some(Duration::from_secs(2)),
        write_timeout: Some(Duration::from_secs(2)),
    };
    assert!(l3.accept_tls(&scfg_err).is_err());
    c3.join().expect("c3j");

    let l4 = TlsTcpListener::bind(&host, SocketAddr::from(([127, 0, 0, 1], 0))).expect("bind4");
    let a4 = l4.local_addr().expect("a4");
    let s4 = std::thread::spawn(move || {
        let (mut sock, _) = l4.accept_raw().expect("a4");
        let _ = crate::tls_tcp::record::read_tls_wire_record(&mut sock);
        let _ = sock.write_all(&[23u8, 0x03, 0x03, 0x00, 0x01, 0x00]);
    });
    assert!(TlsTcpStream::connect(&host, a4, &ccfg).is_err());
    s4.join().expect("s4j");

    // 7. Record inner-plaintext edge errors (all-zero, invalid inner CT, empty handshake/alert)
    //    + wire.rs truncation/malformed branches.
    use crate::tls_chain::sig::tls13_server_cert_verify_input;
    use crate::tls_tcp::crypto::{chacha20_poly1305_seal, finished_verify_data};
    use crate::tls_tcp::handshake::{
        derive_hs_secrets, next_hs_msg, traffic_key_iv, verify_server_cert_verify,
    };
    use crate::tls_tcp::record::{read_tls_wire_record, write_tls_wire_record};
    use crate::tls_tcp::wire::{
        HS_CERTIFICATE, HS_CERTIFICATE_VERIFY, HS_ENCRYPTED_EXTENSIONS, HS_FINISHED, wrap_hs_msg,
        wrap_plaintext_hs_record,
    };
    use crate::tls_tcp::x25519::x25519_public_key;

    let craft_inner = |inner: &[u8], key: &[u8; 32], iv: &[u8; 12], seq: u64| -> Vec<u8> {
        let nonce = tls_record_nonce(iv, seq).expect("nonce");
        let wlen = inner.len() + 16;
        let hdr = [
            TLS_CT_APPLICATION_DATA,
            0x03,
            0x03,
            ((wlen >> 8) & 0xff) as u8,
            (wlen & 0xff) as u8,
        ];
        let (ct, tag) = chacha20_poly1305_seal(key, &nonce, &hdr, inner).expect("seal");
        let mut f = Vec::with_capacity(5 + ct.len() + 16);
        f.extend_from_slice(&hdr);
        f.extend_from_slice(&ct);
        f.extend_from_slice(&tag);
        f
    };
    let mut rec2 = TlsRecordLayer::new(k, iv, k, iv);
    assert!(matches!(
        rec2.open_record(&craft_inner(&[0, 0, 0], &k, &iv, 0)),
        Err(TlsTcpError::BadRecordMac)
    ));
    assert!(matches!(
        rec2.open_record(&craft_inner(&[1, 2, 0x99], &k, &iv, 0)),
        Err(TlsTcpError::BadRecordMac)
    ));
    assert!(matches!(
        rec2.open_record(&craft_inner(&[TLS_CT_HANDSHAKE], &k, &iv, 0)),
        Err(TlsTcpError::InvalidRecord(_))
    ));

    // wire.rs error branches: bad version, bad ext_len, bad server cipher, truncated ext,
    // truncated key_share, truncated cert entry & cert extensions.
    let mut sh_bad_ver = encode_server_hello(&[1; 32], &[], &[2; 32]);
    sh_bad_ver[5] = 0x02;
    assert!(decode_hello_msg(&sh_bad_ver, true).is_err());
    let mut sh_bad_ciph = encode_server_hello(&[1; 32], &[], &[2; 32]);
    sh_bad_ciph[39] = 0x01;
    assert!(decode_hello_msg(&sh_bad_ciph, true).is_err());
    let mut sh_bad_extlen = encode_server_hello(&[1; 32], &[], &[2; 32]);
    sh_bad_extlen[42] = 0xff;
    assert!(decode_hello_msg(&sh_bad_extlen, true).is_err());
    let mut sh_trunc_ext = encode_server_hello(&[1; 32], &[], &[2; 32]);
    sh_trunc_ext[46] = 0x00;
    sh_trunc_ext[47] = 0x7f;
    assert!(decode_hello_msg(&sh_trunc_ext, true).is_err());
    // Cert message with truncated cert entry and truncated cert extensions.
    assert!(decode_cert_message(&[0, 0, 0, 5, 0, 0, 99, 1, 2]).is_err());
    assert!(decode_cert_message(&[0, 0, 0, 6, 0, 0, 1, 0xaa, 0, 9]).is_err());

    // 8. handshake.rs direct helpers: low-order X25519, verify_server_cert_verify errors, next_hs_msg errors.
    assert!(derive_hs_secrets(&[1u8; 32], &[0u8; 32], b"tr").is_err());
    let verified_leaf = crate::tls_chain::verify_certificate_chain(
        &[scfg_err.cert_chain_der[0].as_slice()],
        &store,
        "api.local",
        20_300_101_000_000,
    )
    .expect("leaf");
    assert!(verify_server_cert_verify(&[0x00, 0x00, 0x00, 0x00], &verified_leaf, b"tr").is_err());
    assert!(
        verify_server_cert_verify(&[0x08, 0x04, 0x00, 0x10, 0xaa], &verified_leaf, b"tr").is_err()
    );
    let mut bad_cv = vec![0x08, 0x04, 0x00, 0x80];
    bad_cv.extend_from_slice(&[0u8; 128]);
    assert!(verify_server_cert_verify(&bad_cv, &verified_leaf, b"tr").is_err());

    // next_hs_msg: unexpected handshake type in buffer + non-handshake encrypted record from socket.
    let l5 = TlsTcpListener::bind(&host, SocketAddr::from(([127, 0, 0, 1], 0))).expect("bind5");
    let a5 = l5.local_addr().expect("a5");
    let s5 = std::thread::spawn(move || {
        let (mut sock, _) = l5.accept_raw().expect("a5");
        let mut srv_rec = TlsRecordLayer::new(k, iv, k, iv);
        let app = srv_rec
            .seal_record(TLS_CT_APPLICATION_DATA, b"not-hs", 0)
            .expect("seal app");
        let _ = write_tls_wire_record(&mut sock, &app);
    });
    let mut c5 = host.connect(a5, Some(Duration::from_secs(2))).expect("c5");
    let mut cli_rec = TlsRecordLayer::new(k, iv, k, iv);
    let mut wrong_buf = wrap_hs_msg(HS_FINISHED, &[0u8; 32]);
    assert!(
        next_hs_msg(
            &mut c5,
            &mut cli_rec,
            &mut wrong_buf,
            HS_ENCRYPTED_EXTENSIONS
        )
        .is_err()
    );
    let mut empty_buf = Vec::new();
    assert!(
        next_hs_msg(
            &mut c5,
            &mut cli_rec,
            &mut empty_buf,
            HS_ENCRYPTED_EXTENSIONS
        )
        .is_err()
    );
    s5.join().expect("s5j");

    // 9. Scripted client & server handshake rejection paths:
    //    (a) non-empty ServerHello session_id, (b) bad Server Finished MAC, (c) trailing server bytes,
    //    (d) bad Client Finished MAC, (e) trailing client bytes.
    for mode in 0u8..3 {
        let l_sh = TlsTcpListener::bind(&host, SocketAddr::from(([127, 0, 0, 1], 0))).expect("bsh");
        let a_sh = l_sh.local_addr().expect("ash");
        let cert_copy = scfg_err.cert_chain_der.clone();
        let n_copy = n.clone();
        let d_copy = d.clone();
        let thr = std::thread::spawn(move || {
            let (mut sock, _) = l_sh.accept_raw().expect("acc sh");
            let ch_wire = read_tls_wire_record(&mut sock).expect("ch");
            let ch_msg = &ch_wire[5..];
            let parsed_ch = decode_hello_msg(ch_msg, false).expect("dec ch");
            let s_seed = [0x42u8; 32];
            let s_pub = x25519_public_key(&s_seed);
            let sid: &[u8] = if mode == 0 { &[1, 2, 3, 4] } else { &[] };
            let sh_msg = encode_server_hello(&[0x77; 32], sid, &s_pub);
            let _ = write_tls_wire_record(&mut sock, &wrap_plaintext_hs_record(&sh_msg));
            if mode == 0 {
                return;
            }
            let mut tr = Vec::new();
            tr.extend_from_slice(ch_msg);
            tr.extend_from_slice(&sh_msg);
            let sec = derive_hs_secrets(&s_seed, &parsed_ch.x25519_pub, &tr).expect("sec");
            let (ck, civ) = traffic_key_iv(&sec.c_hs_traffic);
            let (sk, siv) = traffic_key_iv(&sec.s_hs_traffic);
            let mut hs = TlsRecordLayer::new(sk, siv, ck, civ);
            let ee = wrap_hs_msg(HS_ENCRYPTED_EXTENSIONS, &[0, 0]);
            let cm = encode_cert_message(&cert_copy).expect("cm");
            tr.extend_from_slice(&ee);
            tr.extend_from_slice(&cm);
            let skey = RsaPrivateKey::from_be_bytes(&n_copy, RSA_E, &d_copy).expect("sk");
            let sig = crate::tls_chain::rsa_pss_sha256_sign(
                &skey,
                &tls13_server_cert_verify_input(&tr),
                &[0x11; 32],
            )
            .expect("sig");
            let mut cvb = vec![0x08, 0x04, (sig.len() >> 8) as u8, (sig.len() & 0xff) as u8];
            cvb.extend_from_slice(&sig);
            let cv = wrap_hs_msg(HS_CERTIFICATE_VERIFY, &cvb);
            tr.extend_from_slice(&cv);
            let mut sfin_vd = finished_verify_data(&sec.s_hs_traffic, &tr);
            if mode == 1 {
                sfin_vd[0] ^= 0xff; // corrupted Server Finished MAC
            }
            let sfin = wrap_hs_msg(HS_FINISHED, &sfin_vd);
            let mut flight = Vec::new();
            flight.extend_from_slice(&ee);
            flight.extend_from_slice(&cm);
            flight.extend_from_slice(&cv);
            flight.extend_from_slice(&sfin);
            if mode == 2 {
                flight.push(0x99); // trailing byte after Server Finished
            }
            let f = hs.seal_record(TLS_CT_HANDSHAKE, &flight, 0).expect("f");
            let _ = write_tls_wire_record(&mut sock, &f);
        });
        assert!(TlsTcpStream::connect(&host, a_sh, &ccfg).is_err());
        thr.join().expect("thr");
    }

    for cli_mode in 0u8..2 {
        let l_cf = TlsTcpListener::bind(&host, SocketAddr::from(([127, 0, 0, 1], 0))).expect("bcf");
        let a_cf = l_cf.local_addr().expect("acf");
        let host_c = NetHost::new(caps.clone());
        let thr = std::thread::spawn(move || {
            let mut sock = host_c
                .connect(a_cf, Some(Duration::from_secs(2)))
                .expect("cf");
            let c_seed = [0x55u8; 32];
            let c_pub = x25519_public_key(&c_seed);
            let ch = encode_client_hello(&[0x66; 32], &c_pub, Some("api.local"));
            let _ = write_tls_wire_record(&mut sock, &wrap_plaintext_hs_record(&ch));
            let sh_wire = read_tls_wire_record(&mut sock).expect("sh");
            let sh_msg = &sh_wire[5..];
            let psh = decode_hello_msg(sh_msg, true).expect("psh");
            let mut tr = Vec::new();
            tr.extend_from_slice(&ch);
            tr.extend_from_slice(sh_msg);
            let sec = derive_hs_secrets(&c_seed, &psh.x25519_pub, &tr).expect("sec");
            let (ck, civ) = traffic_key_iv(&sec.c_hs_traffic);
            let (sk, siv) = traffic_key_iv(&sec.s_hs_traffic);
            let mut hs = TlsRecordLayer::new(ck, civ, sk, siv);
            let mut hb = Vec::new();
            let _ = next_hs_msg(&mut sock, &mut hs, &mut hb, HS_ENCRYPTED_EXTENSIONS);
            let _ = next_hs_msg(&mut sock, &mut hs, &mut hb, HS_CERTIFICATE);
            let _ = next_hs_msg(&mut sock, &mut hs, &mut hb, HS_CERTIFICATE_VERIFY);
            let _ = next_hs_msg(&mut sock, &mut hs, &mut hb, HS_FINISHED);
            let mut bad_cfin = wrap_hs_msg(HS_FINISHED, &[0xbb; 32]);
            if cli_mode == 1 {
                bad_cfin.push(0x42); // trailing client Finished byte
            }
            let f = hs.seal_record(TLS_CT_HANDSHAKE, &bad_cfin, 0).expect("fc");
            let _ = write_tls_wire_record(&mut sock, &f);
        });
        assert!(l_cf.accept_tls(&scfg_err).is_err());
        thr.join().expect("thr cf");
    }

    // 10. tls_tcp.rs timeout error branches (`Duration::ZERO` -> InvalidInput on Linux), `None` timeouts,
    //     tampered record on recv_app_data, EOF on recv_app_data, and closed-socket send/close `?` errors.
    let l_to = TlsTcpListener::bind(&host, SocketAddr::from(([127, 0, 0, 1], 0))).expect("bto");
    let a_to = l_to.local_addr().expect("ato");
    let s_to = std::thread::spawn(move || {
        for _ in 0..3 {
            let _ = l_to.accept_raw();
        }
    });
    let mut bad_rt = ccfg.clone();
    bad_rt.read_timeout = Some(Duration::ZERO);
    assert!(TlsTcpStream::connect(&host, a_to, &bad_rt).is_err());
    let mut bad_wt = ccfg.clone();
    bad_wt.read_timeout = None;
    bad_wt.write_timeout = Some(Duration::ZERO);
    assert!(TlsTcpStream::connect(&host, a_to, &bad_wt).is_err());
    let mut none_t = ccfg.clone();
    none_t.read_timeout = None;
    none_t.write_timeout = None;
    assert!(TlsTcpStream::connect(&host, a_to, &none_t).is_err());
    s_to.join().expect("sto");

    // Live stream error branches on send_app_data(&[]), send_app_data(b"x"), recv_app_data (tampered & EOF), close().
    let l_err = TlsTcpListener::bind(&host, SocketAddr::from(([127, 0, 0, 1], 0))).expect("berr");
    let a_err = l_err.local_addr().expect("aerr");
    let scfg_live = TlsServerConfig {
        cert_chain_der: scfg_err.cert_chain_der.clone(),
        leaf_private_key: RsaPrivateKey::from_be_bytes(&n, RSA_E, &d).expect("sk3"),
        server_ephemeral_seed: [0x77; 32],
        read_timeout: Some(Duration::from_secs(2)),
        write_timeout: Some(Duration::from_secs(2)),
    };
    let s_live = std::thread::spawn(move || {
        let mut s = l_err.accept_tls(&scfg_live).expect("acc live");
        // Send a tampered ciphertext record directly over s.sock, then close peer socket -> EOF!
        let mut frame = s
            .records
            .seal_record(TLS_CT_APPLICATION_DATA, b"hi", 0)
            .expect("sf");
        let last = frame.len() - 1;
        frame[last] ^= 0xff;
        let _ = write_tls_wire_record(&mut s.sock, &frame);
        drop(s);
    });
    let mut cli_live = TlsTcpStream::connect(&host, a_err, &ccfg).expect("conn live");
    assert!(
        cli_live
            .send_record(TLS_CT_APPLICATION_DATA, &[0u8; 16_385])
            .is_err()
    );
    assert!(matches!(
        cli_live.recv_app_data(),
        Err(TlsTcpError::BadRecordMac)
    ));
    assert!(matches!(
        cli_live.recv_app_data(),
        Err(TlsTcpError::UnexpectedEof)
    ));
    // Shut down write half first -> hits write_tls_wire_record Err on send_app_data(&[]), send_app_data(b"abc"), close()!
    let _ = cli_live.sock.shutdown(Shutdown::Write);
    assert!(cli_live.send_app_data(&[]).is_err());
    assert!(cli_live.send_app_data(b"abc").is_err());
    assert!(cli_live.close().is_err());
    s_live.join().expect("slive");

    // Server configure_socket Err (`read_timeout = Some(Duration::ZERO)` -> L162) + seal_record overflow.
    let l_srv_to =
        TlsTcpListener::bind(&host, SocketAddr::from(([127, 0, 0, 1], 0))).expect("bsto");
    let a_srv_to = l_srv_to.local_addr().expect("asto");
    let c_srv_to = std::thread::spawn({
        let hc = NetHost::new(caps.clone());
        move || {
            let _ = hc.connect(a_srv_to, Some(Duration::from_secs(2)));
        }
    });
    let mut bad_scfg = TlsServerConfig {
        cert_chain_der: scfg_err.cert_chain_der.clone(),
        leaf_private_key: RsaPrivateKey::from_be_bytes(&n, RSA_E, &d).expect("sk4"),
        server_ephemeral_seed: [0x88; 32],
        read_timeout: Some(Duration::ZERO),
        write_timeout: None,
    };
    assert!(l_srv_to.accept_tls(&bad_scfg).is_err());
    c_srv_to.join().expect("csto");
    bad_scfg.read_timeout = Some(Duration::from_secs(2));

    // 11. handshake.rs fine-grained failure paths: fragmented next_hs_msg (L131), tampered record in next_hs_msg (L134),
    //     empty/short verify_server_cert_verify (L149/L154), client EOF/bad-CH (L245/L250),
    //     server bad-SH/low-order-X25519/EOF-at-EE/Cert/CV/SFin/bad-Cert/bad-CV (L184,197,203..206,213,223).
    assert!(verify_server_cert_verify(&[], &verified_leaf, b"tr").is_err());
    assert!(verify_server_cert_verify(&[0x08, 0x04, 0x00], &verified_leaf, b"tr").is_err());
    // Fragmented handshake message across 2 encrypted records (hits next_hs_msg L131) + tampered next record (hits L134).
    let l_frag = TlsTcpListener::bind(&host, SocketAddr::from(([127, 0, 0, 1], 0))).expect("bfr");
    let a_frag = l_frag.local_addr().expect("afr");
    let s_frag = std::thread::spawn(move || {
        let (mut sock, _) = l_frag.accept_raw().expect("afr");
        let mut srec = TlsRecordLayer::new(k, iv, k, iv);
        let msg = wrap_hs_msg(HS_ENCRYPTED_EXTENSIONS, &[0, 0]);
        let f1 = srec
            .seal_record(TLS_CT_HANDSHAKE, &msg[..4], 0)
            .expect("f1");
        let f2 = srec
            .seal_record(TLS_CT_HANDSHAKE, &msg[4..], 0)
            .expect("f2");
        let mut f3 = srec.seal_record(TLS_CT_HANDSHAKE, &msg, 0).expect("f3");
        let flast = f3.len() - 1;
        f3[flast] ^= 0xff;
        let _ = write_tls_wire_record(&mut sock, &f1);
        let _ = write_tls_wire_record(&mut sock, &f2);
        let _ = write_tls_wire_record(&mut sock, &f3);
    });
    let mut c_frag = host
        .connect(a_frag, Some(Duration::from_secs(2)))
        .expect("cfr");
    let mut crec = TlsRecordLayer::new(k, iv, k, iv);
    let mut fbuf = Vec::new();
    assert!(next_hs_msg(&mut c_frag, &mut crec, &mut fbuf, HS_ENCRYPTED_EXTENSIONS).is_ok());
    assert!(next_hs_msg(&mut c_frag, &mut crec, &mut fbuf, HS_CERTIFICATE).is_err());
    s_frag.join().expect("sfr");

    // Server-side EOF (L245) & malformed ClientHello (L250).
    for sm in 0u8..2 {
        let ls = TlsTcpListener::bind(&host, SocketAddr::from(([127, 0, 0, 1], 0))).expect("bs");
        let as_ = ls.local_addr().expect("as");
        let hc = NetHost::new(caps.clone());
        let thr = std::thread::spawn(move || {
            let mut s = hc.connect(as_, Some(Duration::from_secs(2))).expect("cs");
            if sm == 1 {
                let mut ch = encode_client_hello(&[1; 32], &[2; 32], None);
                ch[5] = 0x02; // bad legacy version -> decode_hello_msg Err
                let _ = write_tls_wire_record(&mut s, &wrap_plaintext_hs_record(&ch));
            }
        });
        assert!(ls.accept_tls(&bad_scfg).is_err());
        thr.join().expect("ts");
    }

    // Client-side: bad SH (L184), low-order pubkey (L197), EOF after SH/EE/Cert/CV (L203..206), bad Cert (L213), bad CV (L223).
    for cm in 0u8..8 {
        let lc = TlsTcpListener::bind(&host, SocketAddr::from(([127, 0, 0, 1], 0))).expect("bc");
        let ac = lc.local_addr().expect("ac");
        let cert_copy = scfg_err.cert_chain_der.clone();
        let thr = std::thread::spawn(move || {
            let (mut sock, _) = lc.accept_raw().expect("ac");
            let ch_wire = read_tls_wire_record(&mut sock).expect("chw");
            let ch_msg = &ch_wire[5..];
            let pch = decode_hello_msg(ch_msg, false).expect("pch");
            let s_seed = [0x42u8; 32];
            let s_pub = if cm == 1 {
                [0u8; 32]
            } else {
                x25519_public_key(&s_seed)
            };
            let mut sh_msg = encode_server_hello(&[0x77; 32], &[], &s_pub);
            if cm == 0 {
                sh_msg[5] = 0x02; // bad SH version
            }
            let _ = write_tls_wire_record(&mut sock, &wrap_plaintext_hs_record(&sh_msg));
            if cm <= 2 {
                return;
            }
            let mut tr = Vec::new();
            tr.extend_from_slice(ch_msg);
            tr.extend_from_slice(&sh_msg);
            let sec = derive_hs_secrets(&s_seed, &pch.x25519_pub, &tr).expect("sec");
            let (ck, civ) = traffic_key_iv(&sec.c_hs_traffic);
            let (sk, siv) = traffic_key_iv(&sec.s_hs_traffic);
            let mut hs = TlsRecordLayer::new(sk, siv, ck, civ);
            let ee = wrap_hs_msg(HS_ENCRYPTED_EXTENSIONS, &[0, 0]);
            let cm_msg = if cm == 6 {
                wrap_hs_msg(HS_CERTIFICATE, &[0, 0, 0, 5, 0, 0, 99, 1, 2])
            } else {
                encode_cert_message(&cert_copy).expect("cm")
            };
            let bad_cv_msg =
                wrap_hs_msg(HS_CERTIFICATE_VERIFY, &[0x08, 0x04, 0x00, 0x02, 0xaa, 0xbb]);
            let sfin_msg = wrap_hs_msg(HS_FINISHED, &[0xaa; 32]);
            let mut flight = Vec::new();
            flight.extend_from_slice(&ee);
            if cm >= 4 {
                flight.extend_from_slice(&cm_msg);
            }
            if cm >= 5 {
                flight.extend_from_slice(&bad_cv_msg);
            }
            if cm >= 6 {
                flight.extend_from_slice(&sfin_msg);
            }
            let f = hs.seal_record(TLS_CT_HANDSHAKE, &flight, 0).expect("fl");
            let _ = write_tls_wire_record(&mut sock, &f);
        });
        assert!(TlsTcpStream::connect(&host, ac, &ccfg).is_err());
        thr.join().expect("tc");
    }
}
