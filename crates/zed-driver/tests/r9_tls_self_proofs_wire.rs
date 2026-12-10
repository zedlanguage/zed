//! End-to-end integration tests for `R9-02c/ring2-crypto` (RFC 5280/6125 X.509 CA-chain
//! & hostname verification + live loopback TCP TLS 1.3 transport) and `R9-02c/self-proofs`
//! (real MLIR/LLVM vs Cranelift vs `zed-kernel` 5-tier differential oracle + `--replay-only`
//! self-proof bundle verifier in both `SyntaxMode::Legacy` and `SyntaxMode::DotAssign`).

#![forbid(unsafe_code)]

#[path = "support/r9_tls_pki.rs"]
mod pki;

use std::error::Error;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
use std::thread;
use std::time::Duration;

use pki::{NOW_UTC, RSA_E, build_test_pki, ca_spec, decode_hex, leaf_spec, make_cert};
use zed_driver::{
    CompileConfig, LlvmOracleConfig, LlvmOracleError, SyntaxMode, audit_self_proof_bundle,
    build_module_farkas_witness, build_self_proof_bundle, compile_and_run_mlir_module,
    compile_source, mlir_surface_to_canonical, verify_farkas_witness,
    verify_llvm_differential_and_self_proof, verify_tier_parity,
};
use zed_intern::Interner;
use zed_rt::port_net::{NetError, NetGrant, NetHost, PortRange};
use zed_rt::{
    BasicConstraints, KeyUsage, MAX_CHAIN_LEN, PortCaps, RsaPublicKey, TLS_CT_HANDSHAKE,
    TlsChainError, TlsClientConfig, TlsRecordState, TlsServerConfig, TlsTaintLabel, TlsTcpError,
    TlsTcpListener, TlsTcpStream, TrustStore, X509Certificate, X509SigAlg, chacha20_poly1305_open,
    chacha20_poly1305_seal, hkdf_expand_label, hkdf_extract, is_valid_dns_hostname,
    match_dns_pattern, tls_record_nonce, verify_certificate_chain, x25519, x25519_public_key,
};
use zed_types::TypeArena;
use zed_verify::{
    FarkasConclusion, Grade, PROOF_KERNEL_VERSION, ProofCacheKey, ProofTerm, WitnessBlock,
    WitnessKind, ZedProofArtifact, encode_proof_term, expr_digest, format_proof_pin,
    proof_artifact_digest,
};

type TestRes = Result<(), Box<dyn Error>>;

fn loopback_net_host() -> NetHost {
    NetHost::new(
        PortCaps::deny_all()
            .allow_net_listen(NetGrant::loopback_v4(PortRange::any()))
            .allow_net_connect(NetGrant::loopback_v4(PortRange::ephemeral())),
    )
}

#[test]
fn tls_crypto_rfc8439_rfc7748_and_rfc8448_vectors() -> TestRes {
    let mut a_priv = [0u8; 32];
    let mut b_priv = [0u8; 32];
    a_priv.copy_from_slice(&decode_hex(
        "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a",
    )?);
    b_priv.copy_from_slice(&decode_hex(
        "5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb",
    )?);
    let (a_pub, b_pub) = (x25519_public_key(&a_priv), x25519_public_key(&b_priv));
    let (sab, sba) = (x25519(&a_priv, &b_pub), x25519(&b_priv, &a_pub));
    assert_eq!(
        a_pub.as_slice(),
        decode_hex("8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a")?.as_slice()
    );
    assert_eq!(sab, sba);
    assert_eq!(
        sab.as_slice(),
        decode_hex("4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742")?.as_slice()
    );

    let mut key = [0u8; 32];
    for (i, b) in key.iter_mut().enumerate() {
        *b = (0x80 + i) as u8;
    }
    let mut nonce = [0u8; 12];
    nonce.copy_from_slice(&decode_hex("070000004041424344454647")?);
    let aad = decode_hex("50515253c0c1c2c3c4c5c6c7")?;
    let pt = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
    let (ct, tag) = chacha20_poly1305_seal(&key, &nonce, &aad, pt).ok_or("aead seal failed")?;
    assert_eq!(
        tag.as_slice(),
        decode_hex("1ae10b594f09e26a7e902ecbd0600691")?.as_slice()
    );
    assert_eq!(
        chacha20_poly1305_open(&key, &nonce, &aad, &ct, &tag).as_deref(),
        Some(pt.as_slice())
    );
    let mut bad_tag = tag;
    bad_tag[15] ^= 0x01;
    assert_eq!(
        chacha20_poly1305_open(&key, &nonce, &aad, &ct, &bad_tag),
        None
    );

    let early = hkdf_extract(&[0u8; 32], &[0u8; 32]);
    assert_eq!(
        early.as_slice(),
        decode_hex("33ad0a1c607ec03b09e6cd9893680ce210adf300aa1f2660e1b22e10f170f92a")?.as_slice()
    );
    let empty_hash =
        decode_hex("e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855")?;
    let mut derived = [0u8; 32];
    assert!(hkdf_expand_label(
        &early,
        b"derived",
        &empty_hash,
        &mut derived
    ));
    assert_eq!(
        derived.as_slice(),
        decode_hex("6f2615a108c702c5678f54fc9dbab69716c076189c48250cebeac3576c3611ba")?.as_slice()
    );
    assert_eq!(
        tls_record_nonce(&nonce, u64::MAX),
        Err(TlsTcpError::SequenceOverflow)
    );
    Ok(())
}

#[test]
fn live_loopback_tcp_tls13_three_cert_chain_and_bidirectional_exchange() -> TestRes {
    for sig_alg in [X509SigAlg::RsaPssSha256, X509SigAlg::RsaPkcs1Sha256] {
        let pki = build_test_pki(sig_alg)?;
        let v2 = verify_certificate_chain(
            &[&pki.leaf_der, &pki.inter_der],
            &pki.trust_store,
            "api.service.example.com",
            NOW_UTC,
        )?;
        assert_eq!(v2.verified_links, 2);
        let v3 = verify_certificate_chain(
            &[&pki.leaf_der, &pki.inter_der, &pki.root_der],
            &pki.trust_store,
            "127.0.0.1",
            NOW_UTC,
        )?;
        assert_eq!(v3.verified_links, 2);

        let host = loopback_net_host();
        let listener =
            TlsTcpListener::bind(&host, SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 0))?;
        let server_addr = listener.local_addr()?;
        let server_cfg = TlsServerConfig {
            cert_chain_der: vec![pki.leaf_der.clone(), pki.inter_der.clone()],
            leaf_private_key: pki.leaf_key.clone(),
            server_ephemeral_seed: [0x5au8; 32],
            read_timeout: Some(Duration::from_secs(5)),
            write_timeout: Some(Duration::from_secs(5)),
        };

        let large_reply: Vec<u8> = (0..20_000usize)
            .map(|i| ((i * 31 + 7) & 0xff) as u8)
            .collect();
        let expected_reply = large_reply.clone();
        let srv_thread =
            thread::spawn(move || -> Result<(Option<String>, Vec<u8>), TlsTcpError> {
                let mut srv = listener.accept_tls(&server_cfg)?;
                let sni = srv.peer_sni().map(str::to_owned);
                let req = srv.recv_app_data()?.ok_or(TlsTcpError::UnexpectedEof)?;
                assert_eq!(req.taint, TlsTaintLabel::Untrusted);
                let _ = srv.send_app_data(&large_reply)?;
                assert!(srv.recv_app_data()?.is_none());
                srv.close()?;
                Ok((sni, req.bytes))
            });

        let client_cfg = TlsClientConfig {
            server_name: "api.service.example.com".to_owned(),
            server_name_taint: TlsTaintLabel::Clean,
            trust_store: pki.trust_store.clone(),
            now_utc: NOW_UTC,
            client_ephemeral_seed: [0xa5u8; 32],
            connect_timeout: Some(Duration::from_secs(5)),
            read_timeout: Some(Duration::from_secs(5)),
            write_timeout: Some(Duration::from_secs(5)),
        };
        let mut client = TlsTcpStream::connect(&host, server_addr, &client_cfg)?;
        assert_eq!(client.verified_chain().map(|c| c.verified_links), Some(2));
        assert_eq!(client.peer_addr(), server_addr);
        let req_bytes = b"GET /health HTTP/1.1\r\nHost: api.service.example.com\r\n\r\n";
        assert_eq!(client.send_app_data(req_bytes)?, req_bytes.len());
        assert_eq!(client.write_seq(), 1);

        let mut received = Vec::new();
        while received.len() < expected_reply.len() {
            let chunk = client
                .recv_app_data()?
                .ok_or("unexpected early close_notify")?;
            assert_eq!(chunk.taint, TlsTaintLabel::Untrusted);
            received.extend_from_slice(&chunk.bytes);
        }
        assert_eq!(received, expected_reply);
        assert!(client.read_seq() >= 2);
        client.close()?;

        let (sni, got_req) = srv_thread.join().map_err(|_| "server thread panicked")??;
        assert_eq!(sni.as_deref(), Some("api.service.example.com"));
        assert_eq!(got_req, req_bytes);
    }
    Ok(())
}

#[test]
fn x509_chain_and_hostname_negative_controls_fail_closed() -> TestRes {
    let pki = build_test_pki(X509SigAlg::RsaPssSha256)?;
    let alg = X509SigAlg::RsaPssSha256;
    let chk = |c: &[&[u8]], h: &str, t: u64| verify_certificate_chain(c, &pki.trust_store, h, t);
    let li = [pki.leaf_der.as_slice(), pki.inter_der.as_slice()];

    assert!(match_dns_pattern(
        "server.example.com",
        "SERVER.example.COM"
    ));
    assert!(match_dns_pattern("*.example.com", "api.example.com"));
    for (pat, host) in [
        ("*.*.example.com", "a.b.example.com"),
        ("f*.example.com", "foo.example.com"),
        ("*foo.example.com", "barfoo.example.com"),
        ("*.com", "example.com"),
        ("*.example.com", "example.com"),
        ("*.example.com", "a.b.example.com"),
        ("127.0.0.1", "127.0.0.1"),
        ("*.0.0.1", "127.0.0.1"),
    ] {
        assert!(!match_dns_pattern(pat, host), "must reject ({pat}, {host})");
    }
    assert!(
        !is_valid_dns_hostname("")
            && !is_valid_dns_hostname("-bad.example.com")
            && !is_valid_dns_hostname("127.0.0.1")
    );

    assert!(matches!(
        chk(&li, "server.example.com", 20_450_101_000_000),
        Err(TlsChainError::Expired { .. })
    ));
    assert!(matches!(
        chk(&li, "server.example.com", 20_200_101_000_000),
        Err(TlsChainError::NotYetValid { .. })
    ));
    for h in [
        "wrong.example.com",
        "a.b.service.example.com",
        "10.0.0.1",
        "",
    ] {
        assert!(matches!(
            chk(&li, h, NOW_UTC),
            Err(TlsChainError::HostnameMismatch { .. })
        ));
    }

    assert_eq!(
        verify_certificate_chain(&li, &TrustStore::new(), "server.example.com", NOW_UTC),
        Err(TlsChainError::UntrustedRoot)
    );
    let self_leaf = make_cert(
        leaf_spec(
            99,
            "self.example.com",
            "self.example.com",
            pki.leaf_key.public_key(),
            &["self.example.com"],
            &[],
            alg,
        ),
        &pki.leaf_key,
    )?;
    assert_eq!(
        chk(&[&self_leaf], "self.example.com", NOW_UTC),
        Err(TlsChainError::UntrustedRoot)
    );

    let bc_no = BasicConstraints {
        is_ca: false,
        path_len_constraint: None,
    };
    let bc_0 = BasicConstraints {
        is_ca: true,
        path_len_constraint: Some(0),
    };
    let inter_no_ca = make_cert(
        ca_spec(
            10,
            "Zed Test Root CA",
            "Zed Test Intermediate CA",
            pki.inter_key.public_key(),
            bc_no,
            KeyUsage::KEY_CERT_SIGN,
            alg,
        ),
        &pki.root_key,
    )?;
    assert_eq!(
        chk(
            &[&pki.leaf_der, &inter_no_ca],
            "server.example.com",
            NOW_UTC
        ),
        Err(TlsChainError::MissingBasicConstraintsCa)
    );

    let inter_no_ku = make_cert(
        ca_spec(
            11,
            "Zed Test Root CA",
            "Zed Test Intermediate CA",
            pki.inter_key.public_key(),
            bc_0,
            KeyUsage::DIGITAL_SIGNATURE,
            alg,
        ),
        &pki.root_key,
    )?;
    assert_eq!(
        chk(
            &[&pki.leaf_der, &inter_no_ku],
            "server.example.com",
            NOW_UTC
        ),
        Err(TlsChainError::MissingKeyCertSign)
    );

    let tight_root = make_cert(
        ca_spec(
            12,
            "Zed Test Root CA",
            "Zed Test Root CA",
            pki.root_key.public_key(),
            bc_0,
            KeyUsage::KEY_CERT_SIGN,
            alg,
        ),
        &pki.root_key,
    )?;
    let mut tight_store = TrustStore::new();
    let _ = tight_store.add_root_der(&tight_root)?;
    assert_eq!(
        verify_certificate_chain(
            &[&pki.leaf_der, &pki.inter_der],
            &tight_store,
            "server.example.com",
            NOW_UTC
        ),
        Err(TlsChainError::PathLenExceeded {
            max_len: 0,
            intermediates_below: 1
        })
    );

    let mut tampered_inter = pki.inter_der.clone();
    let last_idx = tampered_inter.len() - 1;
    tampered_inter[last_idx] ^= 0x01;
    assert_eq!(
        verify_certificate_chain(
            &[&pki.leaf_der, &tampered_inter],
            &pki.trust_store,
            "server.example.com",
            NOW_UTC
        ),
        Err(TlsChainError::InvalidSignature)
    );

    assert_eq!(
        verify_certificate_chain(&[], &pki.trust_store, "server.example.com", NOW_UTC),
        Err(TlsChainError::EmptyChain)
    );
    let oversized: Vec<&[u8]> = vec![pki.leaf_der.as_slice(); MAX_CHAIN_LEN + 1];
    assert_eq!(
        verify_certificate_chain(&oversized, &pki.trust_store, "server.example.com", NOW_UTC),
        Err(TlsChainError::ChainTooLong {
            len: MAX_CHAIN_LEN + 1,
            max: MAX_CHAIN_LEN
        })
    );

    let mut indef = pki.leaf_der.clone();
    indef[1] = 0x80;
    assert!(matches!(
        X509Certificate::from_der(&indef),
        Err(TlsChainError::MalformedDer(_))
    ));
    assert!(matches!(
        X509Certificate::from_der(&pki.leaf_der[..pki.leaf_der.len() - 1]),
        Err(TlsChainError::MalformedDer(_))
    ));
    let mut trailing = pki.leaf_der.clone();
    trailing.push(0x00);
    assert!(matches!(
        X509Certificate::from_der(&trailing),
        Err(TlsChainError::MalformedDer(_))
    ));
    assert!(RsaPublicKey::from_be_bytes(&[0x01; 64], RSA_E).is_err());
    Ok(())
}

#[test]
fn tls_tcp_capability_taint_and_tampered_mac_rejections() -> TestRes {
    let pki = build_test_pki(X509SigAlg::RsaPssSha256)?;
    let addr = SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 4433);
    let denied = NetHost::new(PortCaps::deny_all());
    assert!(matches!(
        TlsTcpListener::bind(&denied, SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 0)),
        Err(TlsTcpError::Net(NetError::PermissionDenied { .. }))
    ));

    let base_cfg = TlsClientConfig {
        server_name: "server.example.com".to_owned(),
        server_name_taint: TlsTaintLabel::Clean,
        trust_store: pki.trust_store.clone(),
        now_utc: NOW_UTC,
        client_ephemeral_seed: [0x12u8; 32],
        connect_timeout: Some(Duration::from_secs(2)),
        read_timeout: Some(Duration::from_secs(2)),
        write_timeout: Some(Duration::from_secs(2)),
    };
    assert!(matches!(
        TlsTcpStream::connect(&denied, addr, &base_cfg),
        Err(TlsTcpError::Net(NetError::PermissionDenied { .. }))
    ));

    let ok_host = loopback_net_host();
    let tainted_cfg = TlsClientConfig {
        server_name_taint: TlsTaintLabel::Untrusted,
        ..base_cfg.clone()
    };
    assert_eq!(
        TlsTcpStream::connect(&ok_host, addr, &tainted_cfg).unwrap_err(),
        TlsTcpError::TaintViolation {
            field: "server_name",
            actual: TlsTaintLabel::Untrusted
        }
    );

    let mut tx = TlsRecordState::new([0x33u8; 32], [0x44u8; 12], [0x55u8; 32], [0x66u8; 12]);
    let mut rx = TlsRecordState::new([0x55u8; 32], [0x66u8; 12], [0x33u8; 32], [0x44u8; 12]);
    let frame = tx.seal_record(23, b"authenticated payload", 4)?;
    for flip_pos in [5usize, frame.len() - 1, frame.len() - 17] {
        let mut tampered = frame.clone();
        tampered[flip_pos] ^= 0x01;
        assert_eq!(rx.open_record(&tampered), Err(TlsTcpError::BadRecordMac));
    }
    assert_eq!(
        rx.open_record(&frame)?,
        (23, b"authenticated payload".to_vec())
    );
    assert_eq!(rx.open_record(&frame), Err(TlsTcpError::BadRecordMac));
    assert!(tx.seal_record(TLS_CT_HANDSHAKE, &[], 0).is_err());

    let listener = TlsTcpListener::bind(
        &ok_host,
        SocketAddr::new(IpAddr::V4(Ipv4Addr::LOCALHOST), 0),
    )?;
    let listen_addr = listener.local_addr()?;
    let srv_cfg = TlsServerConfig {
        cert_chain_der: vec![pki.leaf_der, pki.inter_der],
        leaf_private_key: pki.leaf_key,
        server_ephemeral_seed: [0x77u8; 32],
        read_timeout: Some(Duration::from_secs(3)),
        write_timeout: Some(Duration::from_secs(3)),
    };
    let srv_handle = thread::spawn(move || listener.accept_tls(&srv_cfg));
    let wrong_host_cfg = TlsClientConfig {
        server_name: "evil.example.com".to_owned(),
        ..base_cfg
    };
    assert!(matches!(
        TlsTcpStream::connect(&ok_host, listen_addr, &wrong_host_cfg),
        Err(TlsTcpError::Cert(TlsChainError::HostnameMismatch { .. }))
    ));
    assert!(srv_handle.join().map_err(|_| "join panic")?.is_err());
    Ok(())
}

#[test]
fn real_llvm_mlir_differential_oracle_legacy_and_dot_assign_parity() -> TestRes {
    let cases: &[(&str, SyntaxMode, &str, &str)] = &[
        (
            "r9_oracle_legacy_arith",
            SyntaxMode::Legacy,
            "compute(x: int, y: int) -> int { local s = x + y; local p = s * 3; p - y }\nmain() -> int = compute(10, 7) + compute(-15, 4);\n",
            "int:7",
        ),
        (
            "r9_oracle_dot_assign_arith",
            SyntaxMode::DotAssign,
            "compute(x: int, y: int) -> int { s = x + y; p = s * 3; p - y }\nmain() -> int = compute(10, 7) + compute(-15, 4);\n",
            "int:7",
        ),
        (
            "r9_oracle_dot_assign_loop",
            SyntaxMode::DotAssign,
            "sum_sq(n: int) -> int = loop i { initial .acc = 0; while i < n; acc' = acc + i * i; }.acc;\nmain() -> int = sum_sq(10);\n",
            "int:285",
        ),
        (
            "r9_oracle_legacy_float_neg_zero",
            SyntaxMode::Legacy,
            "main() -> f64 = -0.0;\n",
            "f64:0x8000000000000000",
        ),
        (
            "r9_oracle_legacy_float_nan",
            SyntaxMode::Legacy,
            "main() -> f64 = 0.0 / 0.0;\n",
            "f64:0x7ff8000000000000",
        ),
        (
            "r9_oracle_legacy_aggregates",
            SyntaxMode::Legacy,
            "main() -> (int, bool, [int]) = (42, true, [1, 2, 3]);\n",
            "tuple:(int:42,bool:true,array:[int:1,int:2,int:3])",
        ),
        (
            "r9_oracle_dot_assign_record",
            SyntaxMode::DotAssign,
            "make_pair(x: int) -> { a: int, b: bool } { .a = x * 2; .b = x > 5; }\nmain() -> int { r = make_pair(21); if r.b then r.a else 0 }\n",
            "int:42",
        ),
    ];

    for &(tag, mode, src, expected) in cases {
        let cfg = LlvmOracleConfig {
            syntax_mode: mode,
            ..LlvmOracleConfig::default()
        };
        let rep = verify_llvm_differential_and_self_proof(tag, src, &cfg)?;
        assert_eq!(
            [
                &rep.kernel_canonical,
                &rep.jit_pre_pe_canonical,
                &rep.jit_post_pe_canonical,
                &rep.cranelift_aot_canonical,
                &rep.mlir_llvm_canonical
            ],
            [expected; 5],
            "[{tag}]"
        );
        assert!(rep.cranelift_aot_size_bytes < 1_000_000 && rep.mlir_llvm_size_bytes < 1_000_000);
        assert!(rep.mlir_text_bytes > 0 && rep.max_check_executions <= 1);
        assert_eq!(
            (
                rep.trace_order_grade,
                rep.replay_grade,
                rep.verified_subjects
            ),
            (Grade::Proved, Grade::Proved, 3)
        );
        eprintln!(
            "[r9_tls_self_proofs_wire] {tag} ({mode:?}): 5-tier={} cranelift={} B mlir={} B",
            rep.mlir_llvm_canonical, rep.cranelift_aot_size_bytes, rep.mlir_llvm_size_bytes
        );
    }
    Ok(())
}

#[test]
fn self_proof_oracle_tamper_and_divergence_negative_controls() -> TestRes {
    let src = "main() -> int = 20 + 22;\n";
    let rep = verify_llvm_differential_and_self_proof(
        "r9_oracle_tamper_base",
        src,
        &LlvmOracleConfig::default(),
    )?;
    let unit = compile_source("r9_oracle_tamper_base.zed", src, CompileConfig::default())?;

    let mut mutated_zir = unit
        .residual()
        .ok_or("missing residual")?
        .residual_module
        .clone();
    let const_id = mutated_zir
        .consts
        .iter_enumerated()
        .find(|(_, c)| matches!(c, zed_zir::ConstVal::Int(v) if v.to_i64() == Some(42)))
        .or_else(|| {
            mutated_zir
                .consts
                .iter_enumerated()
                .find(|(_, c)| matches!(c, zed_zir::ConstVal::Int(_)))
        })
        .ok_or("missing int const")?
        .0;
    if let Some(zed_zir::ConstVal::Int(val)) = mutated_zir.consts.get_mut(const_id) {
        *val = val.add(&zed_num::Int::from(1));
    }
    let (mut_surface, _) =
        compile_and_run_mlir_module(&mutated_zir, &unit.interner, unit.atoms, false, true)?;
    let mut_canon =
        mlir_surface_to_canonical(&mut_surface, None, &unit.staged.typed.arena, &unit.interner)?;
    assert!(matches!(
        verify_tier_parity("mlir-llvm vs zed-kernel", &rep.kernel_canonical, &mut_canon),
        Err(LlvmOracleError::BackendDivergence { .. })
    ));

    let mut bad_alpha = rep.bundle.clone();
    let mut raw = *bad_alpha.module_alpha_hash.as_bytes();
    raw[0] ^= 0x01;
    bad_alpha.module_alpha_hash = zed_hash::Digest::from_bytes(raw);
    assert!(matches!(
        audit_self_proof_bundle(&unit, &bad_alpha, true),
        Err(LlvmOracleError::AlphaHashMismatch { .. })
    ));

    let mut bad_trace = rep.bundle.clone();
    let mut raw_cd = *bad_trace.trace_order_cert.cert_digest.as_bytes();
    raw_cd[0] ^= 0x80;
    bad_trace.trace_order_cert.cert_digest = zed_hash::Digest::from_bytes(raw_cd);
    assert!(matches!(
        audit_self_proof_bundle(&unit, &bad_trace, true),
        Err(LlvmOracleError::TraceOrderRejected(_))
    ));

    let mut bad_pin = rep.bundle.clone();
    bad_pin.proof_pin = format_proof_pin(zed_hash::Digest::ZERO, "r9_oracle_tamper_base")?;
    assert!(matches!(
        audit_self_proof_bundle(&unit, &bad_pin, true),
        Err(LlvmOracleError::ProofReplayRejected(_))
    ));

    let mut bad_wit = rep.bundle.clone();
    bad_wit.proof_artifact.witnesses[0].payload[0] ^= 0xff;
    assert!(matches!(
        audit_self_proof_bundle(&unit, &bad_wit, true),
        Err(LlvmOracleError::ProofReplayRejected(_))
    ));

    let mut bad_farkas = build_module_farkas_witness(10);
    assert_eq!(
        verify_farkas_witness(&bad_farkas)?,
        FarkasConclusion::EntailsGoal
    );
    bad_farkas.problem.premises[0].bound = zed_num::Int::from(22);
    assert!(matches!(
        verify_farkas_witness(&bad_farkas),
        Err(LlvmOracleError::FarkasRejected(_))
    ));

    let mut assumed_bundle = build_self_proof_bundle(&unit, "assumed_pkg")?;
    let subj = expr_digest(&assumed_bundle.goal_expr);
    let assume_term = ProofTerm::Assume {
        why: "unproved".to_owned(),
    };
    let pk_blk = WitnessBlock::new(WitnessKind::ProofKernel, encode_proof_term(&assume_term));
    let tr_blk = assumed_bundle
        .proof_artifact
        .witnesses
        .iter()
        .find(|w| w.kind == WitnessKind::TraceOrderCert)
        .cloned()
        .ok_or("missing trace block")?;
    let ln_blk = assumed_bundle
        .proof_artifact
        .witnesses
        .iter()
        .find(|w| w.kind == WitnessKind::LinearCert)
        .cloned()
        .ok_or("missing lin block")?;
    let lin_subj = zed_verify::linear_witness_digest(&assumed_bundle.linear_witness);
    assumed_bundle.proof_artifact = ZedProofArtifact::build(
        PROOF_KERNEL_VERSION,
        vec![
            (
                assumed_bundle.module_alpha_hash,
                ProofCacheKey::new(
                    assumed_bundle.module_alpha_hash,
                    PROOF_KERNEL_VERSION,
                    vec![],
                    vec![],
                ),
                tr_blk,
            ),
            (
                subj,
                ProofCacheKey::new(subj, PROOF_KERNEL_VERSION, vec![], vec![]),
                pk_blk,
            ),
            (
                lin_subj,
                ProofCacheKey::new(lin_subj, PROOF_KERNEL_VERSION, vec![], vec![]),
                ln_blk,
            ),
        ],
    )?;
    assumed_bundle.proof_pin = format_proof_pin(
        proof_artifact_digest(&assumed_bundle.proof_artifact),
        "assumed_pkg",
    )?;
    assert!(matches!(
        audit_self_proof_bundle(&unit, &assumed_bundle, true),
        Err(LlvmOracleError::ProofReplayRejected(_))
    ));
    Ok(())
}

#[test]
fn tls_and_oracle_boundary_corner_cases() -> TestRes {
    let pki = build_test_pki(X509SigAlg::RsaPssSha256)?;
    let chk = |c: &[&[u8]], h: &str| verify_certificate_chain(c, &pki.trust_store, h, NOW_UTC);
    let mut direct_s = leaf_spec(
        50,
        "Zed Test Root CA",
        "direct.example.com",
        pki.leaf_key.public_key(),
        &[],
        &[],
        X509SigAlg::RsaPkcs1Sha256,
    );
    direct_s.window = (20_280_229_120_000, 20_550_228_235_959);
    direct_s.bc = None;
    direct_s.ku = None;
    let direct = make_cert(direct_s, &pki.root_key)?;
    let vd = chk(&[&direct], "direct.example.com")?;
    assert_eq!(vd.verified_links, 1);
    assert!(
        pki.trust_store.contains_fingerprint(&vd.anchor_fingerprint)
            && pki.trust_store.len() == 1
            && !pki.trust_store.is_empty()
    );

    let v6_ip = [IpAddr::V6(Ipv6Addr::LOCALHOST)];
    let v6_leaf = make_cert(
        leaf_spec(
            51,
            "Zed Test Intermediate CA",
            "ignored.example.com",
            pki.leaf_key.public_key(),
            &[],
            &v6_ip,
            X509SigAlg::RsaPssSha256,
        ),
        &pki.inter_key,
    )?;
    let _ = chk(&[&v6_leaf, &pki.inter_der], "::1")?;
    assert!(matches!(
        chk(&[&v6_leaf, &pki.inter_der], "ignored.example.com"),
        Err(TlsChainError::HostnameMismatch { .. })
    ));

    assert_eq!(
        chk(
            &[&pki.leaf_der, &pki.inter_der, &pki.root_der, &pki.leaf_der],
            "server.example.com"
        ),
        Err(TlsChainError::TrailingCertificatesAfterRoot)
    );
    assert_eq!(
        chk(&[&pki.leaf_der, &pki.root_der], "server.example.com"),
        Err(TlsChainError::IssuerMismatch)
    );
    let mut no_ds_s = leaf_spec(
        52,
        "Zed Test Intermediate CA",
        "server.example.com",
        pki.leaf_key.public_key(),
        &["server.example.com"],
        &[],
        X509SigAlg::RsaPssSha256,
    );
    no_ds_s.bc = None;
    no_ds_s.ku = Some(0);
    let no_ds = make_cert(no_ds_s, &pki.inter_key)?;
    assert_eq!(
        chk(&[&no_ds, &pki.inter_der], "server.example.com"),
        Err(TlsChainError::MissingLeafDigitalSignature)
    );
    let mut bad_store = TrustStore::new();
    assert_eq!(
        bad_store.add_root_der(&pki.inter_der),
        Err(TlsChainError::IssuerMismatch)
    );

    assert_eq!(zed_rt::hmac_sha256(&[0xaa; 80], b"long key test").len(), 32);
    assert!(!zed_rt::hkdf_expand(
        &[1u8; 32],
        b"info",
        &mut vec![0u8; 256 * 32]
    ));
    assert!(!hkdf_expand_label(&[1u8; 32], b"", &[], &mut [0u8; 16]));
    assert!(zed_rt::chacha20_xor(&[0u8; 32], u32::MAX, &[0u8; 12], &[0u8; 128]).is_none());

    let mut rec = TlsRecordState::new([1u8; 32], [2u8; 12], [1u8; 32], [2u8; 12]);
    assert_eq!(
        rec.seal_record(99, b"x", 0),
        Err(TlsTcpError::InvalidRecord("unsupported inner content type"))
    );
    assert_eq!(
        rec.seal_record(23, &vec![0u8; 16_385], 0),
        Err(TlsTcpError::RecordOverflow)
    );
    assert!(matches!(
        rec.open_record(&[23, 3, 3]),
        Err(TlsTcpError::InvalidRecord(_))
    ));
    assert!(matches!(
        rec.open_record(&[22, 3, 3, 0, 17]),
        Err(TlsTcpError::InvalidRecord(_))
    ));
    assert!(matches!(
        rec.open_record(&[23, 3, 2, 0, 17]),
        Err(TlsTcpError::InvalidRecord(_))
    ));
    assert_eq!(
        rec.open_record(&[23, 3, 3, 0x41, 0x01]),
        Err(TlsTcpError::RecordOverflow)
    );
    assert_eq!(
        rec.open_record(&[
            23, 3, 3, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0
        ]),
        Err(TlsTcpError::BadRecordMac)
    );

    let arena = TypeArena::new();
    let mut interner = Interner::new();
    let (sa, sb, sok) = (
        interner.intern("a"),
        interner.intern("b"),
        interner.intern("ok"),
    );
    assert_eq!(
        mlir_surface_to_canonical("()", None, &arena, &interner)?,
        "unit"
    );
    assert_eq!(
        mlir_surface_to_canonical("#ok", None, &arena, &interner)?,
        format!("atom:{}", sok.0)
    );
    assert_eq!(
        mlir_surface_to_canonical("{b: false, a: 9}", None, &arena, &interner)?,
        format!("record:{{{}={},{}={}}}", sa.0, "int:9", sb.0, "bool:false")
    );
    assert_eq!(
        mlir_surface_to_canonical("[]", None, &arena, &interner)?,
        "array:[]"
    );
    assert_eq!(
        mlir_surface_to_canonical("inf", None, &arena, &interner)?,
        "f64:0x7ff0000000000000"
    );
    assert_eq!(
        mlir_surface_to_canonical("-inf", None, &arena, &interner)?,
        "f64:0xfff0000000000000"
    );
    let deep = format!("{}1{}", "[".repeat(135), "]".repeat(135));
    for bad in ["(1, 2", "#missingAtom", "not_a_number", deep.as_str()] {
        assert!(mlir_surface_to_canonical(bad, None, &arena, &interner).is_err());
    }

    let nan_cfg = LlvmOracleConfig {
        debug_nan_origin: true,
        ..LlvmOracleConfig::default()
    };
    let nan_rep = verify_llvm_differential_and_self_proof(
        "r9_oracle_nan_debug",
        "main() -> f64 = 0.0 / 0.0;\n",
        &nan_cfg,
    )?;
    assert_eq!(nan_rep.mlir_llvm_canonical, "f64:0x7ff8000000000000");
    assert!(
        verify_llvm_differential_and_self_proof(
            "r9_oracle_bad_src",
            "main() -> int = missing_sym;\n",
            &nan_cfg
        )
        .is_err()
    );
    Ok(())
}
