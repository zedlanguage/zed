use crate::tls_chain::builder::{X509BuildParams, build_signed_x509_v3_der_with_eku};
use crate::tls_chain::der::{der_bit_string, der_bool, der_seq, der_tag, der_tlv, read_der_elem};
use crate::tls_chain::ext::{
    OID_ANY_EXT_KEY_USAGE, OID_KP_CLIENT_AUTH, OID_KP_SERVER_AUTH, parse_sig_algorithm,
    parse_v3_extensions,
};
use crate::tls_chain::parse::parse_x509_der;
use crate::tls_chain::sig::{
    OID_MGF1, OID_RSA_ENCRYPTION, OID_RSA_PKCS1_SHA256, OID_RSA_PSS, RsaPrivateKey, RsaPublicKey,
    X509SigAlg,
};
use crate::tls_chain::{
    BasicConstraints, ExtKeyUsage, KeyUsage, TlsChainError, TrustStore, verify_certificate_chain,
};

const TEST_RSA_E: &[u8] = &[0x01, 0x00, 0x01];
const TEST_RSA_N_HEX: &str = concat!(
    "96711d0e65ccdbc9d447942689efde19deeb8dc535bf713ef64a86a08be9b703",
    "de4f0f117bd76a287d5beba231b44abd9fb93a665a72135401ae0260f59971ff",
    "3547fc5c60835269a7bfd648337c0619e6748213c0671f033bc7d550497ffdef",
    "840cb979ce1f684651c8c30f03c22589b3ca93b33bcdc3bb95f1c0446dba5196",
    "88d73f6c65d837ee8e9f5540ab8f48a6234c80f492ac393577c7deb1e067d756",
    "ad1f9bef1abbff5c5616e3d096cc9c00c400eb4b833a11019979a847414a9e7e",
    "977824e0bda44869e8e97733d0f40e825a92d18e1085c079db58f7c6258d044d",
    "af12532892c2e80a1f8db341ee7ded6e38a69d2cb08b6804c1f29d0e6a7f0613",
);
const TEST_RSA_D_HEX: &str = concat!(
    "11e5f134064e8213980ad00869bebce8cd09af3b3832c7915b11f0c46700ee42",
    "2a8fb3563c2a9bb9a778692749cc8e5bd305e179cde6e67fc71761b71161291b",
    "d8c5f0b338d446d8c51960b004580c0dc6ca33b38fdf74e41897a4bc419255ae",
    "ca420d4afd87e50b00ade6ef015e76c2d43e14a66d4604b46b99706b73b68800",
    "371966eab6e41930f31de38056bc1ef21f40771fbe0dc259fa92487b6e8f232d",
    "73a3d39a087c3e603c1b27f6c3c0e41f3e3d96a75692238c2b735c05130d5e65",
    "af0412f7ebdf363ae708feaf8133b54b6f9f9e296c7481a5bb3e83095c2fa5c9",
    "62abe70157b674f7af9f6442e5a270cc7e1694f0ee0301e7da7866bc18cf5201",
);

fn decode_hex(s: &str) -> Vec<u8> {
    s.as_bytes()
        .as_chunks::<2>()
        .0
        .iter()
        .map(|p| u8::from_str_radix(std::str::from_utf8(p).expect("utf8"), 16).expect("hex"))
        .collect()
}

#[test]
fn tls_chain_parse_and_ext_truncated_element_coverage() {
    let mut n = vec![0u8; 256];
    n[0] = 0x80;
    n[255] = 0x01;
    let pk = RsaPublicKey::from_be_bytes(&n, &[0x01, 0x00, 0x01]).expect("pk");
    let pkcs1_alg = der_seq(&[
        &der_tlv(der_tag::OID, OID_RSA_PKCS1_SHA256),
        &der_tlv(der_tag::NULL, &[]),
    ]);
    let sig_bits = der_tlv(der_tag::BIT_STRING, &[0x00, 0xaa, 0xbb]);
    let dn_ok = der_seq(&[&der_tlv(
        der_tag::SET,
        &der_seq(&[
            &der_tlv(der_tag::OID, &[85, 4, 3]),
            &der_tlv(der_tag::UTF8_STRING, b"cn"),
        ]),
    )]);
    let val_ok = der_seq(&[
        &der_tlv(der_tag::UTC_TIME, b"250101000000Z"),
        &der_tlv(der_tag::UTC_TIME, b"350101000000Z"),
    ]);
    let rsa_alg = der_seq(&[
        &der_tlv(der_tag::OID, OID_RSA_ENCRYPTION),
        &der_tlv(der_tag::NULL, &[]),
    ]);
    let spki_ok = der_seq(&[&rsa_alg, &der_bit_string(&pk.to_der())]);
    let tbs_v1 = der_seq(&[
        &der_tlv(der_tag::INTEGER, &[1]),
        &pkcs1_alg,
        &dn_ok,
        &val_ok,
        &dn_ok,
        &spki_ok,
    ]);

    let ec_alg = der_seq(&[&der_tlv(der_tag::OID, &[42, 134, 72, 206, 61, 4, 3, 2])]);
    assert!(parse_x509_der(&der_seq(&[&tbs_v1, &ec_alg, &sig_bits])).is_err());
    assert!(
        parse_x509_der(&der_seq(&[
            &tbs_v1,
            &pkcs1_alg,
            &der_tlv(der_tag::BIT_STRING, &[0x03, 0xaa]),
        ]))
        .is_err()
    );
    let tbs_ser0 = der_seq(&[
        &der_tlv(der_tag::INTEGER, &[0]),
        &pkcs1_alg,
        &dn_ok,
        &val_ok,
        &dn_ok,
        &spki_ok,
    ]);
    assert!(parse_x509_der(&der_seq(&[&tbs_ser0, &pkcs1_alg, &sig_bits])).is_err());
    let tbs_bad_subj = der_seq(&[
        &der_tlv(der_tag::INTEGER, &[1]),
        &pkcs1_alg,
        &dn_ok,
        &val_ok,
        &der_tlv(der_tag::NULL, &[]),
        &spki_ok,
    ]);
    assert!(parse_x509_der(&der_seq(&[&tbs_bad_subj, &pkcs1_alg, &sig_bits])).is_err());
    let val_bad_nb = der_seq(&[
        &der_tlv(der_tag::UTC_TIME, b"bad"),
        &der_tlv(der_tag::UTC_TIME, b"350101000000Z"),
    ]);
    let val_bad_na = der_seq(&[
        &der_tlv(der_tag::UTC_TIME, b"250101000000Z"),
        &der_tlv(der_tag::UTC_TIME, b"bad"),
    ]);
    for bv in [val_bad_nb, val_bad_na] {
        let tbs = der_seq(&[
            &der_tlv(der_tag::INTEGER, &[1]),
            &pkcs1_alg,
            &dn_ok,
            &bv,
            &dn_ok,
            &spki_ok,
        ]);
        assert!(parse_x509_der(&der_seq(&[&tbs, &pkcs1_alg, &sig_bits])).is_err());
    }
    let dn_org = der_seq(&[&der_tlv(
        der_tag::SET,
        &der_seq(&[
            &der_tlv(der_tag::OID, &[85, 4, 10]),
            &der_tlv(der_tag::UTF8_STRING, b"Acme"),
        ]),
    )]);
    let tbs_org = der_seq(&[
        &der_tlv(der_tag::INTEGER, &[1]),
        &pkcs1_alg,
        &dn_org,
        &val_ok,
        &dn_org,
        &spki_ok,
    ]);
    assert!(parse_x509_der(&der_seq(&[&tbs_org, &pkcs1_alg, &sig_bits])).is_ok());

    for bad_alg2 in [
        der_seq(&[]),
        der_seq(&[
            &der_tlv(der_tag::OID, OID_RSA_PSS),
            &der_seq(&[&der_tlv(0xa0, &[])]),
        ]),
        der_seq(&[
            &der_tlv(der_tag::OID, OID_RSA_PSS),
            &der_seq(&[&der_tlv(0xa0, &der_seq(&[]))]),
        ]),
        der_seq(&[
            &der_tlv(der_tag::OID, OID_RSA_PSS),
            &der_seq(&[&der_tlv(0xa1, &[])]),
        ]),
        der_seq(&[
            &der_tlv(der_tag::OID, OID_RSA_PSS),
            &der_seq(&[&der_tlv(
                0xa1,
                &der_seq(&[&der_tlv(der_tag::OID, OID_MGF1)]),
            )]),
        ]),
        der_seq(&[
            &der_tlv(der_tag::OID, OID_RSA_PSS),
            &der_seq(&[&der_tlv(
                0xa1,
                &der_seq(&[
                    &der_tlv(der_tag::OID, OID_MGF1),
                    &der_tlv(der_tag::NULL, &[]),
                ]),
            )]),
        ]),
        der_seq(&[
            &der_tlv(der_tag::OID, OID_RSA_PSS),
            &der_seq(&[&der_tlv(0xa2, &[])]),
        ]),
        der_seq(&[
            &der_tlv(der_tag::OID, OID_RSA_PSS),
            &der_seq(&[&der_tlv(0xa3, &[])]),
        ]),
    ] {
        let el = read_der_elem(&bad_alg2, 0, bad_alg2.len()).expect("alg2");
        assert!(parse_sig_algorithm(&bad_alg2, el).is_err());
    }
    let empty_wrap = der_tlv(der_tag::CTX_CONSTRUCTED_3, &[]);
    assert!(
        parse_v3_extensions(
            &empty_wrap,
            read_der_elem(&empty_wrap, 0, empty_wrap.len()).expect("ew"),
        )
        .is_err()
    );
    let wrap_ext = |item: Vec<u8>| der_tlv(der_tag::CTX_CONSTRUCTED_3, &der_seq(&[&item]));
    for bad_ext2 in [
        der_seq(&[]),
        der_seq(&[&der_tlv(der_tag::OID, &[85, 29, 19])]),
        der_seq(&[&der_tlv(der_tag::OID, &[85, 29, 19]), &der_bool(true)]),
        der_seq(&[
            &der_tlv(der_tag::OID, &[85, 29, 19]),
            &der_tlv(der_tag::OCTET_STRING, &[]),
        ]),
    ] {
        let w = wrap_ext(bad_ext2);
        let el = read_der_elem(&w, 0, w.len()).expect("be2");
        assert!(parse_v3_extensions(&w, el).is_err());
    }
}

#[test]
fn tls_chain_extended_key_usage_positive_and_negative_validation() {
    let wrap_eku = |inner: &[u8]| {
        let ext = der_seq(&[
            &der_tlv(der_tag::OID, &[85, 29, 37]),
            &der_tlv(der_tag::OCTET_STRING, inner),
        ]);
        der_tlv(der_tag::CTX_CONSTRUCTED_3, &der_seq(&[&ext]))
    };
    let mut seq_with_trailing = der_seq(&[&der_tlv(der_tag::OID, OID_KP_SERVER_AUTH)]);
    seq_with_trailing.extend_from_slice(&[0x05, 0x00]);
    for bad_eku in [
        Vec::new(),
        der_tlv(der_tag::NULL, &[]),
        der_seq(&[]),
        seq_with_trailing,
        vec![0x30, 0x02, 0x06],
        der_seq(&[&der_tlv(der_tag::NULL, &[])]),
        der_seq(&[&[0x06u8, 0x01, 0x80][..]]),
    ] {
        let w = wrap_eku(&bad_eku);
        let el = read_der_elem(&w, 0, w.len()).expect("eku wrap");
        assert!(matches!(
            parse_v3_extensions(&w, el),
            Err(TlsChainError::MalformedDer(_))
        ));
    }

    let n = decode_hex(TEST_RSA_N_HEX);
    let d = decode_hex(TEST_RSA_D_HEX);
    let pk = RsaPublicKey::from_be_bytes(&n, TEST_RSA_E).expect("pk");
    let sk = RsaPrivateKey::from_be_bytes(&n, TEST_RSA_E, &d).expect("sk");
    let now = 20_300_101_000_000;
    let mk_params = |serial: u64,
                     issuer_cn: &'static str,
                     subject_cn: &'static str,
                     bc: Option<BasicConstraints>,
                     ku: u8,
                     dns_sans: &'static [&'static str]| X509BuildParams {
        serial,
        issuer_cn,
        subject_cn,
        not_before_utc: 20_250_101_000_000,
        not_after_utc: 20_400_101_000_000,
        subject_public_key: &pk,
        basic_constraints: bc,
        key_usage: Some(KeyUsage::from_raw_bits(ku)),
        dns_sans,
        ip_sans: &[],
        sig_alg: X509SigAlg::RsaPkcs1Sha256,
        pss_salt: [0x33; 32],
    };

    assert!(
        build_signed_x509_v3_der_with_eku(&mk_params(0, "R", "R", None, 0x80, &[]), None, &sk)
            .is_err()
    );

    let ca_bc = Some(BasicConstraints {
        is_ca: true,
        path_len_constraint: Some(2),
    });
    let root_der = build_signed_x509_v3_der_with_eku(
        &mk_params(1, "Root CA", "Root CA", ca_bc, 0x84, &[]),
        None,
        &sk,
    )
    .expect("root");
    let mut store = TrustStore::new();
    store.add_root_der(&root_der).expect("pin root");

    let bad_root = build_signed_x509_v3_der_with_eku(
        &mk_params(2, "Bad Root", "Bad Root", ca_bc, 0x84, &[]),
        Some((false, &[OID_KP_CLIENT_AUTH])),
        &sk,
    )
    .expect("bad root");
    assert_eq!(
        store.add_root_der(&bad_root),
        Err(TlsChainError::InvalidExtendedKeyUsage)
    );

    let leaf_params = mk_params(
        10,
        "Root CA",
        "api.example.com",
        None,
        0x80,
        &["api.example.com"],
    );
    let leaf_srv =
        build_signed_x509_v3_der_with_eku(&leaf_params, Some((false, &[OID_KP_SERVER_AUTH])), &sk)
            .expect("leaf srv");
    let ok1 =
        verify_certificate_chain(&[&leaf_srv], &store, "api.example.com", now).expect("srv ok");
    assert_eq!(
        ok1.leaf.ext_key_usage,
        Some(ExtKeyUsage {
            critical: false,
            server_auth: true,
            client_auth: false,
            any_extended_key_usage: false,
        })
    );

    let code_sign_oid: &[u8] = &[43, 6, 1, 5, 5, 7, 3, 3];
    let leaf_multi = build_signed_x509_v3_der_with_eku(
        &leaf_params,
        Some((
            true,
            &[OID_KP_CLIENT_AUTH, OID_KP_SERVER_AUTH, code_sign_oid],
        )),
        &sk,
    )
    .expect("leaf multi");
    let ok2 =
        verify_certificate_chain(&[&leaf_multi], &store, "api.example.com", now).expect("multi ok");
    assert_eq!(
        ok2.leaf.ext_key_usage,
        Some(ExtKeyUsage {
            critical: true,
            server_auth: true,
            client_auth: true,
            any_extended_key_usage: false,
        })
    );

    for bad_leaf_eku in [
        (false, &[OID_KP_CLIENT_AUTH][..]),
        (true, &[OID_KP_CLIENT_AUTH][..]),
        (false, &[OID_ANY_EXT_KEY_USAGE][..]),
        (false, &[code_sign_oid][..]),
    ] {
        let bad_leaf =
            build_signed_x509_v3_der_with_eku(&leaf_params, Some(bad_leaf_eku), &sk).expect("bl");
        assert_eq!(
            verify_certificate_chain(&[&bad_leaf], &store, "api.example.com", now),
            Err(TlsChainError::InvalidExtendedKeyUsage)
        );
    }

    let inter_params = mk_params(20, "Root CA", "Inter CA", ca_bc, 0x84, &[]);
    let sub_leaf = build_signed_x509_v3_der_with_eku(
        &mk_params(
            21,
            "Inter CA",
            "api.example.com",
            None,
            0x80,
            &["api.example.com"],
        ),
        Some((false, &[OID_KP_SERVER_AUTH])),
        &sk,
    )
    .expect("sub leaf");
    for ok_inter_eku in [
        (false, &[OID_KP_SERVER_AUTH][..]),
        (false, &[OID_ANY_EXT_KEY_USAGE][..]),
    ] {
        let inter = build_signed_x509_v3_der_with_eku(&inter_params, Some(ok_inter_eku), &sk)
            .expect("ok inter");
        assert!(
            verify_certificate_chain(&[&sub_leaf, &inter], &store, "api.example.com", now).is_ok()
        );
    }
    for bad_inter_eku in [
        (false, &[OID_KP_CLIENT_AUTH][..]),
        (true, &[OID_ANY_EXT_KEY_USAGE][..]),
    ] {
        let inter = build_signed_x509_v3_der_with_eku(&inter_params, Some(bad_inter_eku), &sk)
            .expect("bad inter");
        assert_eq!(
            verify_certificate_chain(&[&sub_leaf, &inter], &store, "api.example.com", now),
            Err(TlsChainError::InvalidExtendedKeyUsage)
        );
    }
}
