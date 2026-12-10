use super::*;
use crate::tls_chain::builder::{X509BuildParams, build_signed_x509_v3_der};
use crate::tls_chain::der::{
    der_bit_string, der_seq, der_tag, der_tlv, read_der_elem, validate_oid_content,
};
use crate::tls_chain::ext::parse_sig_algorithm;
use crate::tls_chain::hostname::{is_valid_dns_hostname, match_dns_pattern, verify_cert_hostname};
use crate::tls_chain::parse::parse_x509_der;
use crate::tls_chain::sig::{
    OID_MGF1, OID_RSA_ENCRYPTION, OID_RSA_PKCS1_SHA256, OID_RSA_PSS, OID_SHA256, RsaPrivateKey,
    RsaPublicKey, X509SigAlg, ct_eq_bytes,
};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};

const RSA_E: &[u8] = &[0x01, 0x00, 0x01];
const ROOT_N_HEX: &str = "96711d0e65ccdbc9d447942689efde19deeb8dc535bf713ef64a86a08be9b703de4f0f117bd76a287d5beba231b44abd9fb93a665a72135401ae0260f59971ff3547fc5c60835269a7bfd648337c0619e6748213c0671f033bc7d550497ffdef840cb979ce1f684651c8c30f03c22589b3ca93b33bcdc3bb95f1c0446dba519688d73f6c65d837ee8e9f5540ab8f48a6234c80f492ac393577c7deb1e067d756ad1f9bef1abbff5c5616e3d096cc9c00c400eb4b833a11019979a847414a9e7e977824e0bda44869e8e97733d0f40e825a92d18e1085c079db58f7c6258d044daf12532892c2e80a1f8db341ee7ded6e38a69d2cb08b6804c1f29d0e6a7f0613";
const ROOT_D_HEX: &str = "11e5f134064e8213980ad00869bebce8cd09af3b3832c7915b11f0c46700ee422a8fb3563c2a9bb9a778692749cc8e5bd305e179cde6e67fc71761b71161291bd8c5f0b338d446d8c51960b004580c0dc6ca33b38fdf74e41897a4bc419255aeca420d4afd87e50b00ade6ef015e76c2d43e14a66d4604b46b99706b73b68800371966eab6e41930f31de38056bc1ef21f40771fbe0dc259fa92487b6e8f232d73a3d39a087c3e603c1b27f6c3c0e41f3e3d96a75692238c2b735c05130d5e65af0412f7ebdf363ae708feaf8133b54b6f9f9e296c7481a5bb3e83095c2fa5c962abe70157b674f7af9f6442e5a270cc7e1694f0ee0301e7da7866bc18cf5201";

fn unhex(s: &str) -> Vec<u8> {
    s.as_bytes()
        .as_chunks::<2>()
        .0
        .iter()
        .map(|p| u8::from_str_radix(std::str::from_utf8(p).expect("utf8"), 16).expect("hex"))
        .collect()
}

fn test_rsa_pair() -> (RsaPublicKey, RsaPrivateKey) {
    let n = unhex(ROOT_N_HEX);
    let d = unhex(ROOT_D_HEX);
    let pk = RsaPublicKey::from_be_bytes(&n, RSA_E).expect("pk");
    let sk = RsaPrivateKey::from_be_bytes(&n, RSA_E, &d).expect("sk");
    (pk, sk)
}

#[test]
fn tls_chain_der_ext_parse_sig_hostname_and_abi_coverage() {
    let (pk, sk) = test_rsa_pair();

    // 1. Build both PKCS1 and PSS certs, then truncate at every byte offset to hit all DER/parse/ext EOFs.
    let cert_pkcs1 = build_signed_x509_v3_der(
        &X509BuildParams {
            serial: 1,
            issuer_cn: "Root CA",
            subject_cn: "Root CA",
            not_before_utc: 20_250_101_000_000,
            not_after_utc: 20_400_101_000_000,
            subject_public_key: &pk,
            basic_constraints: Some(BasicConstraints {
                is_ca: true,
                path_len_constraint: Some(1),
            }),
            key_usage: Some(KeyUsage::from_raw_bits(0x84)),
            dns_sans: &["api.example.com", "*.sub.example.com"],
            ip_sans: &[
                IpAddr::V4(Ipv4Addr::LOCALHOST),
                IpAddr::V6(Ipv6Addr::LOCALHOST),
            ],
            sig_alg: X509SigAlg::RsaPkcs1Sha256,
            pss_salt: [0x11; 32],
        },
        &sk,
    )
    .expect("pkcs1 cert");

    let cert_pss = build_signed_x509_v3_der(
        &X509BuildParams {
            serial: 2,
            issuer_cn: "Root CA",
            subject_cn: "pss.example.com",
            not_before_utc: 20_250_101_000_000,
            not_after_utc: 20_400_101_000_000,
            subject_public_key: &pk,
            basic_constraints: Some(BasicConstraints {
                is_ca: false,
                path_len_constraint: None,
            }),
            key_usage: Some(KeyUsage::from_raw_bits(0x80)),
            dns_sans: &["pss.example.com"],
            ip_sans: &[],
            sig_alg: X509SigAlg::RsaPssSha256,
            pss_salt: [0x22; 32],
        },
        &sk,
    )
    .expect("pss cert");

    for der in [&cert_pkcs1, &cert_pss] {
        assert!(parse_x509_der(der).is_ok());
        for cut in 0..der.len() {
            assert!(parse_x509_der(&der[..cut]).is_err());
        }
        let mut with_tail = der.clone();
        with_tail.push(0x00);
        assert!(parse_x509_der(&with_tail).is_err());
    }

    // 2. Malformed DER elements (tag, 1-byte/2-byte non-minimal/truncated length, indefinite, OID).
    for bad in [
        &[0x00, 0x00][..],
        &[0x1f, 0x00][..],
        &[0x30, 0x81][..],
        &[0x30, 0x81, 0x05, 0, 0, 0, 0, 0][..],
        &[0x30, 0x82, 0x01][..],
        &[0x30, 0x82, 0x00, 0x7f][..],
        &[0x30, 0x80, 0x00][..],
        &[0x30, 0x10, 0x00][..],
    ] {
        assert!(read_der_elem(bad, 0, bad.len()).is_err());
    }
    assert!(validate_oid_content(&[]).is_err());
    assert!(validate_oid_content(&[0x81]).is_err());
    assert!(validate_oid_content(&[0x80, 0x01]).is_err());

    // Primitive canonical DER rejections via parse_x509_der / read_der_elem.
    assert!(parse_x509_der(&der_tlv(der_tag::OCTET_STRING, b"not-seq")).is_err());

    // 3. AlgorithmIdentifier parser edge cases (non-SEQ, non-OID, PKCS1 bad param, PSS missing/trailing/bad params, unknown OID).
    let non_seq = der_tlv(der_tag::NULL, &[]);
    let el = read_der_elem(&non_seq, 0, non_seq.len()).expect("el");
    assert!(parse_sig_algorithm(&non_seq, el).is_err());

    let no_oid = der_seq(&[&der_tlv(der_tag::NULL, &[])]);
    let el = read_der_elem(&no_oid, 0, no_oid.len()).expect("el");
    assert!(parse_sig_algorithm(&no_oid, el).is_err());

    let pkcs1_bad_param = der_seq(&[
        &der_tlv(der_tag::OID, OID_RSA_PKCS1_SHA256),
        &der_tlv(der_tag::OCTET_STRING, b"x"),
    ]);
    let el = read_der_elem(&pkcs1_bad_param, 0, pkcs1_bad_param.len()).expect("el");
    assert!(parse_sig_algorithm(&pkcs1_bad_param, el).is_err());

    let pss_no_params = der_seq(&[&der_tlv(der_tag::OID, OID_RSA_PSS)]);
    let el = read_der_elem(&pss_no_params, 0, pss_no_params.len()).expect("el");
    assert!(parse_sig_algorithm(&pss_no_params, el).is_err());

    let pss_trailing = der_seq(&[
        &der_tlv(der_tag::OID, OID_RSA_PSS),
        &der_seq(&[]),
        &der_tlv(der_tag::NULL, &[]),
    ]);
    let el = read_der_elem(&pss_trailing, 0, pss_trailing.len()).expect("el");
    assert!(parse_sig_algorithm(&pss_trailing, el).is_err());

    let pss_non_seq = der_seq(&[
        &der_tlv(der_tag::OID, OID_RSA_PSS),
        &der_tlv(der_tag::NULL, &[]),
    ]);
    let el = read_der_elem(&pss_non_seq, 0, pss_non_seq.len()).expect("el");
    assert!(parse_sig_algorithm(&pss_non_seq, el).is_err());

    let pss_bad_hash = der_seq(&[
        &der_tlv(der_tag::OID, OID_RSA_PSS),
        &der_seq(&[
            &der_tlv(0xa0, &der_seq(&[&der_tlv(der_tag::OID, OID_MGF1)])),
            &der_tlv(0xa1, &der_seq(&[&der_tlv(der_tag::OID, OID_SHA256)])),
        ]),
    ]);
    let el = read_der_elem(&pss_bad_hash, 0, pss_bad_hash.len()).expect("el");
    assert!(parse_sig_algorithm(&pss_bad_hash, el).is_err());

    let unknown_oid = der_seq(&[&der_tlv(der_tag::OID, &[85, 4, 3])]);
    let el = read_der_elem(&unknown_oid, 0, unknown_oid.len()).expect("el");
    assert!(parse_sig_algorithm(&unknown_oid, el).is_err());

    // 4. RsaPublicKey / ct_eq_bytes edge cases.
    assert!(!ct_eq_bytes(b"a", b"ab"));
    assert!(RsaPublicKey::from_be_bytes(&[0u8; 4], RSA_E).is_err());
    assert!(RsaPublicKey::from_der(b"bad").is_err());
    let mut bad_pk = pk.to_der();
    bad_pk.push(0);
    assert!(RsaPublicKey::from_der(&bad_pk).is_err());

    // 5. Hostname RFC 6125 edge cases.
    let long_label = "a".repeat(64);
    assert!(!is_valid_dns_hostname(&long_label));
    assert!(!is_valid_dns_hostname("-bad.example.com"));
    assert!(!is_valid_dns_hostname("bad-.example.com"));
    assert!(!is_valid_dns_hostname("127.0.0.1"));
    assert!(!match_dns_pattern("", "a.example.com"));
    assert!(!match_dns_pattern("*.example.com", "localhost"));
    assert!(!match_dns_pattern("*.com", "a.com"));
    assert!(!match_dns_pattern("*.*.example.com", "a.b.example.com"));
    assert!(!match_dns_pattern("f*.example.com", "foo.example.com"));
    assert!(verify_cert_hostname(&[], &[], Some("a.example.com"), "").is_err());
    assert!(verify_cert_hostname(&[], &[], Some("a.example.com"), "bad host").is_err());
    assert!(verify_cert_hostname(&[], &[], Some("a.example.com"), "a.example.com").is_ok());
    assert!(verify_cert_hostname(&[], &[], Some("a.example.com"), "b.example.com").is_err());
    assert!(
        verify_cert_hostname(&[], &[IpAddr::V4(Ipv4Addr::LOCALHOST)], None, "127.0.0.1").is_ok()
    );
    assert!(
        verify_cert_hostname(&[], &[IpAddr::V4(Ipv4Addr::LOCALHOST)], None, "127.0.0.2").is_err()
    );
    assert!(verify_cert_hostname(&[], &[], None, "a.example.com").is_err());
    assert!(
        verify_cert_hostname(
            &["other.example.com".to_owned()],
            &[],
            Some("a.example.com"),
            "a.example.com"
        )
        .is_err()
    );

    // 6. DER primitive, serial, bitstring, and time edge rejections (der.rs -> >=96%).
    use crate::tls_chain::der::{
        decode_aligned_bit_string, parse_der_time, parse_positive_serial, validate_der_tree,
    };
    for bad_tree in [
        der_tlv(der_tag::BOOLEAN, &[0x01]),
        der_tlv(der_tag::INTEGER, &[]),
        der_tlv(der_tag::INTEGER, &[0x00, 0x01]),
        der_tlv(der_tag::INTEGER, &[0xff, 0x80]),
        der_tlv(der_tag::BIT_STRING, &[]),
        der_tlv(der_tag::BIT_STRING, &[8, 0x00]),
        der_tlv(der_tag::BIT_STRING, &[1]),
        der_tlv(der_tag::BIT_STRING, &[1, 0x01]),
        der_tlv(der_tag::NULL, &[0x00]),
        der_tlv(0x10, &[]),
        der_tlv(0x24, &[]), // forbidden constructed OCTET STRING
    ] {
        assert!(validate_der_tree(&bad_tree).is_err());
    }
    let bad_ser_tag = der_tlv(der_tag::NULL, &[]);
    assert!(
        parse_positive_serial(
            &bad_ser_tag,
            read_der_elem(&bad_ser_tag, 0, bad_ser_tag.len()).expect("e")
        )
        .is_err()
    );
    let zero_ser = der_tlv(der_tag::INTEGER, &[0]);
    assert!(
        parse_positive_serial(
            &zero_ser,
            read_der_elem(&zero_ser, 0, zero_ser.len()).expect("e")
        )
        .is_err()
    );
    let neg_ser = der_tlv(der_tag::INTEGER, &[0x80]);
    assert!(
        parse_positive_serial(
            &neg_ser,
            read_der_elem(&neg_ser, 0, neg_ser.len()).expect("e")
        )
        .is_err()
    );
    let bad_bs_tag = der_tlv(der_tag::NULL, &[]);
    assert!(
        decode_aligned_bit_string(
            &bad_bs_tag,
            read_der_elem(&bad_bs_tag, 0, bad_bs_tag.len()).expect("e")
        )
        .is_err()
    );
    let unaligned_bs = der_tlv(der_tag::BIT_STRING, &[1, 0x80]);
    assert!(
        decode_aligned_bit_string(
            &unaligned_bs,
            read_der_elem(&unaligned_bs, 0, unaligned_bs.len()).expect("e")
        )
        .is_err()
    );
    let utc_1999 = der_tlv(der_tag::UTC_TIME, b"991231235959Z");
    assert_eq!(
        parse_der_time(
            &utc_1999,
            read_der_elem(&utc_1999, 0, utc_1999.len()).expect("e")
        )
        .expect("1999"),
        19991231235959
    );
    let gen_2025 = der_tlv(der_tag::GENERALIZED_TIME, b"20250228235959Z");
    assert_eq!(
        parse_der_time(
            &gen_2025,
            read_der_elem(&gen_2025, 0, gen_2025.len()).expect("e")
        )
        .expect("2025"),
        20250228235959
    );
    let gen_2024 = der_tlv(der_tag::GENERALIZED_TIME, b"20240229235959Z");
    assert_eq!(
        parse_der_time(
            &gen_2024,
            read_der_elem(&gen_2024, 0, gen_2024.len()).expect("e")
        )
        .expect("2024"),
        20240229235959
    );
    for bad_t in [
        der_tlv(der_tag::NULL, &[]),
        der_tlv(der_tag::UTC_TIME, b"250101000000X"),
        der_tlv(der_tag::UTC_TIME, b"25ab01000000Z"),
        der_tlv(der_tag::UTC_TIME, b"250229000000Z"),
        der_tlv(der_tag::UTC_TIME, b"251301000000Z"),
    ] {
        assert!(parse_der_time(&bad_t, read_der_elem(&bad_t, 0, bad_t.len()).expect("e")).is_err());
    }

    // 7. RSA-PSS parameter edge cases & v3 extension error branches (ext.rs -> >=95%).
    use crate::tls_chain::ext::parse_v3_extensions;
    let sha256_alg = der_seq(&[
        &der_tlv(der_tag::OID, OID_SHA256),
        &der_tlv(der_tag::NULL, &[]),
    ]);
    let sha256_bad_param = der_seq(&[
        &der_tlv(der_tag::OID, OID_SHA256),
        &der_tlv(der_tag::INTEGER, &[1]),
    ]);
    let mgf1_ok = der_seq(&[&der_tlv(der_tag::OID, OID_MGF1), &sha256_alg]);
    let mgf1_bad_oid = der_seq(&[&der_tlv(der_tag::OID, OID_SHA256), &sha256_alg]);
    for bad_pss_fields in [
        vec![der_tlv(0xa0, &sha256_bad_param)],
        vec![der_tlv(0xa0, &der_tlv(der_tag::NULL, &[]))],
        vec![der_tlv(0xa1, &der_tlv(der_tag::NULL, &[]))],
        vec![der_tlv(0xa1, &mgf1_bad_oid)],
        vec![der_tlv(0xa2, &der_tlv(der_tag::INTEGER, &[20]))],
        vec![der_tlv(0xa3, &der_tlv(der_tag::INTEGER, &[2]))],
        vec![der_tlv(0xa4, &der_tlv(der_tag::NULL, &[]))],
        vec![der_tlv(0xa0, &sha256_alg), der_tlv(0xa1, &mgf1_ok)],
    ] {
        let refs: Vec<&[u8]> = bad_pss_fields.iter().map(Vec::as_slice).collect();
        let alg = der_seq(&[&der_tlv(der_tag::OID, OID_RSA_PSS), &der_seq(&refs)]);
        let el = read_der_elem(&alg, 0, alg.len()).expect("el");
        assert!(parse_sig_algorithm(&alg, el).is_err());
    }
    // Valid RSA-PSS with explicit trailerField [3] == 1.
    let good_pss = der_seq(&[
        &der_tlv(der_tag::OID, OID_RSA_PSS),
        &der_seq(&[
            &der_tlv(0xa0, &sha256_alg),
            &der_tlv(0xa1, &mgf1_ok),
            &der_tlv(0xa2, &der_tlv(der_tag::INTEGER, &[32])),
            &der_tlv(0xa3, &der_tlv(der_tag::INTEGER, &[1])),
        ]),
    ]);
    assert!(
        parse_sig_algorithm(
            &good_pss,
            read_der_elem(&good_pss, 0, good_pss.len()).expect("e")
        )
        .is_ok()
    );

    for bad_ext in [
        der_tlv(0xa0, &der_seq(&[])),
        der_tlv(der_tag::CTX_CONSTRUCTED_3, &der_seq(&[])),
        der_tlv(
            der_tag::CTX_CONSTRUCTED_3,
            &der_seq(&[&der_tlv(der_tag::NULL, &[])]),
        ),
        der_tlv(
            der_tag::CTX_CONSTRUCTED_3,
            &der_seq(&[&der_seq(&[&der_tlv(der_tag::NULL, &[])])]),
        ),
        der_tlv(
            der_tag::CTX_CONSTRUCTED_3,
            &der_seq(&[
                &der_seq(&[
                    &der_tlv(der_tag::OID, &[85, 29, 19]),
                    &der_tlv(der_tag::OCTET_STRING, &der_seq(&[])),
                ]),
                &der_seq(&[
                    &der_tlv(der_tag::OID, &[85, 29, 19]),
                    &der_tlv(der_tag::OCTET_STRING, &der_seq(&[])),
                ]),
            ]),
        ),
        der_tlv(
            der_tag::CTX_CONSTRUCTED_3,
            &der_seq(&[&der_seq(&[
                &der_tlv(der_tag::OID, &[85, 29, 19]),
                &der_tlv(der_tag::BOOLEAN, &[0x00]),
                &der_tlv(der_tag::OCTET_STRING, &der_seq(&[])),
            ])]),
        ),
    ] {
        let el = read_der_elem(&bad_ext, 0, bad_ext.len()).expect("el");
        assert!(parse_v3_extensions(&bad_ext, el).is_err());
    }

    // 8. Chain CA constraint, missing KeyUsage, expired issuer, and bad signature errors (tls_chain.rs -> >=96%).
    let non_ca_root = build_signed_x509_v3_der(
        &X509BuildParams {
            serial: 10,
            issuer_cn: "NoCA",
            subject_cn: "NoCA",
            not_before_utc: 20_250_101_000_000,
            not_after_utc: 20_400_101_000_000,
            subject_public_key: &pk,
            basic_constraints: None,
            key_usage: None,
            dns_sans: &[],
            ip_sans: &[],
            sig_alg: X509SigAlg::RsaPkcs1Sha256,
            pss_salt: [0x33; 32],
        },
        &sk,
    )
    .expect("non ca");
    let mut store = TrustStore::new();
    assert!(store.add_root_der(&non_ca_root).is_err());
    let no_ku_root = build_signed_x509_v3_der(
        &X509BuildParams {
            serial: 11,
            issuer_cn: "NoKU",
            subject_cn: "NoKU",
            not_before_utc: 20_250_101_000_000,
            not_after_utc: 20_400_101_000_000,
            subject_public_key: &pk,
            basic_constraints: Some(BasicConstraints {
                is_ca: true,
                path_len_constraint: None,
            }),
            key_usage: None,
            dns_sans: &[],
            ip_sans: &[],
            sig_alg: X509SigAlg::RsaPkcs1Sha256,
            pss_salt: [0x34; 32],
        },
        &sk,
    )
    .expect("no ku");
    assert!(store.add_root_der(&no_ku_root).is_err());
    let mut bad_sig_root = cert_pkcs1.clone();
    let last = bad_sig_root.len() - 1;
    bad_sig_root[last] ^= 0x01;
    assert!(store.add_root_der(&bad_sig_root).is_err());
    assert!(store.add_root_der(&cert_pkcs1).is_ok());
    // Duplicate root add + crl_sign + malformed chain DER + expired root check.
    assert!(store.add_root_der(&cert_pkcs1).is_ok());
    assert!(KeyUsage::from_raw_bits(KeyUsage::CRL_SIGN).crl_sign());
    assert!(!KeyUsage::from_raw_bits(KeyUsage::DIGITAL_SIGNATURE).crl_sign());
    assert!(
        verify_certificate_chain(&[&[0xff]], &store, "pss.example.com", 20_300_101_000_000)
            .is_err()
    );
    assert!(
        verify_certificate_chain(&[&cert_pss], &store, "pss.example.com", 20_500_101_000_000)
            .is_err()
    );
    // Leaf valid at 2045 while root expired at 2040 -> hits `verify_issuer_link` issuer.check_validity!
    let long_leaf = build_signed_x509_v3_der(
        &X509BuildParams {
            serial: 99,
            issuer_cn: "Root CA",
            subject_cn: "long.example.com",
            not_before_utc: 20_250_101_000_000,
            not_after_utc: 20_500_101_000_000,
            subject_public_key: &pk,
            basic_constraints: Some(BasicConstraints {
                is_ca: false,
                path_len_constraint: None,
            }),
            key_usage: Some(KeyUsage::from_raw_bits(KeyUsage::DIGITAL_SIGNATURE)),
            dns_sans: &["long.example.com"],
            ip_sans: &[],
            sig_alg: X509SigAlg::RsaPkcs1Sha256,
            pss_salt: [0x11; 32],
        },
        &sk,
    )
    .expect("long leaf");
    assert!(
        verify_certificate_chain(
            &[&long_leaf],
            &store,
            "long.example.com",
            20_450_101_000_000
        )
        .is_err()
    );

    // 9. X.509 parse.rs malformed TBS/version/validity/name/outer-inner mismatch edge cases.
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
    // Valid v1 certificate (no [0] version tag, no extensions) -> Ok!
    let tbs_v1 = der_seq(&[
        &der_tlv(der_tag::INTEGER, &[1]),
        &pkcs1_alg,
        &dn_ok,
        &val_ok,
        &dn_ok,
        &spki_ok,
    ]);
    let cert_v1 = der_seq(&[&tbs_v1, &pkcs1_alg, &sig_bits]);
    assert_eq!(parse_x509_der(&cert_v1).expect("v1").version, 0);

    // Malformed variants: trailing outer cert field, bad version [0]=3, inner!=outer alg,
    // bad Validity (non-SEQ, trailing field, notAfter<notBefore), bad Name (non-SEQ, empty RDN, bad ATV).
    let cert_trailing = der_seq(&[&tbs_v1, &pkcs1_alg, &sig_bits, &der_tlv(der_tag::NULL, &[])]);
    assert!(parse_x509_der(&cert_trailing).is_err());
    let tbs_bad_ver = der_seq(&[
        &der_tlv(der_tag::CTX_CONSTRUCTED_0, &der_tlv(der_tag::INTEGER, &[3])),
        &der_tlv(der_tag::INTEGER, &[1]),
        &pkcs1_alg,
        &dn_ok,
        &val_ok,
        &dn_ok,
        &spki_ok,
    ]);
    assert!(parse_x509_der(&der_seq(&[&tbs_bad_ver, &pkcs1_alg, &sig_bits])).is_err());
    let tbs_alg_mismatch = der_seq(&[
        &der_tlv(der_tag::INTEGER, &[1]),
        &good_pss,
        &dn_ok,
        &val_ok,
        &dn_ok,
        &spki_ok,
    ]);
    assert!(parse_x509_der(&der_seq(&[&tbs_alg_mismatch, &pkcs1_alg, &sig_bits])).is_err());
    for bad_val in [
        der_tlv(der_tag::NULL, &[]),
        der_seq(&[
            &der_tlv(der_tag::UTC_TIME, b"250101000000Z"),
            &der_tlv(der_tag::UTC_TIME, b"350101000000Z"),
            &der_tlv(der_tag::NULL, &[]),
        ]),
        der_seq(&[
            &der_tlv(der_tag::UTC_TIME, b"350101000000Z"),
            &der_tlv(der_tag::UTC_TIME, b"250101000000Z"),
        ]),
    ] {
        let tbs = der_seq(&[
            &der_tlv(der_tag::INTEGER, &[1]),
            &pkcs1_alg,
            &dn_ok,
            &bad_val,
            &dn_ok,
            &spki_ok,
        ]);
        assert!(parse_x509_der(&der_seq(&[&tbs, &pkcs1_alg, &sig_bits])).is_err());
    }
    for bad_dn in [
        der_tlv(der_tag::NULL, &[]),
        der_seq(&[&der_tlv(der_tag::SET, &[])]),
        der_seq(&[&der_tlv(der_tag::SET, &der_tlv(der_tag::NULL, &[]))]),
        der_seq(&[&der_tlv(
            der_tag::SET,
            &der_seq(&[&der_tlv(der_tag::NULL, &[]), &der_tlv(der_tag::NULL, &[])]),
        )]),
    ] {
        let tbs = der_seq(&[
            &der_tlv(der_tag::INTEGER, &[1]),
            &pkcs1_alg,
            &bad_dn,
            &val_ok,
            &dn_ok,
            &spki_ok,
        ]);
        assert!(parse_x509_der(&der_seq(&[&tbs, &pkcs1_alg, &sig_bits])).is_err());
    }

    use crate::tls_chain::der::der_bool;
    // 10. der.rs, parse.rs, ext.rs deep edge-branch coverage (all truncated/malformed/valid variants).
    assert!(validate_der_tree(&[0x30, 0x00, 0x00]).is_err());
    let len_130 = der_tlv(der_tag::OCTET_STRING, &[0x42u8; 130]);
    assert_eq!(len_130[1], 0x81);
    assert!(validate_der_tree(&len_130).is_ok());
    let len_260 = der_tlv(der_tag::OCTET_STRING, &[0x43u8; 260]);
    assert!(validate_der_tree(&len_260).is_ok());
    assert_eq!(der_bool(false), vec![der_tag::BOOLEAN, 1, 0x00]);
    let t_apr = der_tlv(der_tag::UTC_TIME, b"250415000000Z");
    let t_apr_el = read_der_elem(&t_apr, 0, t_apr.len()).expect("apr");
    assert!(parse_der_time(&t_apr, t_apr_el).is_ok());
    let t_2000 = der_tlv(der_tag::GENERALIZED_TIME, b"20000229000000Z");
    let t_2000_el = read_der_elem(&t_2000, 0, t_2000.len()).expect("2000");
    assert!(parse_der_time(&t_2000, t_2000_el).is_ok());
    let t_2100 = der_tlv(der_tag::GENERALIZED_TIME, b"21000228000000Z");
    let t_2100_el = read_der_elem(&t_2100, 0, t_2100.len()).expect("2100");
    assert!(parse_der_time(&t_2100, t_2100_el).is_ok());
    let t_short = der_tlv(der_tag::UTC_TIME, b"250415Z");
    let t_short_el = read_der_elem(&t_short, 0, t_short.len()).expect("short");
    assert!(parse_der_time(&t_short, t_short_el).is_err());

    // parse.rs: non-UTF8 CN, empty CN, SPKI errors, v1 trailing exts, premature SEQUENCE ends.
    let dn_bad_utf8 = der_seq(&[&der_tlv(
        der_tag::SET,
        &der_seq(&[
            &der_tlv(der_tag::OID, &[85, 4, 3]),
            &der_tlv(der_tag::UTF8_STRING, &[0xff, 0xfe]),
        ]),
    )]);
    let dn_empty_cn = der_seq(&[&der_tlv(
        der_tag::SET,
        &der_seq(&[
            &der_tlv(der_tag::OID, &[85, 4, 3]),
            &der_tlv(der_tag::UTF8_STRING, &[]),
        ]),
    )]);
    let dn_short_atv = der_seq(&[&der_tlv(
        der_tag::SET,
        &der_seq(&[&der_tlv(der_tag::OID, &[85, 4, 3])]),
    )]);
    for bad_dn in [dn_bad_utf8, dn_empty_cn, dn_short_atv] {
        let tbs = der_seq(&[
            &der_tlv(der_tag::INTEGER, &[1]),
            &pkcs1_alg,
            &bad_dn,
            &val_ok,
            &dn_ok,
            &spki_ok,
        ]);
        assert!(parse_x509_der(&der_seq(&[&tbs, &pkcs1_alg, &sig_bits])).is_err());
    }
    let bad_spkis = [
        der_tlv(der_tag::NULL, &[]),
        der_seq(&[&rsa_alg]),
        der_seq(&[&der_tlv(der_tag::NULL, &[]), &der_bit_string(&pk.to_der())]),
        der_seq(&[
            &der_seq(&[&der_tlv(der_tag::NULL, &[])]),
            &der_bit_string(&pk.to_der()),
        ]),
        der_seq(&[
            &der_seq(&[&der_tlv(der_tag::OID, &[42, 134, 72, 206, 61, 2, 1])]),
            &der_bit_string(&pk.to_der()),
        ]),
        der_seq(&[&rsa_alg, &der_tlv(der_tag::BIT_STRING, &[0x03, 0xaa])]),
    ];
    for bspki in bad_spkis {
        let tbs = der_seq(&[
            &der_tlv(der_tag::INTEGER, &[1]),
            &pkcs1_alg,
            &dn_ok,
            &val_ok,
            &dn_ok,
            &bspki,
        ]);
        assert!(parse_x509_der(&der_seq(&[&tbs, &pkcs1_alg, &sig_bits])).is_err());
    }
    // v1 cert with trailing extension field -> rejected by parse_trailing_tbs_exts.
    let tbs_v1_ext = der_seq(&[
        &der_tlv(der_tag::INTEGER, &[1]),
        &pkcs1_alg,
        &dn_ok,
        &val_ok,
        &dn_ok,
        &spki_ok,
        &der_tlv(der_tag::NULL, &[]),
    ]);
    assert!(parse_x509_der(&der_seq(&[&tbs_v1_ext, &pkcs1_alg, &sig_bits])).is_err());
    // Truncated outer & TBS SEQUENCEs hitting premature read_der_elem `?` edges.
    for short_cert in [
        der_seq(&[&tbs_v1]),
        der_seq(&[&tbs_v1, &pkcs1_alg]),
        der_seq(&[&der_seq(&[]), &pkcs1_alg, &sig_bits]),
        der_seq(&[
            &der_seq(&[&der_tlv(der_tag::CTX_CONSTRUCTED_0, &[])]),
            &pkcs1_alg,
            &sig_bits,
        ]),
        der_seq(&[
            &der_seq(&[&der_tlv(
                der_tag::CTX_CONSTRUCTED_0,
                &der_tlv(der_tag::INTEGER, &[2]),
            )]),
            &pkcs1_alg,
            &sig_bits,
        ]),
        der_seq(&[
            &der_seq(&[&der_tlv(der_tag::INTEGER, &[1])]),
            &pkcs1_alg,
            &sig_bits,
        ]),
        der_seq(&[
            &der_seq(&[&der_tlv(der_tag::INTEGER, &[1]), &pkcs1_alg]),
            &pkcs1_alg,
            &sig_bits,
        ]),
        der_seq(&[
            &der_seq(&[&der_tlv(der_tag::INTEGER, &[1]), &pkcs1_alg, &dn_ok]),
            &pkcs1_alg,
            &sig_bits,
        ]),
        der_seq(&[
            &der_seq(&[
                &der_tlv(der_tag::INTEGER, &[1]),
                &pkcs1_alg,
                &dn_ok,
                &der_seq(&[]),
            ]),
            &pkcs1_alg,
            &sig_bits,
        ]),
        der_seq(&[
            &der_seq(&[
                &der_tlv(der_tag::INTEGER, &[1]),
                &pkcs1_alg,
                &dn_ok,
                &der_seq(&[&der_tlv(der_tag::UTC_TIME, b"250101000000Z")]),
            ]),
            &pkcs1_alg,
            &sig_bits,
        ]),
        der_seq(&[
            &der_seq(&[
                &der_tlv(der_tag::INTEGER, &[1]),
                &pkcs1_alg,
                &dn_ok,
                &val_ok,
            ]),
            &pkcs1_alg,
            &sig_bits,
        ]),
        der_seq(&[
            &der_seq(&[
                &der_tlv(der_tag::INTEGER, &[1]),
                &pkcs1_alg,
                &dn_ok,
                &val_ok,
                &dn_ok,
            ]),
            &pkcs1_alg,
            &sig_bits,
        ]),
    ] {
        assert!(parse_x509_der(&short_cert).is_err());
    }

    // ext.rs: parse_sig_algorithm + parse_v3_extensions (BasicConstraints, KeyUsage, SAN, unknown critical/non-critical).
    let sha256_id = der_seq(&[
        &der_tlv(der_tag::OID, OID_SHA256),
        &der_tlv(der_tag::NULL, &[]),
    ]);
    let mgf1_ok = der_seq(&[&der_tlv(der_tag::OID, OID_MGF1), &sha256_id]);
    let pss_with_trailer = der_seq(&[
        &der_tlv(der_tag::OID, OID_RSA_PSS),
        &der_seq(&[
            &der_tlv(0xa0, &sha256_id),
            &der_tlv(0xa1, &mgf1_ok),
            &der_tlv(0xa2, &der_tlv(der_tag::INTEGER, &[32])),
            &der_tlv(0xa3, &der_tlv(der_tag::INTEGER, &[1])),
        ]),
    ]);
    let el_pss_ok = read_der_elem(&pss_with_trailer, 0, pss_with_trailer.len()).expect("pss");
    assert_eq!(
        parse_sig_algorithm(&pss_with_trailer, el_pss_ok).expect("pss ok"),
        X509SigAlg::RsaPssSha256
    );
    let pkcs1_no_null = der_seq(&[&der_tlv(der_tag::OID, OID_RSA_PKCS1_SHA256)]);
    let el_p1 = read_der_elem(&pkcs1_no_null, 0, pkcs1_no_null.len()).expect("p1");
    assert_eq!(
        parse_sig_algorithm(&pkcs1_no_null, el_p1).expect("p1 ok"),
        X509SigAlg::RsaPkcs1Sha256
    );
    for bad_alg in [
        der_seq(&[
            &der_tlv(der_tag::OID, OID_RSA_PKCS1_SHA256),
            &der_tlv(der_tag::INTEGER, &[1]),
        ]),
        der_seq(&[
            &der_tlv(der_tag::OID, OID_RSA_PSS),
            &der_seq(&[&der_tlv(
                0xa0,
                &der_seq(&[&sha256_id, &der_tlv(der_tag::NULL, &[])]),
            )]),
        ]),
        der_seq(&[
            &der_tlv(der_tag::OID, OID_RSA_PSS),
            &der_seq(&[&der_tlv(0xa0, &der_tlv(der_tag::NULL, &[]))]),
        ]),
        der_seq(&[
            &der_tlv(der_tag::OID, OID_RSA_PSS),
            &der_seq(&[&der_tlv(
                0xa0,
                &der_seq(&[
                    &der_tlv(der_tag::OID, OID_SHA256),
                    &der_tlv(der_tag::INTEGER, &[1]),
                ]),
            )]),
        ]),
        der_seq(&[
            &der_tlv(der_tag::OID, OID_RSA_PSS),
            &der_seq(&[&der_tlv(
                0xa1,
                &der_seq(&[&der_tlv(der_tag::OID, OID_SHA256), &sha256_id]),
            )]),
        ]),
        der_seq(&[
            &der_tlv(der_tag::OID, OID_RSA_PSS),
            &der_seq(&[&der_tlv(0xa2, &der_tlv(der_tag::INTEGER, &[16]))]),
        ]),
        der_seq(&[
            &der_tlv(der_tag::OID, OID_RSA_PSS),
            &der_seq(&[&der_tlv(0xa3, &der_tlv(der_tag::INTEGER, &[2]))]),
        ]),
        der_seq(&[
            &der_tlv(der_tag::OID, OID_RSA_PSS),
            &der_seq(&[&der_tlv(0xa4, &der_tlv(der_tag::NULL, &[]))]),
        ]),
    ] {
        let el = read_der_elem(&bad_alg, 0, bad_alg.len()).expect("alg el");
        assert!(parse_sig_algorithm(&bad_alg, el).is_err());
    }

    let mk_ext = |oid: &[u8], crit: Option<u8>, body: &[u8]| -> Vec<u8> {
        let o = der_tlv(der_tag::OID, oid);
        let v = der_tlv(der_tag::OCTET_STRING, body);
        if let Some(c) = crit {
            let b = der_tlv(der_tag::BOOLEAN, &[c]);
            der_seq(&[&o, &b, &v])
        } else {
            der_seq(&[&o, &v])
        }
    };
    let wrap_exts = |items: &[Vec<u8>]| -> Vec<u8> {
        let refs: Vec<&[u8]> = items.iter().map(Vec::as_slice).collect();
        der_tlv(der_tag::CTX_CONSTRUCTED_3, &der_seq(&refs))
    };
    // Valid mixed extensions: SKI + unknown non-critical + SAN (IA5 0x81, 0x86, 0x88, DNS, IPv4, IPv6) + BC empty.
    let valid_san = der_seq(&[
        &der_tlv(der_tag::CTX_DNS_NAME, b"ok.test"),
        &der_tlv(der_tag::CTX_IP_ADDR, &[127, 0, 0, 1]),
        &der_tlv(der_tag::CTX_IP_ADDR, &[0u8; 16]),
        &der_tlv(0x81, b"a@b.test"),
        &der_tlv(0x86, b"https://ok.test"),
        &der_tlv(0x88, &[85, 4, 3]),
    ]);
    let ok_exts = wrap_exts(&[
        mk_ext(&[85, 29, 14], None, &[1, 2, 3]),
        mk_ext(&[85, 29, 99], None, &[1]),
        mk_ext(&[85, 29, 19], None, &der_seq(&[])),
        mk_ext(&[85, 29, 17], None, &valid_san),
    ]);
    let ok_el = read_der_elem(&ok_exts, 0, ok_exts.len()).expect("ok exts");
    let parsed_ok = parse_v3_extensions(&ok_exts, ok_el).expect("parse ok exts");
    assert_eq!(parsed_ok.dns_sans.len(), 1);
    assert_eq!(parsed_ok.ip_sans.len(), 2);

    // Invalid extensions hitting every remaining error branch in ext.rs!
    let bc_non_ca_pl = der_seq(&[&der_tlv(der_tag::INTEGER, &[1])]);
    let bc_bad_bool = der_seq(&[&der_tlv(der_tag::BOOLEAN, &[0x01])]);
    let bc_bad_pl_type = der_seq(&[&der_bool(true), &der_tlv(der_tag::NULL, &[])]);
    let bc_neg_pl = der_seq(&[&der_bool(true), &der_tlv(der_tag::INTEGER, &[0x80])]);
    let bc_ovf_pl = der_seq(&[
        &der_bool(true),
        &der_tlv(der_tag::INTEGER, &[0x01, 0x00, 0x00, 0x00, 0x00]),
    ]);
    for bad_ext in [
        mk_ext(&[85, 29, 99], Some(0xff), &[1]),
        mk_ext(&[85, 29, 19], Some(0x00), &der_seq(&[])),
        der_seq(&[
            &der_tlv(der_tag::OID, &[85, 29, 19]),
            &der_tlv(der_tag::NULL, &[]),
        ]),
        mk_ext(&[85, 29, 19], None, &der_tlv(der_tag::NULL, &[])),
        mk_ext(&[85, 29, 19], None, &bc_bad_bool),
        mk_ext(&[85, 29, 19], None, &bc_non_ca_pl),
        mk_ext(&[85, 29, 19], None, &bc_bad_pl_type),
        mk_ext(&[85, 29, 19], None, &bc_neg_pl),
        mk_ext(&[85, 29, 19], None, &bc_ovf_pl),
        mk_ext(&[85, 29, 15], None, &der_tlv(der_tag::NULL, &[])),
        mk_ext(
            &[85, 29, 15],
            None,
            &der_tlv(der_tag::BIT_STRING, &[0x08, 0x80]),
        ),
        mk_ext(&[85, 29, 17], None, &der_seq(&[])),
        mk_ext(
            &[85, 29, 17],
            None,
            &der_seq(&[&der_tlv(der_tag::CTX_DNS_NAME, &[])]),
        ),
        mk_ext(
            &[85, 29, 17],
            None,
            &der_seq(&[&der_tlv(der_tag::CTX_DNS_NAME, &[0x80])]),
        ),
        mk_ext(
            &[85, 29, 17],
            None,
            &der_seq(&[&der_tlv(der_tag::CTX_IP_ADDR, &[1, 2, 3, 4, 5])]),
        ),
        mk_ext(&[85, 29, 17], None, &der_seq(&[&der_tlv(0x81, &[0x80])])),
        mk_ext(&[85, 29, 17], None, &der_seq(&[&der_tlv(0x89, b"bad")])),
    ] {
        let w = wrap_exts(&[bad_ext]);
        let el = read_der_elem(&w, 0, w.len()).expect("bad ext el");
        assert!(parse_v3_extensions(&w, el).is_err());
    }
}
