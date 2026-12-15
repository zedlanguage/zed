//! Exhaustive unit coverage for remaining [`crate::tls_chain`] functions,
//! [`TlsChainError`] formatting, [`TrustStore`] queries/rollover, and RFC 5280
//! chain link / `pathLenConstraint` / trailing-root error branches.

use crate::tls_chain::builder::{
    X509BuildParams, build_signed_x509_v3_der, build_signed_x509_v3_der_with_eku,
};
use crate::tls_chain::ext::OID_KP_SERVER_AUTH;
use crate::tls_chain::sig::{RsaPrivateKey, RsaPublicKey, X509SigAlg};
use crate::tls_chain::{
    BasicConstraints, KeyUsage, MAX_CHAIN_LEN, TlsChainError, TrustStore, X509Certificate,
    verify_certificate_chain,
};

const RSA_E: &[u8] = &[0x01, 0x00, 0x01];
const RSA_N_HEX: &str = concat!(
    "96711d0e65ccdbc9d447942689efde19deeb8dc535bf713ef64a86a08be9b703",
    "de4f0f117bd76a287d5beba231b44abd9fb93a665a72135401ae0260f59971ff",
    "3547fc5c60835269a7bfd648337c0619e6748213c0671f033bc7d550497ffdef",
    "840cb979ce1f684651c8c30f03c22589b3ca93b33bcdc3bb95f1c0446dba5196",
    "88d73f6c65d837ee8e9f5540ab8f48a6234c80f492ac393577c7deb1e067d756",
    "ad1f9bef1abbff5c5616e3d096cc9c00c400eb4b833a11019979a847414a9e7e",
    "977824e0bda44869e8e97733d0f40e825a92d18e1085c079db58f7c6258d044d",
    "af12532892c2e80a1f8db341ee7ded6e38a69d2cb08b6804c1f29d0e6a7f0613",
);
const RSA_D_HEX: &str = concat!(
    "11e5f134064e8213980ad00869bebce8cd09af3b3832c7915b11f0c46700ee42",
    "2a8fb3563c2a9bb9a778692749cc8e5bd305e179cde6e67fc71761b71161291b",
    "d8c5f0b338d446d8c51960b004580c0dc6ca33b38fdf74e41897a4bc419255ae",
    "ca420d4afd87e50b00ade6ef015e76c2d43e14a66d4604b46b99706b73b68800",
    "371966eab6e41930f31de38056bc1ef21f40771fbe0dc259fa92487b6e8f232d",
    "73a3d39a087c3e603c1b27f6c3c0e41f3e3d96a75692238c2b735c05130d5e65",
    "af0412f7ebdf363ae708feaf8133b54b6f9f9e296c7481a5bb3e83095c2fa5c9",
    "62abe70157b674f7af9f6442e5a270cc7e1694f0ee0301e7da7866bc18cf5201",
);

fn hex_bytes(s: &str) -> Vec<u8> {
    s.as_bytes()
        .as_chunks::<2>()
        .0
        .iter()
        .filter_map(|p| {
            std::str::from_utf8(p)
                .ok()
                .and_then(|h| u8::from_str_radix(h, 16).ok())
        })
        .collect()
}

#[test]
fn tls_chain_errors_display_key_usage_and_trust_store_queries() {
    let all_errors = [
        TlsChainError::MalformedDer("bad tlv"),
        TlsChainError::UnsupportedSignatureAlgorithm,
        TlsChainError::UnsupportedPublicKey("bad key"),
        TlsChainError::UnsupportedCriticalExtension,
        TlsChainError::EmptyChain,
        TlsChainError::ChainTooLong {
            len: 9,
            max: MAX_CHAIN_LEN,
        },
        TlsChainError::NotYetValid {
            not_before: 200,
            now: 100,
        },
        TlsChainError::Expired {
            not_after: 100,
            now: 200,
        },
        TlsChainError::HostnameMismatch {
            expected: "api.example.com".to_owned(),
        },
        TlsChainError::MissingLeafDigitalSignature,
        TlsChainError::InvalidExtendedKeyUsage,
        TlsChainError::MissingBasicConstraintsCa,
        TlsChainError::MissingKeyCertSign,
        TlsChainError::PathLenExceeded {
            max_len: 0,
            intermediates_below: 1,
        },
        TlsChainError::IssuerMismatch,
        TlsChainError::InvalidSignature,
        TlsChainError::UntrustedRoot,
        TlsChainError::TrailingCertificatesAfterRoot,
    ];
    for err in &all_errors {
        let cloned = err.clone();
        assert_eq!(&cloned, err);
        assert!(!format!("{err}").is_empty());
        assert!(!format!("{err:?}").is_empty());
        assert!(std::error::Error::source(err).is_none());
    }

    let ku = KeyUsage::from_raw_bits(KeyUsage::DIGITAL_SIGNATURE | KeyUsage::CRL_SIGN);
    assert_eq!(
        ku.raw_bits(),
        KeyUsage::DIGITAL_SIGNATURE | KeyUsage::CRL_SIGN
    );
    assert!(ku.digital_signature());
    assert!(!ku.key_cert_sign());
    assert!(ku.crl_sign());
    assert!(!format!("{ku:?}").is_empty());
}

#[test]
fn tls_chain_all_validation_branches_rollover_and_trailing_root() -> Result<(), TlsChainError> {
    let n = hex_bytes(RSA_N_HEX);
    let d = hex_bytes(RSA_D_HEX);
    let pk = RsaPublicKey::from_be_bytes(&n, RSA_E)?;
    let sk = RsaPrivateKey::from_be_bytes(&n, RSA_E, &d)?;
    let nb = 20_250_101_000_000;
    let na = 20_400_101_000_000;
    let now = 20_300_101_000_000;

    let build_cert = |serial: u64,
                      issuer_cn: &str,
                      subject_cn: &str,
                      bc: Option<BasicConstraints>,
                      ku: Option<KeyUsage>,
                      sans: &[&str]|
     -> Result<Vec<u8>, TlsChainError> {
        build_signed_x509_v3_der(
            &X509BuildParams {
                serial,
                issuer_cn,
                subject_cn,
                not_before_utc: nb,
                not_after_utc: na,
                subject_public_key: &pk,
                basic_constraints: bc,
                key_usage: ku,
                dns_sans: sans,
                ip_sans: &[],
                sig_alg: X509SigAlg::RsaPkcs1Sha256,
                pss_salt: [0x42; 32],
            },
            &sk,
        )
    };

    let mut store = TrustStore::new();
    assert!(store.is_empty());
    assert_eq!(store.len(), 0);
    assert!(!store.contains_fingerprint(&[0u8; 32]));
    assert!(!format!("{store:?}").is_empty());

    // Malformed DER, non-self-issued root (`IssuerMismatch`), `is_ca: false`,
    // and missing `KEY_CERT_SIGN`.
    assert!(matches!(
        store.add_root_der(&[0x30, 0x00]),
        Err(TlsChainError::MalformedDer(_))
    ));
    let non_self = build_cert(
        1,
        "Parent CA",
        "Child CA",
        Some(BasicConstraints {
            is_ca: true,
            path_len_constraint: None,
        }),
        Some(KeyUsage::from_raw_bits(0x84)),
        &[],
    )?;
    assert_eq!(
        store.add_root_der(&non_self),
        Err(TlsChainError::IssuerMismatch)
    );
    let false_ca = build_cert(
        2,
        "False CA",
        "False CA",
        Some(BasicConstraints {
            is_ca: false,
            path_len_constraint: None,
        }),
        Some(KeyUsage::from_raw_bits(0x84)),
        &[],
    )?;
    assert_eq!(
        store.add_root_der(&false_ca),
        Err(TlsChainError::MissingBasicConstraintsCa)
    );
    let no_cert_sign = build_cert(
        3,
        "NoSign CA",
        "NoSign CA",
        Some(BasicConstraints {
            is_ca: true,
            path_len_constraint: None,
        }),
        Some(KeyUsage::from_raw_bits(KeyUsage::DIGITAL_SIGNATURE)),
        &[],
    )?;
    assert_eq!(
        store.add_root_der(&no_cert_sign),
        Err(TlsChainError::MissingKeyCertSign)
    );

    // Pin two rollover roots with identical `subject_cn = "Rollover CA"`:
    // root0 has `path_len_constraint: Some(0)`, root1 has `path_len_constraint: Some(2)`.
    let root0_der = build_cert(
        10,
        "Rollover CA",
        "Rollover CA",
        Some(BasicConstraints {
            is_ca: true,
            path_len_constraint: Some(0),
        }),
        Some(KeyUsage::from_raw_bits(0x84)),
        &[],
    )?;
    let fp0 = store.add_root_der(&root0_der)?;
    assert!(!store.is_empty());
    assert_eq!(store.len(), 1);
    assert!(store.contains_fingerprint(&fp0));

    let inter_der = build_signed_x509_v3_der_with_eku(
        &X509BuildParams {
            serial: 20,
            issuer_cn: "Rollover CA",
            subject_cn: "Inter CA",
            not_before_utc: nb,
            not_after_utc: na,
            subject_public_key: &pk,
            basic_constraints: Some(BasicConstraints {
                is_ca: true,
                path_len_constraint: Some(1),
            }),
            key_usage: Some(KeyUsage::from_raw_bits(0x84)),
            dns_sans: &[],
            ip_sans: &[],
            sig_alg: X509SigAlg::RsaPkcs1Sha256,
            pss_salt: [0x11; 32],
        },
        Some((false, &[OID_KP_SERVER_AUTH])),
        &sk,
    )?;
    let leaf_der = build_cert(
        30,
        "Inter CA",
        "svc.example.com",
        None,
        Some(KeyUsage::from_raw_bits(KeyUsage::DIGITAL_SIGNATURE)),
        &["svc.example.com"],
    )?;

    // Validity boundaries on parsed certificate (`NotYetValid`, exact boundaries, `Expired`).
    let parsed_leaf = X509Certificate::from_der(&leaf_der)?;
    assert_eq!(
        parsed_leaf.check_validity(nb - 1),
        Err(TlsChainError::NotYetValid {
            not_before: nb,
            now: nb - 1,
        })
    );
    assert_eq!(parsed_leaf.check_validity(nb), Ok(()));
    assert_eq!(parsed_leaf.check_validity(na), Ok(()));
    assert_eq!(
        parsed_leaf.check_validity(na + 1),
        Err(TlsChainError::Expired {
            not_after: na,
            now: na + 1,
        })
    );

    // Empty chain and `ChainTooLong` (`MAX_CHAIN_LEN + 1 = 9`).
    assert_eq!(
        verify_certificate_chain(&[], &store, "svc.example.com", now),
        Err(TlsChainError::EmptyChain)
    );
    let nine: [&[u8]; 9] = [&leaf_der; 9];
    assert_eq!(
        verify_certificate_chain(&nine, &store, "svc.example.com", now),
        Err(TlsChainError::ChainTooLong {
            len: 9,
            max: MAX_CHAIN_LEN,
        })
    );

    // Leaf `NotYetValid`, `MissingLeafDigitalSignature`, `HostnameMismatch`, and `key_usage: None`.
    assert!(matches!(
        verify_certificate_chain(&[&leaf_der], &store, "svc.example.com", nb - 1),
        Err(TlsChainError::NotYetValid { .. })
    ));
    let leaf_no_dsig = build_cert(
        31,
        "Rollover CA",
        "svc.example.com",
        None,
        Some(KeyUsage::from_raw_bits(KeyUsage::KEY_CERT_SIGN)),
        &["svc.example.com"],
    )?;
    assert_eq!(
        verify_certificate_chain(&[&leaf_no_dsig], &store, "svc.example.com", now),
        Err(TlsChainError::MissingLeafDigitalSignature)
    );
    assert_eq!(
        verify_certificate_chain(&[&leaf_der, &inter_der], &store, "wrong.example.com", now),
        Err(TlsChainError::HostnameMismatch {
            expected: "wrong.example.com".to_owned(),
        })
    );

    // With only `root0` (`pathLenConstraint = 0`), `[leaf, inter]` fails with `PathLenExceeded`.
    assert_eq!(
        verify_certificate_chain(&[&leaf_der, &inter_der], &store, "svc.example.com", now),
        Err(TlsChainError::PathLenExceeded {
            max_len: 0,
            intermediates_below: 1,
        })
    );

    // Pin `root1` (`pathLenConstraint = 2`, same subject `"Rollover CA"`): candidate loop skips
    // failing `root0` and succeeds on `root1`!
    let root1_der = build_cert(
        11,
        "Rollover CA",
        "Rollover CA",
        Some(BasicConstraints {
            is_ca: true,
            path_len_constraint: Some(2),
        }),
        Some(KeyUsage::from_raw_bits(0x84)),
        &[],
    )?;
    let fp1 = store.add_root_der(&root1_der)?;
    assert_eq!(store.len(), 2);
    let ok_roll =
        verify_certificate_chain(&[&leaf_der, &inter_der], &store, "svc.example.com", now)?;
    assert_eq!(ok_roll.verified_links, 2);
    assert_eq!(ok_roll.anchor_fingerprint, fp1);
    assert!(!format!("{ok_roll:?}").is_empty());

    // Explicit pinned root at end of chain succeeds; extraneous cert past root fails closed!
    let direct_leaf_no_ku = build_cert(
        32,
        "Rollover CA",
        "svc.example.com",
        None,
        None,
        &["svc.example.com"],
    )?;
    let ok_with_root = verify_certificate_chain(
        &[&direct_leaf_no_ku, &root0_der],
        &store,
        "svc.example.com",
        now,
    )?;
    assert_eq!(ok_with_root.verified_links, 1);
    assert_eq!(ok_with_root.anchor_fingerprint, fp0);
    assert_eq!(
        verify_certificate_chain(
            &[&direct_leaf_no_ku, &root0_der, &root1_der],
            &store,
            "svc.example.com",
            now,
        ),
        Err(TlsChainError::TrailingCertificatesAfterRoot)
    );

    // `IssuerMismatch`, tampered child signature (`InvalidSignature`), and `UntrustedRoot`.
    assert_eq!(
        verify_certificate_chain(
            &[&direct_leaf_no_ku, &inter_der],
            &store,
            "svc.example.com",
            now,
        ),
        Err(TlsChainError::IssuerMismatch)
    );
    let mut tampered_leaf = leaf_der.clone();
    let last_idx = tampered_leaf.len() - 1;
    tampered_leaf[last_idx] ^= 0x55;
    assert_eq!(
        verify_certificate_chain(
            &[&tampered_leaf, &inter_der],
            &store,
            "svc.example.com",
            now
        ),
        Err(TlsChainError::InvalidSignature)
    );
    let empty_store = TrustStore::new();
    assert_eq!(
        verify_certificate_chain(&[&direct_leaf_no_ku], &empty_store, "svc.example.com", now),
        Err(TlsChainError::UntrustedRoot)
    );
    Ok(())
}
