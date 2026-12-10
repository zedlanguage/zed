use crate::tls_chain::der::{der_bit_string, der_bool, der_seq, der_tag, der_tlv, read_der_elem};
use crate::tls_chain::ext::{parse_sig_algorithm, parse_v3_extensions};
use crate::tls_chain::parse::parse_x509_der;
use crate::tls_chain::sig::{
    OID_MGF1, OID_RSA_ENCRYPTION, OID_RSA_PKCS1_SHA256, OID_RSA_PSS, RsaPublicKey,
};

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
