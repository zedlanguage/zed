//! Deterministic RFC 5280 X.509 v3 DER certificate builder for root CAs,
//! intermediate CAs, and end-entity leaf certificates (`R9-02c/ring2-crypto`).

#![forbid(unsafe_code)]

use std::net::IpAddr;

use crate::tls_chain::der::{
    der_bit_string, der_bool, der_int_unsigned, der_seq, der_set, der_tag, der_time, der_tlv,
};
use crate::tls_chain::sig::{
    OID_MGF1, OID_RSA_ENCRYPTION, OID_RSA_PKCS1_SHA256, OID_RSA_PSS, OID_SHA256, RsaPrivateKey,
    RsaPublicKey, X509SigAlg, rsa_pkcs1_sha256_sign, rsa_pss_sha256_sign,
};
use crate::tls_chain::{BasicConstraints, KeyUsage, TlsChainError};

/// OID `2.5.4.3` (`commonName`).
const OID_COMMON_NAME: &[u8] = &[85, 4, 3];
/// OID `2.5.29.15` (`keyUsage`).
const OID_KEY_USAGE: &[u8] = &[85, 29, 15];
/// OID `2.5.29.17` (`subjectAltName`).
const OID_SAN: &[u8] = &[85, 29, 17];
/// OID `2.5.29.19` (`basicConstraints`).
const OID_BASIC_CONSTRAINTS: &[u8] = &[85, 29, 19];
/// OID `2.5.29.37` (`extKeyUsage`).
const OID_EXT_KEY_USAGE: &[u8] = &[85, 29, 37];

/// Parameters for constructing a canonical RFC 5280 X.509 v3 DER certificate.
#[derive(Clone, Debug)]
pub struct X509BuildParams<'a> {
    /// Positive serial number (`> 0`).
    pub serial: u64,
    /// Issuer Common Name (e.g., `"Zed Test Root CA"`).
    pub issuer_cn: &'a str,
    /// Subject Common Name (e.g., `"api.example.com"`).
    pub subject_cn: &'a str,
    /// Not-Before UTC timestamp in `YYYYMMDDhhmmss` form.
    pub not_before_utc: u64,
    /// Not-After UTC timestamp in `YYYYMMDDhhmmss` form.
    pub not_after_utc: u64,
    /// Subject RSA public key embedded in `SubjectPublicKeyInfo`.
    pub subject_public_key: &'a RsaPublicKey,
    /// Optional `BasicConstraints` extension (`2.5.29.19`).
    pub basic_constraints: Option<BasicConstraints>,
    /// Optional `KeyUsage` extension (`2.5.29.15`).
    pub key_usage: Option<KeyUsage>,
    /// Optional DNS SAN entries (`GeneralName` `[2]`).
    pub dns_sans: &'a [&'a str],
    /// Optional IP SAN entries (`GeneralName` `[7]`).
    pub ip_sans: &'a [IpAddr],
    /// Signature algorithm used by the issuer.
    pub sig_alg: X509SigAlg,
    /// Explicit 32-byte salt used when `sig_alg == X509SigAlg::RsaPssSha256`.
    pub pss_salt: [u8; 32],
}

fn encode_name_cn(cn: &str) -> Vec<u8> {
    let oid = der_tlv(der_tag::OID, OID_COMMON_NAME);
    let val = der_tlv(der_tag::UTF8_STRING, cn.as_bytes());
    let atv = der_seq(&[&oid, &val]);
    let rdn = der_set(&[&atv]);
    der_seq(&[&rdn])
}

fn encode_sig_alg_id(alg: X509SigAlg) -> Vec<u8> {
    match alg {
        X509SigAlg::RsaPkcs1Sha256 => {
            let oid = der_tlv(der_tag::OID, OID_RSA_PKCS1_SHA256);
            let null = der_tlv(der_tag::NULL, &[]);
            der_seq(&[&oid, &null])
        }
        X509SigAlg::RsaPssSha256 => {
            let oid = der_tlv(der_tag::OID, OID_RSA_PSS);
            let sha_oid = der_tlv(der_tag::OID, OID_SHA256);
            let sha_alg = der_seq(&[&sha_oid]);
            let hash_ctx = der_tlv(0xa0, &sha_alg);
            let mgf_oid = der_tlv(der_tag::OID, OID_MGF1);
            let mgf_alg = der_seq(&[&mgf_oid, &sha_alg]);
            let mgf_ctx = der_tlv(0xa1, &mgf_alg);
            let salt_int = der_int_unsigned(&[32u8]);
            let salt_ctx = der_tlv(0xa2, &salt_int);
            let params = der_seq(&[&hash_ctx, &mgf_ctx, &salt_ctx]);
            der_seq(&[&oid, &params])
        }
    }
}

fn encode_spki(pub_key: &RsaPublicKey) -> Vec<u8> {
    let oid = der_tlv(der_tag::OID, OID_RSA_ENCRYPTION);
    let null = der_tlv(der_tag::NULL, &[]);
    let alg = der_seq(&[&oid, &null]);
    let pk_bits = der_bit_string(&pub_key.to_der());
    der_seq(&[&alg, &pk_bits])
}

fn encode_extension(oid: &[u8], critical: bool, inner_der: &[u8]) -> Vec<u8> {
    let oid_tlv = der_tlv(der_tag::OID, oid);
    let oct_tlv = der_tlv(der_tag::OCTET_STRING, inner_der);
    if critical {
        let crit_tlv = der_bool(true);
        der_seq(&[&oid_tlv, &crit_tlv, &oct_tlv])
    } else {
        der_seq(&[&oid_tlv, &oct_tlv])
    }
}

fn encode_basic_constraints_ext(bc: BasicConstraints) -> Vec<u8> {
    let mut parts: Vec<Vec<u8>> = Vec::new();
    if bc.is_ca {
        parts.push(der_bool(true));
        if let Some(pl) = bc.path_len_constraint {
            parts.push(der_int_unsigned(&pl.to_be_bytes()));
        }
    }
    let refs: Vec<&[u8]> = parts.iter().map(Vec::as_slice).collect();
    let seq = der_seq(&refs);
    encode_extension(OID_BASIC_CONSTRAINTS, bc.is_ca, &seq)
}

fn encode_key_usage_ext(ku: KeyUsage) -> Vec<u8> {
    let bits = ku.raw_bits();
    let bit_str = if bits == 0 {
        der_tlv(der_tag::BIT_STRING, &[0u8])
    } else {
        let unused = bits.trailing_zeros() as u8;
        der_tlv(der_tag::BIT_STRING, &[unused, bits])
    };
    encode_extension(OID_KEY_USAGE, true, &bit_str)
}

fn encode_san_ext(dns_sans: &[&str], ip_sans: &[IpAddr]) -> Vec<u8> {
    let mut items: Vec<Vec<u8>> = Vec::with_capacity(dns_sans.len() + ip_sans.len());
    for &dns in dns_sans {
        items.push(der_tlv(der_tag::CTX_DNS_NAME, dns.as_bytes()));
    }
    for &ip in ip_sans {
        match ip {
            IpAddr::V4(v4) => items.push(der_tlv(der_tag::CTX_IP_ADDR, &v4.octets())),
            IpAddr::V6(v6) => items.push(der_tlv(der_tag::CTX_IP_ADDR, &v6.octets())),
        }
    }
    let refs: Vec<&[u8]> = items.iter().map(Vec::as_slice).collect();
    let seq = der_seq(&refs);
    encode_extension(OID_SAN, false, &seq)
}

fn encode_eku_ext(critical: bool, oids: &[&[u8]]) -> Vec<u8> {
    let items: Vec<Vec<u8>> = oids.iter().map(|oid| der_tlv(der_tag::OID, oid)).collect();
    let refs: Vec<&[u8]> = items.iter().map(Vec::as_slice).collect();
    let seq = der_seq(&refs);
    encode_extension(OID_EXT_KEY_USAGE, critical, &seq)
}

/// Builds and signs a canonical RFC 5280 X.509 v3 DER certificate with `issuer_key`.
pub fn build_signed_x509_v3_der(
    params: &X509BuildParams<'_>,
    issuer_key: &RsaPrivateKey,
) -> Result<Vec<u8>, TlsChainError> {
    build_signed_x509_v3_der_with_eku(params, None, issuer_key)
}

/// Builds and signs a canonical RFC 5280 X.509 v3 DER certificate with an optional
/// `(critical, key_purpose_oids)` `ExtendedKeyUsage` extension (`2.5.29.37`).
pub fn build_signed_x509_v3_der_with_eku(
    params: &X509BuildParams<'_>,
    eku: Option<(bool, &[&[u8]])>,
    issuer_key: &RsaPrivateKey,
) -> Result<Vec<u8>, TlsChainError> {
    if params.serial == 0 || params.not_before_utc > params.not_after_utc {
        return Err(TlsChainError::MalformedDer(
            "invalid serial or validity window in builder",
        ));
    }
    let version = der_tlv(der_tag::CTX_CONSTRUCTED_0, &der_int_unsigned(&[2u8]));
    let serial = der_int_unsigned(&params.serial.to_be_bytes());
    let sig_alg = encode_sig_alg_id(params.sig_alg);
    let issuer = encode_name_cn(params.issuer_cn);
    let nb = der_time(params.not_before_utc);
    let na = der_time(params.not_after_utc);
    let validity = der_seq(&[&nb, &na]);
    let subject = encode_name_cn(params.subject_cn);
    let spki = encode_spki(params.subject_public_key);

    let mut exts: Vec<Vec<u8>> = Vec::new();
    if let Some(bc) = params.basic_constraints {
        exts.push(encode_basic_constraints_ext(bc));
    }
    if let Some(ku) = params.key_usage {
        exts.push(encode_key_usage_ext(ku));
    }
    if let Some((crit, oids)) = eku {
        exts.push(encode_eku_ext(crit, oids));
    }
    if !params.dns_sans.is_empty() || !params.ip_sans.is_empty() {
        exts.push(encode_san_ext(params.dns_sans, params.ip_sans));
    }
    let tbs = if exts.is_empty() {
        der_seq(&[
            &version, &serial, &sig_alg, &issuer, &validity, &subject, &spki,
        ])
    } else {
        let ext_refs: Vec<&[u8]> = exts.iter().map(Vec::as_slice).collect();
        let ext_seq = der_seq(&ext_refs);
        let ext_ctx = der_tlv(der_tag::CTX_CONSTRUCTED_3, &ext_seq);
        der_seq(&[
            &version, &serial, &sig_alg, &issuer, &validity, &subject, &spki, &ext_ctx,
        ])
    };
    let sig_bytes = match params.sig_alg {
        X509SigAlg::RsaPssSha256 => rsa_pss_sha256_sign(issuer_key, &tbs, &params.pss_salt)?,
        X509SigAlg::RsaPkcs1Sha256 => rsa_pkcs1_sha256_sign(issuer_key, &tbs)?,
    };
    let sig_bits = der_bit_string(&sig_bytes);
    Ok(der_seq(&[&tbs, &sig_alg, &sig_bits]))
}
