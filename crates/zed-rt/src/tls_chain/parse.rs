//! Canonical DER parser for X.509 v3 [`X509Certificate`] structures
//! (`R9-02c/ring2-crypto`).

#![forbid(unsafe_code)]

use crate::codec_archive::sha256;
use crate::tls_chain::der::{
    DerElem, decode_aligned_bit_string, der_tag, parse_der_time, parse_positive_serial,
    read_der_elem, validate_der_tree,
};
use crate::tls_chain::ext::{ParsedExtensions, parse_sig_algorithm, parse_v3_extensions};
use crate::tls_chain::sig::{OID_RSA_ENCRYPTION, OID_RSA_PSS, RsaPublicKey};
use crate::tls_chain::{TlsChainError, X509Certificate};

/// OID `2.5.4.3` (`commonName`).
const OID_COMMON_NAME: &[u8] = &[85, 4, 3];

/// Parses and strictly validates one DER-encoded X.509 certificate.
pub(crate) fn parse_x509_der(der: &[u8]) -> Result<X509Certificate, TlsChainError> {
    validate_der_tree(der)?;
    let cert = read_der_elem(der, 0, der.len())?;
    if cert.tag != der_tag::SEQUENCE || cert.end != der.len() {
        return Err(TlsChainError::MalformedDer("root certificate not SEQUENCE"));
    }
    let tbs = read_der_elem(der, cert.content_start, cert.end)?;
    let outer_alg = read_der_elem(der, tbs.end, cert.end)?;
    let outer_sig = read_der_elem(der, outer_alg.end, cert.end)?;
    if tbs.tag != der_tag::SEQUENCE || outer_sig.end != cert.end {
        return Err(TlsChainError::MalformedDer(
            "invalid top-level Certificate layout",
        ));
    }
    let sig_alg = parse_sig_algorithm(der, outer_alg)?;
    let signature = decode_aligned_bit_string(der, outer_sig)?.to_vec();
    let (version, serial_el) = parse_version_and_serial(der, tbs)?;
    let serial = parse_positive_serial(der, serial_el)?;
    let inner_alg = read_der_elem(der, serial_el.end, tbs.end)?;
    if inner_alg.tlv(der) != outer_alg.tlv(der) {
        return Err(TlsChainError::MalformedDer(
            "TBS signature AlgorithmIdentifier disagrees with outer signatureAlgorithm",
        ));
    }
    let issuer = read_der_elem(der, inner_alg.end, tbs.end)?;
    let _ = parse_dn_cn(der, issuer)?;
    let validity = read_der_elem(der, issuer.end, tbs.end)?;
    let (not_before, not_after) = parse_validity(der, validity)?;
    let subject = read_der_elem(der, validity.end, tbs.end)?;
    let subject_cn = parse_dn_cn(der, subject)?;
    let spki = read_der_elem(der, subject.end, tbs.end)?;
    let public_key = parse_spki(der, spki)?;
    let exts = parse_trailing_tbs_exts(der, spki, tbs, version)?;
    Ok(X509Certificate {
        tbs_der: tbs.tlv(der).to_vec(),
        sig_alg,
        signature,
        version,
        serial,
        issuer_der: issuer.tlv(der).to_vec(),
        subject_der: subject.tlv(der).to_vec(),
        subject_cn,
        not_before,
        not_after,
        public_key,
        basic_constraints: exts.basic_constraints,
        key_usage: exts.key_usage,
        ext_key_usage: exts.ext_key_usage,
        dns_sans: exts.dns_sans,
        ip_sans: exts.ip_sans,
        fingerprint_sha256: sha256(der),
    })
}

fn parse_version_and_serial(buf: &[u8], tbs: DerElem) -> Result<(u8, DerElem), TlsChainError> {
    let first = read_der_elem(buf, tbs.content_start, tbs.end)?;
    if first.tag == der_tag::CTX_CONSTRUCTED_0 {
        let ver_el = read_der_elem(buf, first.content_start, first.end)?;
        let vb = ver_el.content(buf);
        if ver_el.tag != der_tag::INTEGER
            || ver_el.end != first.end
            || vb.len() != 1
            || !(1..=2).contains(&vb[0])
        {
            return Err(TlsChainError::MalformedDer("invalid X.509 version"));
        }
        let serial = read_der_elem(buf, first.end, tbs.end)?;
        Ok((vb[0], serial))
    } else {
        Ok((0, first))
    }
}

fn parse_validity(buf: &[u8], validity: DerElem) -> Result<(u64, u64), TlsChainError> {
    if validity.tag != der_tag::SEQUENCE {
        return Err(TlsChainError::MalformedDer("Validity not SEQUENCE"));
    }
    let nb_el = read_der_elem(buf, validity.content_start, validity.end)?;
    let na_el = read_der_elem(buf, nb_el.end, validity.end)?;
    if na_el.end != validity.end {
        return Err(TlsChainError::MalformedDer("trailing Validity fields"));
    }
    let nb = parse_der_time(buf, nb_el)?;
    let na = parse_der_time(buf, na_el)?;
    if na < nb {
        return Err(TlsChainError::MalformedDer("notAfter precedes notBefore"));
    }
    Ok((nb, na))
}

fn parse_dn_cn(buf: &[u8], name: DerElem) -> Result<Option<String>, TlsChainError> {
    if name.tag != der_tag::SEQUENCE {
        return Err(TlsChainError::MalformedDer("Name not SEQUENCE"));
    }
    let mut cn = None;
    let mut pos = name.content_start;
    while pos < name.end {
        let rdn = read_der_elem(buf, pos, name.end)?;
        pos = rdn.end;
        if rdn.tag != der_tag::SET || rdn.content_start == rdn.end {
            return Err(TlsChainError::MalformedDer("RDN not non-empty SET"));
        }
        let mut rpos = rdn.content_start;
        while rpos < rdn.end {
            let atv = read_der_elem(buf, rpos, rdn.end)?;
            rpos = atv.end;
            if atv.tag != der_tag::SEQUENCE {
                return Err(TlsChainError::MalformedDer("ATV not SEQUENCE"));
            }
            let oid = read_der_elem(buf, atv.content_start, atv.end)?;
            let val = read_der_elem(buf, oid.end, atv.end)?;
            if oid.tag != der_tag::OID || val.end != atv.end {
                return Err(TlsChainError::MalformedDer("malformed ATV"));
            }
            if oid.content(buf) == OID_COMMON_NAME {
                if !matches!(
                    val.tag,
                    der_tag::UTF8_STRING | der_tag::PRINTABLE_STRING | der_tag::IA5_STRING
                ) || val.content(buf).is_empty()
                {
                    return Err(TlsChainError::MalformedDer("invalid CommonName string"));
                }
                let s = std::str::from_utf8(val.content(buf))
                    .map_err(|_| TlsChainError::MalformedDer("non-UTF8 CommonName"))?;
                cn = Some(s.to_owned());
            }
        }
    }
    Ok(cn)
}

fn parse_spki(buf: &[u8], spki: DerElem) -> Result<RsaPublicKey, TlsChainError> {
    if spki.tag != der_tag::SEQUENCE {
        return Err(TlsChainError::MalformedDer("SPKI not SEQUENCE"));
    }
    let alg = read_der_elem(buf, spki.content_start, spki.end)?;
    let key_bits = read_der_elem(buf, alg.end, spki.end)?;
    if alg.tag != der_tag::SEQUENCE || key_bits.end != spki.end {
        return Err(TlsChainError::MalformedDer("malformed SPKI layout"));
    }
    let oid = read_der_elem(buf, alg.content_start, alg.end)?;
    if oid.tag != der_tag::OID {
        return Err(TlsChainError::MalformedDer("SPKI missing OID"));
    }
    let oid_bytes = oid.content(buf);
    if oid_bytes != OID_RSA_ENCRYPTION && oid_bytes != OID_RSA_PSS {
        return Err(TlsChainError::UnsupportedPublicKey(
            "only RSA SubjectPublicKeyInfo is supported",
        ));
    }
    let key_der = decode_aligned_bit_string(buf, key_bits)?;
    RsaPublicKey::from_der(key_der)
}

fn parse_trailing_tbs_exts(
    buf: &[u8],
    spki: DerElem,
    tbs: DerElem,
    version: u8,
) -> Result<ParsedExtensions, TlsChainError> {
    if spki.end == tbs.end {
        return Ok(ParsedExtensions::default());
    }
    let ext_el = read_der_elem(buf, spki.end, tbs.end)?;
    if version != 2 || ext_el.end != tbs.end {
        return Err(TlsChainError::MalformedDer(
            "extensions require X.509 v3 without trailing bytes",
        ));
    }
    parse_v3_extensions(buf, ext_el)
}
