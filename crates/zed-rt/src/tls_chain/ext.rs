//! X.509 v3 extension and `AlgorithmIdentifier` DER parsers (`BasicConstraints`,
//! `KeyUsage`, `ExtendedKeyUsage`, `SubjectAltName`, and `RSASSA-PSS-params`)
//! (`R9-02c/ring2-crypto`).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};

use crate::tls_chain::der::{DerElem, der_tag, read_der_elem, validate_oid_content};
use crate::tls_chain::sig::{OID_MGF1, OID_RSA_PKCS1_SHA256, OID_RSA_PSS, OID_SHA256, X509SigAlg};
use crate::tls_chain::{BasicConstraints, ExtKeyUsage, KeyUsage, TlsChainError};

const OID_KEY_USAGE: &[u8] = &[85, 29, 15];
const OID_SAN: &[u8] = &[85, 29, 17];
const OID_BASIC_CONSTRAINTS: &[u8] = &[85, 29, 19];
const OID_SUBJECT_KEY_ID: &[u8] = &[85, 29, 14];
const OID_AUTH_KEY_ID: &[u8] = &[85, 29, 35];
const OID_EXT_KEY_USAGE: &[u8] = &[85, 29, 37];

/// OID `1.3.6.1.5.5.7.3.1` (`id-kp-serverAuth`).
pub const OID_KP_SERVER_AUTH: &[u8] = &[43, 6, 1, 5, 5, 7, 3, 1];
/// OID `1.3.6.1.5.5.7.3.2` (`id-kp-clientAuth`).
pub const OID_KP_CLIENT_AUTH: &[u8] = &[43, 6, 1, 5, 5, 7, 3, 2];
/// OID `2.5.29.37.0` (`anyExtendedKeyUsage`).
pub const OID_ANY_EXT_KEY_USAGE: &[u8] = &[85, 29, 37, 0];

/// Decoded X.509 v3 extensions relevant to RFC 5280 chain and RFC 6125 hostname validation.
#[derive(Clone, Debug, Default)]
pub(crate) struct ParsedExtensions {
    pub basic_constraints: Option<BasicConstraints>,
    pub key_usage: Option<KeyUsage>,
    pub ext_key_usage: Option<ExtKeyUsage>,
    pub dns_sans: Vec<String>,
    pub ip_sans: Vec<IpAddr>,
}

/// Parses an X.509 `AlgorithmIdentifier` into a supported [`X509SigAlg`].
pub(crate) fn parse_sig_algorithm(buf: &[u8], alg: DerElem) -> Result<X509SigAlg, TlsChainError> {
    if alg.tag != der_tag::SEQUENCE {
        return Err(TlsChainError::MalformedDer(
            "AlgorithmIdentifier not SEQUENCE",
        ));
    }
    let oid = read_der_elem(buf, alg.content_start, alg.end)?;
    if oid.tag != der_tag::OID {
        return Err(TlsChainError::MalformedDer(
            "AlgorithmIdentifier missing OID",
        ));
    }
    let oid_bytes = oid.content(buf);
    if oid_bytes == OID_RSA_PKCS1_SHA256 {
        if oid.end != alg.end {
            let param = read_der_elem(buf, oid.end, alg.end)?;
            if param.tag != der_tag::NULL || param.end != alg.end {
                return Err(TlsChainError::MalformedDer(
                    "invalid sha256WithRSAEncryption parameters",
                ));
            }
        }
        return Ok(X509SigAlg::RsaPkcs1Sha256);
    }
    if oid_bytes == OID_RSA_PSS {
        if oid.end == alg.end {
            return Err(TlsChainError::UnsupportedSignatureAlgorithm);
        }
        let params = read_der_elem(buf, oid.end, alg.end)?;
        if params.end != alg.end {
            return Err(TlsChainError::MalformedDer("trailing RSASSA-PSS params"));
        }
        validate_rsa_pss_sha256_params(buf, params)?;
        return Ok(X509SigAlg::RsaPssSha256);
    }
    Err(TlsChainError::UnsupportedSignatureAlgorithm)
}

fn validate_sha256_alg_id(buf: &[u8], alg: DerElem) -> Result<(), TlsChainError> {
    if alg.tag != der_tag::SEQUENCE {
        return Err(TlsChainError::UnsupportedSignatureAlgorithm);
    }
    let oid = read_der_elem(buf, alg.content_start, alg.end)?;
    if oid.tag != der_tag::OID || oid.content(buf) != OID_SHA256 {
        return Err(TlsChainError::UnsupportedSignatureAlgorithm);
    }
    if oid.end != alg.end {
        let p = read_der_elem(buf, oid.end, alg.end)?;
        if p.tag != der_tag::NULL || p.end != alg.end {
            return Err(TlsChainError::UnsupportedSignatureAlgorithm);
        }
    }
    Ok(())
}

fn validate_rsa_pss_sha256_params(buf: &[u8], seq: DerElem) -> Result<(), TlsChainError> {
    if seq.tag != der_tag::SEQUENCE {
        return Err(TlsChainError::UnsupportedSignatureAlgorithm);
    }
    let mut pos = seq.content_start;
    let mut has_hash = false;
    let mut has_mgf = false;
    let mut salt_ok = false;
    while pos < seq.end {
        let field = read_der_elem(buf, pos, seq.end)?;
        pos = field.end;
        match field.tag {
            0xa0 => {
                let inner = read_der_elem(buf, field.content_start, field.end)?;
                if inner.end != field.end {
                    return Err(TlsChainError::UnsupportedSignatureAlgorithm);
                }
                validate_sha256_alg_id(buf, inner)?;
                has_hash = true;
            }
            0xa1 => {
                let mgf = read_der_elem(buf, field.content_start, field.end)?;
                if mgf.tag != der_tag::SEQUENCE || mgf.end != field.end {
                    return Err(TlsChainError::UnsupportedSignatureAlgorithm);
                }
                let mgf_oid = read_der_elem(buf, mgf.content_start, mgf.end)?;
                let mgf_hash = read_der_elem(buf, mgf_oid.end, mgf.end)?;
                if mgf_oid.tag != der_tag::OID
                    || mgf_oid.content(buf) != OID_MGF1
                    || mgf_hash.end != mgf.end
                {
                    return Err(TlsChainError::UnsupportedSignatureAlgorithm);
                }
                validate_sha256_alg_id(buf, mgf_hash)?;
                has_mgf = true;
            }
            0xa2 => {
                let salt = read_der_elem(buf, field.content_start, field.end)?;
                if salt.tag != der_tag::INTEGER
                    || salt.end != field.end
                    || salt.content(buf) != [32u8]
                {
                    return Err(TlsChainError::UnsupportedSignatureAlgorithm);
                }
                salt_ok = true;
            }
            0xa3 => {
                let tr = read_der_elem(buf, field.content_start, field.end)?;
                if tr.tag != der_tag::INTEGER || tr.end != field.end || tr.content(buf) != [1u8] {
                    return Err(TlsChainError::UnsupportedSignatureAlgorithm);
                }
            }
            _ => return Err(TlsChainError::UnsupportedSignatureAlgorithm),
        }
    }
    if has_hash && has_mgf && salt_ok {
        Ok(())
    } else {
        Err(TlsChainError::UnsupportedSignatureAlgorithm)
    }
}

/// Parses an X.509 v3 `[3] EXPLICIT Extensions` wrapper cleanly and rejects duplicate OIDs
/// or unrecognized critical extensions.
pub(crate) fn parse_v3_extensions(
    buf: &[u8],
    wrapper: DerElem,
) -> Result<ParsedExtensions, TlsChainError> {
    if wrapper.tag != der_tag::CTX_CONSTRUCTED_3 {
        return Err(TlsChainError::MalformedDer("expected [3] extensions tag"));
    }
    let seq = read_der_elem(buf, wrapper.content_start, wrapper.end)?;
    if seq.tag != der_tag::SEQUENCE || seq.end != wrapper.end || seq.content_start == seq.end {
        return Err(TlsChainError::MalformedDer("invalid extensions SEQUENCE"));
    }
    let mut out = ParsedExtensions::default();
    let mut seen: BTreeSet<&[u8]> = BTreeSet::new();
    let mut pos = seq.content_start;
    while pos < seq.end {
        let ext = read_der_elem(buf, pos, seq.end)?;
        pos = ext.end;
        parse_single_extension(buf, ext, &mut seen, &mut out)?;
    }
    Ok(out)
}

fn parse_single_extension<'a>(
    buf: &'a [u8],
    ext: DerElem,
    seen: &mut BTreeSet<&'a [u8]>,
    out: &mut ParsedExtensions,
) -> Result<(), TlsChainError> {
    if ext.tag != der_tag::SEQUENCE {
        return Err(TlsChainError::MalformedDer("extension not SEQUENCE"));
    }
    let oid = read_der_elem(buf, ext.content_start, ext.end)?;
    if oid.tag != der_tag::OID {
        return Err(TlsChainError::MalformedDer("extension missing OID"));
    }
    let oid_bytes = oid.content(buf);
    if !seen.insert(oid_bytes) {
        return Err(TlsChainError::MalformedDer("duplicate X.509 extension OID"));
    }
    let next = read_der_elem(buf, oid.end, ext.end)?;
    let (critical, val) = if next.tag == der_tag::BOOLEAN {
        let b = next.content(buf);
        if b.len() != 1 || b[0] != 0xff {
            return Err(TlsChainError::MalformedDer(
                "non-canonical extension critical flag",
            ));
        }
        (true, read_der_elem(buf, next.end, ext.end)?)
    } else {
        (false, next)
    };
    if val.tag != der_tag::OCTET_STRING || val.end != ext.end {
        return Err(TlsChainError::MalformedDer(
            "extension value not OCTET STRING",
        ));
    }
    let inner = val.content(buf);
    match oid_bytes {
        OID_BASIC_CONSTRAINTS => out.basic_constraints = Some(parse_basic_constraints(inner)?),
        OID_KEY_USAGE => out.key_usage = Some(parse_key_usage(inner)?),
        OID_EXT_KEY_USAGE => out.ext_key_usage = Some(parse_ext_key_usage(inner, critical)?),
        OID_SAN => parse_san(inner, &mut out.dns_sans, &mut out.ip_sans)?,
        OID_SUBJECT_KEY_ID | OID_AUTH_KEY_ID => {}
        _ if critical => return Err(TlsChainError::UnsupportedCriticalExtension),
        _ => {}
    }
    Ok(())
}

fn parse_basic_constraints(inner: &[u8]) -> Result<BasicConstraints, TlsChainError> {
    let seq = read_der_elem(inner, 0, inner.len())?;
    if seq.tag != der_tag::SEQUENCE || seq.end != inner.len() {
        return Err(TlsChainError::MalformedDer("BasicConstraints not SEQUENCE"));
    }
    if seq.content_start == seq.end {
        return Ok(BasicConstraints {
            is_ca: false,
            path_len_constraint: None,
        });
    }
    let first = read_der_elem(inner, seq.content_start, seq.end)?;
    let (is_ca, next_pos) = if first.tag == der_tag::BOOLEAN {
        let b = first.content(inner);
        if b.len() != 1 || (b[0] != 0x00 && b[0] != 0xff) {
            return Err(TlsChainError::MalformedDer("invalid BasicConstraints cA"));
        }
        (b[0] == 0xff, first.end)
    } else {
        (false, seq.content_start)
    };
    let path_len_constraint = if next_pos < seq.end {
        if !is_ca {
            return Err(TlsChainError::MalformedDer(
                "pathLenConstraint set on non-CA certificate",
            ));
        }
        let pl_el = read_der_elem(inner, next_pos, seq.end)?;
        if pl_el.tag != der_tag::INTEGER || pl_el.end != seq.end {
            return Err(TlsChainError::MalformedDer(
                "invalid BasicConstraints pathLenConstraint",
            ));
        }
        Some(parse_u32_der_int(pl_el.content(inner))?)
    } else {
        None
    };
    Ok(BasicConstraints {
        is_ca,
        path_len_constraint,
    })
}

fn parse_u32_der_int(bytes: &[u8]) -> Result<u32, TlsChainError> {
    if bytes.is_empty() || bytes[0] >= 0x80 || bytes.len() > 5 {
        return Err(TlsChainError::MalformedDer("invalid non-negative u32 int"));
    }
    let mut acc = 0u64;
    for &b in bytes {
        acc = (acc << 8) | u64::from(b);
    }
    u32::try_from(acc).map_err(|_| TlsChainError::MalformedDer("pathLenConstraint overflow"))
}

fn parse_key_usage(inner: &[u8]) -> Result<KeyUsage, TlsChainError> {
    let bs = read_der_elem(inner, 0, inner.len())?;
    if bs.tag != der_tag::BIT_STRING || bs.end != inner.len() {
        return Err(TlsChainError::MalformedDer("KeyUsage not BIT STRING"));
    }
    let body = bs.content(inner);
    if body.is_empty() || body[0] > 7 {
        return Err(TlsChainError::MalformedDer("invalid KeyUsage BIT STRING"));
    }
    let bits = body.get(1).copied().unwrap_or(0);
    Ok(KeyUsage::from_raw_bits(bits))
}

fn parse_ext_key_usage(inner: &[u8], critical: bool) -> Result<ExtKeyUsage, TlsChainError> {
    let seq = read_der_elem(inner, 0, inner.len())?;
    if seq.tag != der_tag::SEQUENCE || seq.end != inner.len() || seq.content_start == seq.end {
        return Err(TlsChainError::MalformedDer(
            "ExtKeyUsage not non-empty SEQUENCE",
        ));
    }
    let mut eku = ExtKeyUsage {
        critical,
        server_auth: false,
        client_auth: false,
        any_extended_key_usage: false,
    };
    let mut pos = seq.content_start;
    while pos < seq.end {
        let kp = read_der_elem(inner, pos, seq.end)?;
        pos = kp.end;
        if kp.tag != der_tag::OID {
            return Err(TlsChainError::MalformedDer("ExtKeyUsage element not OID"));
        }
        let oid = kp.content(inner);
        validate_oid_content(oid)?;
        if oid == OID_KP_SERVER_AUTH {
            eku.server_auth = true;
        } else if oid == OID_KP_CLIENT_AUTH {
            eku.client_auth = true;
        } else if oid == OID_ANY_EXT_KEY_USAGE {
            eku.any_extended_key_usage = true;
        }
    }
    Ok(eku)
}

fn parse_san(
    inner: &[u8],
    dns_out: &mut Vec<String>,
    ip_out: &mut Vec<IpAddr>,
) -> Result<(), TlsChainError> {
    let seq = read_der_elem(inner, 0, inner.len())?;
    if seq.tag != der_tag::SEQUENCE || seq.end != inner.len() || seq.content_start == seq.end {
        return Err(TlsChainError::MalformedDer("SAN not non-empty SEQUENCE"));
    }
    let mut pos = seq.content_start;
    while pos < seq.end {
        let gn = read_der_elem(inner, pos, seq.end)?;
        pos = gn.end;
        let data = gn.content(inner);
        if data.is_empty() {
            return Err(TlsChainError::MalformedDer("empty SAN GeneralName"));
        }
        match gn.tag {
            der_tag::CTX_DNS_NAME => {
                if !data.iter().all(|&b| (1..=127).contains(&b)) {
                    return Err(TlsChainError::MalformedDer("non-ASCII DNS SAN"));
                }
                let s: String = data.iter().map(|&b| char::from(b)).collect();
                dns_out.push(s);
            }
            der_tag::CTX_IP_ADDR => match data.len() {
                4 => {
                    let mut oct = [0u8; 4];
                    oct.copy_from_slice(data);
                    ip_out.push(IpAddr::V4(Ipv4Addr::from(oct)));
                }
                16 => {
                    let mut oct = [0u8; 16];
                    oct.copy_from_slice(data);
                    ip_out.push(IpAddr::V6(Ipv6Addr::from(oct)));
                }
                _ => return Err(TlsChainError::MalformedDer("invalid IP SAN length")),
            },
            0x81 | 0x86 => {
                if !data.iter().all(|&b| (1..=127).contains(&b)) {
                    return Err(TlsChainError::MalformedDer("invalid IA5 GeneralName"));
                }
            }
            0x88 | 0xa0 | 0xa3..=0xa5 => {}
            _ => return Err(TlsChainError::MalformedDer("unsupported SAN GeneralName")),
        }
    }
    Ok(())
}
