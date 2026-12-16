//! RFC 5280 X.509 certificate chain validation and RFC 6125 hostname verification
//! with zero global state (`R9-02c/ring2-crypto`).
//!
//! Enforces strict canonical ASN.1 DER decoding, explicit [`TrustStore`] root
//! trust-anchor pinning, intermediate CA signature verification (`RSA-PSS-SHA256`
//! and `RSA-PKCS#1-v1.5-SHA256`), `BasicConstraints` (`cA: true`, `pathLenConstraint`),
//! `BasicConstraints` (`cA: true`, `pathLenConstraint`), `KeyUsage` (`keyCertSign`,
//! `digitalSignature`), `ExtendedKeyUsage` (`id-kp-serverAuth`), UTC validity windows,
//! and RFC 6125 DNS/IP SAN + single-label wildcard hostname matching.

#![forbid(unsafe_code)]

pub mod builder;
mod der;
mod ext;
pub mod hostname;
mod parse;
pub mod sig;
mod sig_mont;

use std::collections::{BTreeMap, BTreeSet};
use std::net::IpAddr;

use thiserror::Error;

use crate::tls_chain::hostname::verify_cert_hostname;
use crate::tls_chain::parse::parse_x509_der;
use crate::tls_chain::sig::verify_x509_signature;

pub use builder::{X509BuildParams, build_signed_x509_v3_der, build_signed_x509_v3_der_with_eku};
pub use der::MAX_CERT_DER_BYTES;
pub use ext::{OID_ANY_EXT_KEY_USAGE, OID_KP_CLIENT_AUTH, OID_KP_SERVER_AUTH};
pub use hostname::{is_valid_dns_hostname, match_dns_pattern};
pub use sig::{
    MAX_RSA_MODULUS_BYTES, MIN_RSA_MODULUS_BYTES, RsaPrivateKey, RsaPublicKey, X509SigAlg,
    ct_eq_bytes, rsa_pkcs1_sha256_sign, rsa_pkcs1_sha256_verify, rsa_pss_sha256_sign,
    rsa_pss_sha256_verify, tls13_server_cert_verify_input,
};

/// Maximum permitted certificate count in a presented X.509 chain (fail-closed ceiling).
pub const MAX_CHAIN_LEN: usize = 8;

/// Fail-closed rejection reason for X.509 DER parsing, CA chain verification, or hostname matching.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum TlsChainError {
    /// Input DER failed strict canonical ASN.1 structural or encoding rules.
    #[error("malformed X.509 DER: {0}")]
    MalformedDer(&'static str),
    /// Certificate uses a signature algorithm not supported by this verifier.
    #[error("unsupported X.509 signature algorithm")]
    UnsupportedSignatureAlgorithm,
    /// Certificate embeds an unsupported or out-of-range public key.
    #[error("unsupported X.509 public key: {0}")]
    UnsupportedPublicKey(&'static str),
    /// Certificate contains an unrecognized extension marked `critical`.
    #[error("unrecognized critical X.509 extension")]
    UnsupportedCriticalExtension,
    /// Certificate chain was empty.
    #[error("empty X.509 certificate chain")]
    EmptyChain,
    /// Certificate chain exceeded [`MAX_CHAIN_LEN`].
    #[error("X.509 certificate chain length {len} exceeds maximum {max}")]
    ChainTooLong {
        /// Presented chain length.
        len: usize,
        /// Configured ceiling.
        max: usize,
    },
    /// Certificate is not yet valid at `now_utc`.
    #[error("certificate not yet valid (notBefore={not_before}, now={now})")]
    NotYetValid {
        /// Certificate `notBefore` UTC timestamp (`YYYYMMDDhhmmss`).
        not_before: u64,
        /// Verification clock timestamp (`YYYYMMDDhhmmss`).
        now: u64,
    },
    /// Certificate has expired at `now_utc`.
    #[error("certificate expired (notAfter={not_after}, now={now})")]
    Expired {
        /// Certificate `notAfter` UTC timestamp (`YYYYMMDDhhmmss`).
        not_after: u64,
        /// Verification clock timestamp (`YYYYMMDDhhmmss`).
        now: u64,
    },
    /// Leaf certificate failed RFC 6125 hostname / SAN verification.
    #[error("certificate does not match expected host `{expected}`")]
    HostnameMismatch {
        /// Expected DNS hostname or IP literal.
        expected: String,
    },
    /// Leaf certificate's `KeyUsage` extension omits `digitalSignature`.
    #[error("leaf certificate KeyUsage omits digitalSignature")]
    MissingLeafDigitalSignature,
    /// Certificate's `ExtendedKeyUsage` extension does not permit TLS server authentication.
    #[error("certificate ExtendedKeyUsage does not permit TLS server authentication")]
    InvalidExtendedKeyUsage,
    /// Issuing CA certificate lacks `BasicConstraints` with `cA: true`.
    #[error("issuer certificate missing BasicConstraints cA=true")]
    MissingBasicConstraintsCa,
    /// Issuing CA certificate lacks `KeyUsage` with `keyCertSign`.
    #[error("issuer certificate missing KeyUsage keyCertSign")]
    MissingKeyCertSign,
    /// Intermediate CA count below an issuing CA exceeded its `pathLenConstraint`.
    #[error("CA pathLenConstraint {max_len} exceeded by {intermediates_below} intermediate(s)")]
    PathLenExceeded {
        /// Declared maximum intermediate CA depth.
        max_len: u32,
        /// Actual intermediate CAs below this issuer.
        intermediates_below: usize,
    },
    /// Child certificate's issuer DN disagrees with its parent's subject DN.
    #[error("certificate issuer DN does not match parent subject DN")]
    IssuerMismatch,
    /// Cryptographic signature over `TBSCertificate` failed verification.
    #[error("X.509 certificate signature verification failed")]
    InvalidSignature,
    /// Chain did not terminate at any root anchor pinned in [`TrustStore`].
    #[error("certificate chain does not terminate at a trusted root anchor")]
    UntrustedRoot,
    /// Presented chain contained extraneous trailing certificates past a trusted root.
    #[error("extraneous trailing certificate(s) after trusted root anchor")]
    TrailingCertificatesAfterRoot,
}

/// Decoded X.509 `BasicConstraints` extension (`2.5.29.19`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BasicConstraints {
    /// `true` iff the certificate is authorized to act as a Certification Authority.
    pub is_ca: bool,
    /// Optional RFC 5280 maximum number of non-self-issued intermediate CAs below this CA.
    pub path_len_constraint: Option<u32>,
}

/// Decoded X.509 `KeyUsage` extension bitmask (`2.5.29.15`, MSB-first RFC 5280 bit numbering).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct KeyUsage(u8);

impl KeyUsage {
    /// Bit 0 (`0x80`): `digitalSignature`.
    pub const DIGITAL_SIGNATURE: u8 = 0x80;
    /// Bit 5 (`0x04`): `keyCertSign`.
    pub const KEY_CERT_SIGN: u8 = 0x04;
    /// Bit 6 (`0x02`): `cRLSign`.
    pub const CRL_SIGN: u8 = 0x02;

    /// Constructs a [`KeyUsage`] from raw RFC 5280 first-octet bitflags.
    #[must_use]
    pub const fn from_raw_bits(bits: u8) -> Self {
        Self(bits)
    }

    /// Returns the raw first-octet bitflags.
    #[must_use]
    pub const fn raw_bits(self) -> u8 {
        self.0
    }

    /// Returns `true` iff `digitalSignature` (bit 0) is set.
    #[must_use]
    pub const fn digital_signature(self) -> bool {
        (self.0 & Self::DIGITAL_SIGNATURE) != 0
    }

    /// Returns `true` iff `keyCertSign` (bit 5) is set.
    #[must_use]
    pub const fn key_cert_sign(self) -> bool {
        (self.0 & Self::KEY_CERT_SIGN) != 0
    }

    /// Returns `true` iff `cRLSign` (bit 6) is set.
    #[must_use]
    pub const fn crl_sign(self) -> bool {
        (self.0 & Self::CRL_SIGN) != 0
    }
}

/// Decoded X.509 `ExtendedKeyUsage` extension (`2.5.29.37`, RFC 5280 §4.2.1.12).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ExtKeyUsage {
    /// `true` iff the `ExtendedKeyUsage` extension was marked `critical`.
    pub critical: bool,
    /// `true` iff `id-kp-serverAuth` (`1.3.6.1.5.5.7.3.1`) is present.
    pub server_auth: bool,
    /// `true` iff `id-kp-clientAuth` (`1.3.6.1.5.5.7.3.2`) is present.
    pub client_auth: bool,
    /// `true` iff `anyExtendedKeyUsage` (`2.5.29.37.0`) is present.
    pub any_extended_key_usage: bool,
}

/// Parsed, canonical DER-validated X.509 certificate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct X509Certificate {
    /// Exact raw DER `TBSCertificate` bytes signed by the issuer.
    pub tbs_der: Vec<u8>,
    /// Verified matching inner/outer certificate signature algorithm.
    pub sig_alg: X509SigAlg,
    /// Raw signature octets extracted from the outer `BIT STRING`.
    pub signature: Vec<u8>,
    /// X.509 version (`0` = v1, `1` = v2, `2` = v3).
    pub version: u8,
    /// Positive serial number octets (`1..=20` bytes).
    pub serial: Vec<u8>,
    /// Exact raw DER `issuer` Name TLV bytes.
    pub issuer_der: Vec<u8>,
    /// Exact raw DER `subject` Name TLV bytes.
    pub subject_der: Vec<u8>,
    /// Extracted subject Common Name (`CN`), if present.
    pub subject_cn: Option<String>,
    /// Validity start timestamp (`YYYYMMDDhhmmss` UTC).
    pub not_before: u64,
    /// Validity end timestamp (`YYYYMMDDhhmmss` UTC).
    pub not_after: u64,
    /// Subject RSA public key (`2048..=4096` bits).
    pub public_key: RsaPublicKey,
    /// Decoded `BasicConstraints` extension, if present.
    pub basic_constraints: Option<BasicConstraints>,
    /// Decoded `KeyUsage` extension, if present.
    pub key_usage: Option<KeyUsage>,
    /// Decoded `ExtendedKeyUsage` extension, if present.
    pub ext_key_usage: Option<ExtKeyUsage>,
    /// Decoded DNS `SubjectAltName` entries.
    pub dns_sans: Vec<String>,
    /// Decoded IP `SubjectAltName` entries.
    pub ip_sans: Vec<IpAddr>,
    /// SHA-256 fingerprint of the complete DER certificate.
    pub fingerprint_sha256: [u8; 32],
}

impl X509Certificate {
    /// Parses and strictly validates one DER-encoded X.509 certificate.
    pub fn from_der(der: &[u8]) -> Result<Self, TlsChainError> {
        parse_x509_der(der)
    }

    /// Checks whether `now_utc` lies within `[self.not_before, self.not_after]`.
    pub fn check_validity(&self, now_utc: u64) -> Result<(), TlsChainError> {
        if now_utc < self.not_before {
            return Err(TlsChainError::NotYetValid {
                not_before: self.not_before,
                now: now_utc,
            });
        }
        if now_utc > self.not_after {
            return Err(TlsChainError::Expired {
                not_after: self.not_after,
                now: now_utc,
            });
        }
        Ok(())
    }
}

/// Explicit, zero-global-state trust-anchor store holding pinned root CA certificates.
#[derive(Clone, Debug, Default)]
pub struct TrustStore {
    by_subject: BTreeMap<Vec<u8>, Vec<X509Certificate>>,
    pinned_fingerprints: BTreeSet<[u8; 32]>,
}

impl TrustStore {
    /// Creates an empty trust-anchor store (trusts nothing by default).
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Parses, self-verifies, and pins a root CA certificate DER into this store.
    pub fn add_root_der(&mut self, der: &[u8]) -> Result<[u8; 32], TlsChainError> {
        let cert = X509Certificate::from_der(der)?;
        if cert.issuer_der != cert.subject_der {
            return Err(TlsChainError::IssuerMismatch);
        }
        check_ca_constraints(&cert, 0)?;
        if !verify_x509_signature(
            cert.sig_alg,
            &cert.public_key,
            &cert.tbs_der,
            &cert.signature,
        ) {
            return Err(TlsChainError::InvalidSignature);
        }
        let fp = cert.fingerprint_sha256;
        if self.pinned_fingerprints.insert(fp) {
            self.by_subject
                .entry(cert.subject_der.clone())
                .or_default()
                .push(cert);
        }
        Ok(fp)
    }

    /// Returns `true` iff `fingerprint` matches a pinned root CA in this store.
    #[must_use]
    pub fn contains_fingerprint(&self, fingerprint: &[u8; 32]) -> bool {
        self.pinned_fingerprints.contains(fingerprint)
    }

    /// Returns the number of pinned root CA certificates.
    #[must_use]
    pub fn len(&self) -> usize {
        self.pinned_fingerprints.len()
    }

    /// Returns `true` iff no root trust anchors are pinned.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.pinned_fingerprints.is_empty()
    }

    fn roots_for_subject(&self, subject_der: &[u8]) -> &[X509Certificate] {
        self.by_subject.get(subject_der).map_or(&[], Vec::as_slice)
    }
}

/// Verified certificate chain summary returned by [`verify_certificate_chain`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedChain {
    /// Verified end-entity leaf certificate.
    pub leaf: X509Certificate,
    /// Number of verified signature links (`1` for leaf->root, `2` for leaf->inter->root, etc.).
    pub verified_links: usize,
    /// SHA-256 fingerprint of the pinned trust anchor that terminated the chain.
    pub anchor_fingerprint: [u8; 32],
}

fn check_ca_constraints(
    ca: &X509Certificate,
    intermediates_below: usize,
) -> Result<(), TlsChainError> {
    let bc = ca
        .basic_constraints
        .ok_or(TlsChainError::MissingBasicConstraintsCa)?;
    if !bc.is_ca {
        return Err(TlsChainError::MissingBasicConstraintsCa);
    }
    let ku = ca.key_usage.ok_or(TlsChainError::MissingKeyCertSign)?;
    if !ku.key_cert_sign() {
        return Err(TlsChainError::MissingKeyCertSign);
    }
    if let Some(max_len) = bc.path_len_constraint
        && intermediates_below > max_len as usize
    {
        return Err(TlsChainError::PathLenExceeded {
            max_len,
            intermediates_below,
        });
    }
    if let Some(eku) = ca.ext_key_usage
        && !(eku.server_auth || (!eku.critical && eku.any_extended_key_usage))
    {
        return Err(TlsChainError::InvalidExtendedKeyUsage);
    }
    Ok(())
}

fn verify_issuer_link(
    child: &X509Certificate,
    issuer: &X509Certificate,
    now_utc: u64,
    intermediates_below: usize,
) -> Result<(), TlsChainError> {
    if child.issuer_der != issuer.subject_der {
        return Err(TlsChainError::IssuerMismatch);
    }
    issuer.check_validity(now_utc)?;
    check_ca_constraints(issuer, intermediates_below)?;
    if !verify_x509_signature(
        child.sig_alg,
        &issuer.public_key,
        &child.tbs_der,
        &child.signature,
    ) {
        return Err(TlsChainError::InvalidSignature);
    }
    Ok(())
}

/// Performs full RFC 5280 certificate chain validation and RFC 6125 hostname matching.
///
/// `chain_der` MUST place the end-entity leaf certificate first (`chain_der[0]`), followed
/// by intermediate CAs in issuing order (`leaf -> inter_1 -> ...`), optionally terminating
/// with the pinned root certificate.
pub fn verify_certificate_chain(
    chain_der: &[&[u8]],
    trust_store: &TrustStore,
    expected_host: &str,
    now_utc: u64,
) -> Result<VerifiedChain, TlsChainError> {
    if chain_der.is_empty() {
        return Err(TlsChainError::EmptyChain);
    }
    if chain_der.len() > MAX_CHAIN_LEN {
        return Err(TlsChainError::ChainTooLong {
            len: chain_der.len(),
            max: MAX_CHAIN_LEN,
        });
    }
    let mut certs = Vec::with_capacity(chain_der.len());
    for &der in chain_der {
        certs.push(X509Certificate::from_der(der)?);
    }
    let leaf = &certs[0];
    leaf.check_validity(now_utc)?;
    if let Some(ku) = leaf.key_usage
        && !ku.digital_signature()
    {
        return Err(TlsChainError::MissingLeafDigitalSignature);
    }
    if let Some(eku) = leaf.ext_key_usage
        && !eku.server_auth
    {
        return Err(TlsChainError::InvalidExtendedKeyUsage);
    }
    verify_cert_hostname(
        &leaf.dns_sans,
        &leaf.ip_sans,
        leaf.subject_cn.as_deref(),
        expected_host,
    )?;
    let (verified_links, anchor_fingerprint) = verify_chain_links(&certs, trust_store, now_utc)?;
    Ok(VerifiedChain {
        leaf: certs.swap_remove(0),
        verified_links,
        anchor_fingerprint,
    })
}

fn verify_chain_links(
    certs: &[X509Certificate],
    trust_store: &TrustStore,
    now_utc: u64,
) -> Result<(usize, [u8; 32]), TlsChainError> {
    let mut links = 0usize;
    for i in 0..certs.len().saturating_sub(1) {
        let child = &certs[i];
        let parent = &certs[i + 1];
        verify_issuer_link(child, parent, now_utc, i)?;
        links += 1;
        if trust_store.contains_fingerprint(&parent.fingerprint_sha256) {
            if i + 1 != certs.len() - 1 {
                return Err(TlsChainError::TrailingCertificatesAfterRoot);
            }
            return Ok((links, parent.fingerprint_sha256));
        }
    }
    let top = &certs[certs.len() - 1];
    let intermediates_below = certs.len() - 1;
    let candidates = trust_store.roots_for_subject(&top.issuer_der);
    if candidates.is_empty() {
        return Err(TlsChainError::UntrustedRoot);
    }
    let mut last_err = TlsChainError::UntrustedRoot;
    for root in candidates {
        match verify_issuer_link(top, root, now_utc, intermediates_below) {
            Ok(()) => return Ok((links + 1, root.fingerprint_sha256)),
            Err(err) => last_err = err,
        }
    }
    Err(last_err)
}

#[cfg(test)]
mod cov_tests;
#[cfg(test)]
mod cov_tests_ext;
#[cfg(test)]
mod cov_tests_ext2;
