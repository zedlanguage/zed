//! RSA-PSS-SHA256 (`rsa_pss_rsae_sha256`, OID `1.2.840.113549.1.1.10`) and
//! RSA-PKCS#1-v1.5-SHA256 (`sha256WithRSAEncryption`, OID `1.2.840.113549.1.1.11`)
//! verification and signing built purely on `crate::codec_archive::sha256` and
//! Montgomery modular exponentiation (`R9-02c/ring2-crypto`).

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use crate::codec_archive::sha256;
use crate::tls_chain::TlsChainError;
use crate::tls_chain::der::{der_int_unsigned, der_seq, der_tag, read_der_elem};

/// OID `1.2.840.113549.1.1.1` (`rsaEncryption`).
pub(crate) const OID_RSA_ENCRYPTION: &[u8] = &[42, 134, 72, 134, 247, 13, 1, 1, 1];
/// OID `1.2.840.113549.1.1.10` (`id-RSASSA-PSS`).
pub(crate) const OID_RSA_PSS: &[u8] = &[42, 134, 72, 134, 247, 13, 1, 1, 10];
/// OID `1.2.840.113549.1.1.11` (`sha256WithRSAEncryption`).
pub(crate) const OID_RSA_PKCS1_SHA256: &[u8] = &[42, 134, 72, 134, 247, 13, 1, 1, 11];
/// OID `2.16.840.1.101.3.4.2.1` (`id-sha256`).
pub(crate) const OID_SHA256: &[u8] = &[96, 134, 72, 1, 101, 3, 4, 2, 1];
/// OID `1.2.840.113549.1.1.8` (`id-mgf1`).
pub(crate) const OID_MGF1: &[u8] = &[42, 134, 72, 134, 247, 13, 1, 1, 8];

/// RFC 8017 §9.2 ASN.1 DER `DigestInfo` prefix for SHA-256.
const PKCS1_SHA256_PREFIX: &[u8; 19] = &[
    0x30, 0x31, 0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02, 0x01, 0x05,
    0x00, 0x04, 0x20,
];

/// Minimum accepted RSA modulus width in bytes (`2048` bits).
pub const MIN_RSA_MODULUS_BYTES: usize = 256;
/// Maximum accepted RSA modulus width in bytes (`4096` bits).
pub const MAX_RSA_MODULUS_BYTES: usize = 512;

/// Supported X.509 certificate signature algorithms backed by repo crypto primitives.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum X509SigAlg {
    /// `RSASSA-PSS` with SHA-256, MGF1-SHA256, and 32-byte salt (`1.2.840.113549.1.1.10`).
    RsaPssSha256,
    /// `sha256WithRSAEncryption` PKCS#1 v1.5 (`1.2.840.113549.1.1.11`).
    RsaPkcs1Sha256,
}

/// Validated RSA public key (`2048..=4096` bits, odd modulus, odd exponent `>= 3`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RsaPublicKey {
    /// Big-endian modulus bytes (`256..=512` bytes, MSB `>= 0x80`, LSB odd).
    modulus_be: Vec<u8>,
    /// Big-endian public exponent bytes (odd, `>= 3`, `< modulus`).
    exponent_be: Vec<u8>,
}

impl RsaPublicKey {
    /// Validates and constructs an [`RsaPublicKey`] from big-endian `(modulus, exponent)`.
    pub fn from_be_bytes(modulus_be: &[u8], exponent_be: &[u8]) -> Result<Self, TlsChainError> {
        let m = strip_leading_zeros(modulus_be);
        let e = strip_leading_zeros(exponent_be);
        if !(MIN_RSA_MODULUS_BYTES..=MAX_RSA_MODULUS_BYTES).contains(&m.len())
            || (m[0] & 0x80) == 0
            || (m[m.len() - 1] & 1) == 0
        {
            return Err(TlsChainError::UnsupportedPublicKey(
                "RSA modulus must be 2048..=4096 bits, odd, with top bit set",
            ));
        }
        if e.is_empty() || e.len() > 8 || (e[e.len() - 1] & 1) == 0 || (e.len() == 1 && e[0] < 3) {
            return Err(TlsChainError::UnsupportedPublicKey(
                "RSA public exponent must be an odd integer >= 3",
            ));
        }
        Ok(Self {
            modulus_be: m.to_vec(),
            exponent_be: e.to_vec(),
        })
    }

    /// Parses a DER-encoded `RSAPublicKey ::= SEQUENCE { modulus INTEGER, publicExponent INTEGER }`.
    pub fn from_der(der: &[u8]) -> Result<Self, TlsChainError> {
        let seq = read_der_elem(der, 0, der.len())?;
        if seq.tag != der_tag::SEQUENCE || seq.end != der.len() {
            return Err(TlsChainError::MalformedDer("RSAPublicKey is not SEQUENCE"));
        }
        let n_el = read_der_elem(der, seq.content_start, seq.end)?;
        let e_el = read_der_elem(der, n_el.end, seq.end)?;
        if n_el.tag != der_tag::INTEGER || e_el.tag != der_tag::INTEGER || e_el.end != seq.end {
            return Err(TlsChainError::MalformedDer("malformed RSAPublicKey fields"));
        }
        let n_raw = n_el.content(der);
        let e_raw = e_el.content(der);
        if n_raw.is_empty() || e_raw.is_empty() || n_raw[0] >= 0x80 || e_raw[0] >= 0x80 {
            return Err(TlsChainError::MalformedDer("negative RSAPublicKey integer"));
        }
        Self::from_be_bytes(n_raw, e_raw)
    }

    /// Encodes this key as canonical DER `RSAPublicKey`.
    #[must_use]
    pub fn to_der(&self) -> Vec<u8> {
        let n_der = der_int_unsigned(&self.modulus_be);
        let e_der = der_int_unsigned(&self.exponent_be);
        der_seq(&[&n_der, &e_der])
    }

    /// Returns the big-endian modulus bytes.
    #[must_use]
    pub fn modulus_be(&self) -> &[u8] {
        &self.modulus_be
    }

    /// Returns the big-endian public exponent bytes.
    #[must_use]
    pub fn exponent_be(&self) -> &[u8] {
        &self.exponent_be
    }

    /// Returns the modulus byte width (`256..=512`).
    #[must_use]
    pub fn modulus_len(&self) -> usize {
        self.modulus_be.len()
    }
}

/// RSA private key used for signing TLS 1.3 `CertificateVerify` and test CA certificates.
///
/// Automatically zeroes private exponent bytes on [`Drop`].
#[derive(Clone, Debug)]
pub struct RsaPrivateKey {
    public: RsaPublicKey,
    d_be: Vec<u8>,
}

impl RsaPrivateKey {
    /// Constructs a validated [`RsaPrivateKey`] from big-endian `(n, e, d)`.
    pub fn from_be_bytes(
        modulus_be: &[u8],
        exponent_be: &[u8],
        d_be: &[u8],
    ) -> Result<Self, TlsChainError> {
        let public = RsaPublicKey::from_be_bytes(modulus_be, exponent_be)?;
        let d = strip_leading_zeros(d_be);
        if d.is_empty() || d.len() > public.modulus_len() {
            return Err(TlsChainError::UnsupportedPublicKey(
                "invalid RSA private exponent",
            ));
        }
        Ok(Self {
            public,
            d_be: d.to_vec(),
        })
    }

    /// Returns the corresponding [`RsaPublicKey`].
    #[must_use]
    pub const fn public_key(&self) -> &RsaPublicKey {
        &self.public
    }
}

impl Drop for RsaPrivateKey {
    fn drop(&mut self) {
        self.d_be.fill(0);
        std::hint::black_box(&self.d_be);
    }
}

/// Constant-time byte-slice equality (no early exit on mismatch).
#[must_use]
pub fn ct_eq_bytes(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diff = 0u8;
    for (&x, &y) in a.iter().zip(b.iter()) {
        diff |= x ^ y;
    }
    diff == 0
}

fn strip_leading_zeros(bytes: &[u8]) -> &[u8] {
    match bytes.iter().position(|&b| b != 0) {
        Some(idx) => &bytes[idx..],
        None => &[],
    }
}

fn bytes_be_to_limbs(be: &[u8], min_limbs: usize) -> Vec<u64> {
    let trimmed = strip_leading_zeros(be);
    let needed = trimmed.len().div_ceil(8).max(min_limbs).max(1);
    let mut limbs = vec![0u64; needed];
    for (i, &b) in trimmed.iter().rev().enumerate() {
        limbs[i / 8] |= u64::from(b) << ((i % 8) * 8);
    }
    limbs
}

fn limbs_to_bytes_be(limbs: &[u64], width: usize) -> Vec<u8> {
    let mut out = vec![0u8; width];
    for i in 0..width {
        let byte = limbs
            .get(i / 8)
            .map_or(0, |&w| ((w >> ((i % 8) * 8)) & 0xff) as u8);
        out[width - 1 - i] = byte;
    }
    out
}

fn cmp_limbs(a: &[u64], b: &[u64]) -> Ordering {
    let len = a.len().max(b.len());
    for i in (0..len).rev() {
        let av = a.get(i).copied().unwrap_or(0);
        let bv = b.get(i).copied().unwrap_or(0);
        let ord = av.cmp(&bv);
        if ord != Ordering::Equal {
            return ord;
        }
    }
    Ordering::Equal
}

fn sub_limbs_in_place(a: &mut [u64], b: &[u64]) {
    let mut borrow = 0u64;
    for (ai, &bi) in a.iter_mut().zip(b.iter()) {
        let (d1, b1) = ai.overflowing_sub(bi);
        let (d2, b2) = d1.overflowing_sub(borrow);
        *ai = d2;
        borrow = u64::from(b1) + u64::from(b2);
    }
}

fn mont_n0_inv(m0: u64) -> u64 {
    let mut inv = 1u64;
    for _ in 0..6 {
        inv = inv.wrapping_mul(2u64.wrapping_sub(m0.wrapping_mul(inv)));
    }
    inv.wrapping_neg()
}

fn mont_r2(m: &[u64]) -> Vec<u64> {
    let n = m.len();
    let mut cur = vec![0u64; n];
    cur[0] = 1;
    for _ in 0..(n * 128) {
        let mut carry = 0u64;
        for slot in &mut cur {
            let next = *slot >> 63;
            *slot = (*slot << 1) | carry;
            carry = next;
        }
        if carry != 0 || cmp_limbs(&cur, m) != Ordering::Less {
            sub_limbs_in_place(&mut cur, m);
        }
    }
    cur
}

fn mont_mul(a: &[u64], b: &[u64], m: &[u64], n0_inv: u64) -> Vec<u64> {
    let n = m.len();
    let mut t = vec![0u64; n + 2];
    for &ai in a.iter().take(n) {
        let mut carry = 0u128;
        for (tj, &bj) in t[..n].iter_mut().zip(b.iter()) {
            let prod = u128::from(*tj) + u128::from(ai) * u128::from(bj) + carry;
            *tj = prod as u64;
            carry = prod >> 64;
        }
        let sum = u128::from(t[n]) + carry;
        t[n] = sum as u64;
        t[n + 1] = (sum >> 64) as u64;

        let u = t[0].wrapping_mul(n0_inv);
        let first = u128::from(t[0]) + u128::from(u) * u128::from(m[0]);
        let mut red_carry = first >> 64;
        for j in 1..n {
            let prod = u128::from(t[j]) + u128::from(u) * u128::from(m[j]) + red_carry;
            t[j - 1] = prod as u64;
            red_carry = prod >> 64;
        }
        let sum_n = u128::from(t[n]) + red_carry;
        t[n - 1] = sum_n as u64;
        t[n] = t[n + 1].wrapping_add((sum_n >> 64) as u64);
        t[n + 1] = 0;
    }
    if t[n] != 0 || cmp_limbs(&t[..n], m) != Ordering::Less {
        sub_limbs_in_place(&mut t[..n], m);
    }
    t.truncate(n);
    t
}

/// Computes `base^exp mod modulus` in big-endian bytes of exact length `modulus_be.len()`.
/// Returns `None` if `base >= modulus` or `modulus` is even.
pub(crate) fn pow_mod_be(base_be: &[u8], exp_be: &[u8], modulus_be: &[u8]) -> Option<Vec<u8>> {
    let m = bytes_be_to_limbs(modulus_be, 0);
    if m.is_empty() || (m[0] & 1) == 0 {
        return None;
    }
    let n = m.len();
    let base = bytes_be_to_limbs(base_be, n);
    if cmp_limbs(&base, &m) != Ordering::Less {
        return None;
    }
    let exp = bytes_be_to_limbs(exp_be, 1);
    let n0_inv = mont_n0_inv(m[0]);
    let r2 = mont_r2(&m);
    let mut one = vec![0u64; n];
    one[0] = 1;
    let mut acc = mont_mul(&one, &r2, &m, n0_inv);
    let cur = mont_mul(&base, &r2, &m, n0_inv);
    let mut started = false;
    for &w in exp.iter().rev() {
        for bit in (0..64).rev() {
            let set = ((w >> bit) & 1) != 0;
            if !started {
                if !set {
                    continue;
                }
                started = true;
            }
            acc = mont_mul(&acc, &acc, &m, n0_inv);
            if set {
                acc = mont_mul(&acc, &cur, &m, n0_inv);
            }
        }
    }
    let out = mont_mul(&acc, &one, &m, n0_inv);
    Some(limbs_to_bytes_be(&out, modulus_be.len()))
}

fn mgf1_sha256(seed: &[u8], len: usize) -> Vec<u8> {
    let mut out = Vec::with_capacity(len);
    let mut buf = Vec::with_capacity(seed.len() + 4);
    buf.extend_from_slice(seed);
    buf.extend_from_slice(&[0u8; 4]);
    let blocks = len.div_ceil(32);
    for ctr in 0..blocks {
        let off = seed.len();
        buf[off..off + 4].copy_from_slice(&(ctr as u32).to_be_bytes());
        let dig = sha256(&buf);
        let take = (len - out.len()).min(32);
        out.extend_from_slice(&dig[..take]);
    }
    out
}

fn pss_m_prime_hash(message: &[u8], salt: &[u8; 32]) -> [u8; 32] {
    let m_hash = sha256(message);
    let mut m_prime = [0u8; 72];
    m_prime[8..40].copy_from_slice(&m_hash);
    m_prime[40..72].copy_from_slice(salt);
    sha256(&m_prime)
}

/// Verifies an RFC 8017 RSASSA-PSS-SHA256 signature (32-byte salt, MGF1-SHA256).
#[must_use]
pub fn rsa_pss_sha256_verify(key: &RsaPublicKey, message: &[u8], signature: &[u8]) -> bool {
    let width = key.modulus_len();
    if signature.len() != width || width < 66 {
        return false;
    }
    let Some(em) = pow_mod_be(signature, key.exponent_be(), key.modulus_be()) else {
        return false;
    };
    if (em[0] & 0x80) != 0 || em[width - 1] != 0xbc {
        return false;
    }
    let db_len = width - 33;
    let masked_db = &em[..db_len];
    let h = &em[db_len..width - 1];
    let mask = mgf1_sha256(h, db_len);
    let mut db = vec![0u8; db_len];
    for ((d, &mb), &mk) in db.iter_mut().zip(masked_db.iter()).zip(mask.iter()) {
        *d = mb ^ mk;
    }
    db[0] &= 0x7f;
    let ps_len = db_len - 33;
    let mut pad_diff = 0u8;
    for &b in &db[..ps_len] {
        pad_diff |= b;
    }
    pad_diff |= db[ps_len] ^ 0x01;
    let mut salt = [0u8; 32];
    salt.copy_from_slice(&db[ps_len + 1..]);
    let expected_h = pss_m_prime_hash(message, &salt);
    pad_diff == 0 && ct_eq_bytes(h, &expected_h)
}

/// Produces a deterministic RFC 8017 RSASSA-PSS-SHA256 signature with explicit 32-byte `salt`.
pub fn rsa_pss_sha256_sign(
    key: &RsaPrivateKey,
    message: &[u8],
    salt: &[u8; 32],
) -> Result<Vec<u8>, TlsChainError> {
    let width = key.public.modulus_len();
    let db_len = width - 33;
    let h = pss_m_prime_hash(message, salt);
    let mut db = vec![0u8; db_len];
    let ps_len = db_len - 33;
    db[ps_len] = 0x01;
    db[ps_len + 1..].copy_from_slice(salt);
    let mask = mgf1_sha256(&h, db_len);
    let mut em = Vec::with_capacity(width);
    for (&d, &m) in db.iter().zip(mask.iter()) {
        em.push(d ^ m);
    }
    em[0] &= 0x7f;
    em.extend_from_slice(&h);
    em.push(0xbc);
    pow_mod_be(&em, &key.d_be, key.public.modulus_be()).ok_or(TlsChainError::InvalidSignature)
}

/// Verifies an RFC 8017 RSASSA-PKCS1-v1_5 SHA-256 signature.
#[must_use]
pub fn rsa_pkcs1_sha256_verify(key: &RsaPublicKey, message: &[u8], signature: &[u8]) -> bool {
    let width = key.modulus_len();
    if signature.len() != width || width < 62 {
        return false;
    }
    let Some(em) = pow_mod_be(signature, key.exponent_be(), key.modulus_be()) else {
        return false;
    };
    let expected = pkcs1_sha256_em(message, width);
    ct_eq_bytes(&em, &expected)
}

/// Produces an RFC 8017 RSASSA-PKCS1-v1_5 SHA-256 signature.
pub fn rsa_pkcs1_sha256_sign(
    key: &RsaPrivateKey,
    message: &[u8],
) -> Result<Vec<u8>, TlsChainError> {
    let width = key.public.modulus_len();
    let em = pkcs1_sha256_em(message, width);
    pow_mod_be(&em, &key.d_be, key.public.modulus_be()).ok_or(TlsChainError::InvalidSignature)
}

fn pkcs1_sha256_em(message: &[u8], width: usize) -> Vec<u8> {
    let digest = sha256(message);
    let t_len = PKCS1_SHA256_PREFIX.len() + 32;
    let ps_len = width - t_len - 3;
    let mut em = Vec::with_capacity(width);
    em.push(0x00);
    em.push(0x01);
    em.resize(2 + ps_len, 0xff);
    em.push(0x00);
    em.extend_from_slice(PKCS1_SHA256_PREFIX);
    em.extend_from_slice(&digest);
    em
}

/// Verifies a certificate signature using `alg` and `issuer_key`.
#[must_use]
pub fn verify_x509_signature(
    alg: X509SigAlg,
    issuer_key: &RsaPublicKey,
    tbs_der: &[u8],
    sig: &[u8],
) -> bool {
    match alg {
        X509SigAlg::RsaPssSha256 => rsa_pss_sha256_verify(issuer_key, tbs_der, sig),
        X509SigAlg::RsaPkcs1Sha256 => rsa_pkcs1_sha256_verify(issuer_key, tbs_der, sig),
    }
}

/// Builds the RFC 8446 §4.4.3 TLS 1.3 server `CertificateVerify` signing input.
#[must_use]
pub fn tls13_server_cert_verify_input(transcript: &[u8]) -> Vec<u8> {
    const CONTEXT: &[u8] = b"TLS 1.3, server CertificateVerify\0";
    let hash = sha256(transcript);
    let mut out = Vec::with_capacity(64 + CONTEXT.len() + 32);
    out.resize(64, 0x20);
    out.extend_from_slice(CONTEXT);
    out.extend_from_slice(&hash);
    out
}
