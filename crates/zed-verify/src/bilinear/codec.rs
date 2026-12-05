//! Canonical deterministic binary codec and framed `Domain::Cert` BLAKE3 digest
//! for [`BilinearCert`] (`KIND_BILINEAR_CERT = 8`).

use zed_hash::{Digest, Domain, Hasher};

use crate::bilinear::{BilinearCert, FactorEntry, TensorEntry};
use crate::cert::CERT_FORMAT_VERSION;
use crate::cert_codec::CERT_MAGIC;
use crate::cert_error::CertError;
use crate::codec::{Reader, Writer};

/// Kind tag of an encoded [`BilinearCert`] inside `b"ZEDVCERT"`.
pub const KIND_BILINEAR_CERT: u8 = 8;
/// Framed `Domain::Cert` BLAKE3 domain-separation tag for [`BilinearCert`].
pub const BILINEAR_CERT_HASH_TAG: &str = "zed.verify.bilinear.cert.v1";

/// Computes the canonical framed `Domain::Cert` BLAKE3-256 digest of `cert`.
#[must_use]
pub fn bilinear_cert_digest(cert: &BilinearCert) -> Digest {
    let mut w = Writer::default();
    write_payload(&mut w, cert);
    let payload = w.into_bytes();
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(BILINEAR_CERT_HASH_TAG);
    h.write_bytes(&payload);
    h.finish()
}

/// Encodes `cert` into its unique canonical binary byte string.
#[must_use]
pub fn encode_bilinear_cert(cert: &BilinearCert) -> Vec<u8> {
    let mut w = Writer::default();
    w.raw(&CERT_MAGIC);
    w.raw(&CERT_FORMAT_VERSION.to_le_bytes());
    w.tag(KIND_BILINEAR_CERT);
    write_payload(&mut w, cert);
    w.into_bytes()
}

/// Decodes a canonical [`BilinearCert`] byte string with full anti-OOM bounds
/// checking.
///
/// # Errors
/// Returns [`CertError`] on bad magic, unsupported version, wrong kind,
/// truncation, non-canonical varint/integer encoding, declared count exceeding
/// input, or trailing bytes.
pub fn decode_bilinear_cert(bytes: &[u8]) -> Result<BilinearCert, CertError> {
    let mut r = Reader::new(bytes);
    if r.take(CERT_MAGIC.len())? != CERT_MAGIC {
        return Err(CertError::BadMagic);
    }
    let ver = r.take(2)?;
    let found = u16::from_le_bytes([ver[0], ver[1]]);
    if found != CERT_FORMAT_VERSION {
        return Err(CertError::UnsupportedVersion { found });
    }
    let kind = r.byte()?;
    if kind != KIND_BILINEAR_CERT {
        return Err(CertError::WrongKind {
            expected: KIND_BILINEAR_CERT,
            found: kind,
        });
    }
    let dim_a = r.u32v()?;
    let dim_b = r.u32v()?;
    let dim_c = r.u32v()?;
    let rank_count = r.u32v()?;
    let scale = r.int()?;
    let target = read_target(&mut r)?;
    let u = read_factor(&mut r)?;
    let v = read_factor(&mut r)?;
    let w = read_factor(&mut r)?;
    r.finish()?;
    Ok(BilinearCert {
        dim_a,
        dim_b,
        dim_c,
        rank_count,
        scale,
        target,
        u,
        v,
        w,
    })
}

fn write_payload(w: &mut Writer, cert: &BilinearCert) {
    w.u32v(cert.dim_a);
    w.u32v(cert.dim_b);
    w.u32v(cert.dim_c);
    w.u32v(cert.rank_count);
    w.int(&cert.scale);
    w.count(cert.target.len());
    for entry in &cert.target {
        w.u32v(entry.i);
        w.u32v(entry.j);
        w.u32v(entry.k);
        w.int(&entry.value);
    }
    write_factor(w, &cert.u);
    write_factor(w, &cert.v);
    write_factor(w, &cert.w);
}

fn write_factor(w: &mut Writer, entries: &[FactorEntry]) {
    w.count(entries.len());
    for entry in entries {
        w.u32v(entry.rank);
        w.u32v(entry.index);
        w.int(&entry.value);
    }
}

fn read_target(r: &mut Reader<'_>) -> Result<Vec<TensorEntry>, CertError> {
    let n = r.count_min(4)?;
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        let i = r.u32v()?;
        let j = r.u32v()?;
        let k = r.u32v()?;
        let value = r.int()?;
        out.push(TensorEntry { i, j, k, value });
    }
    Ok(out)
}

fn read_factor(r: &mut Reader<'_>) -> Result<Vec<FactorEntry>, CertError> {
    let n = r.count_min(3)?;
    let mut out = Vec::with_capacity(n);
    for _ in 0..n {
        let rank = r.u32v()?;
        let index = r.u32v()?;
        let value = r.int()?;
        out.push(FactorEntry { rank, index, value });
    }
    Ok(out)
}
