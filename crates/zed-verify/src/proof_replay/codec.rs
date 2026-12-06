//! Canonical deterministic binary codec and framed BLAKE3 digests for
//! [`ZedProofArtifact`] (`KIND_PROOF_ARTIFACT = 11`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};

use crate::cert::CERT_FORMAT_VERSION;
use crate::cert_codec::CERT_MAGIC;
use crate::cert_error::CertError;
use crate::codec::{Reader, Writer};

use super::types::{
    ProofCacheKey, ProofSubjectBinding, WitnessBlock, WitnessKind, ZedProofArtifact,
};
use super::{
    KIND_PROOF_ARTIFACT, MAX_KEY_DIGESTS, MAX_PROOF_SUBJECTS, MAX_PROOF_WITNESSES,
    MAX_WITNESS_PAYLOAD_BYTES, PROOF_ARTIFACT_HASH_TAG, WITNESS_BLOCK_HASH_TAG,
};

/// Computes the canonical framed `Domain::Cert` BLAKE3-256 digest of a
/// `(kind, payload)` witness block.
#[must_use]
pub fn witness_block_digest(kind: WitnessKind, payload: &[u8]) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(WITNESS_BLOCK_HASH_TAG);
    h.write_tag(kind.to_tag());
    h.write_bytes(payload);
    h.finish()
}

/// Computes the canonical framed `Domain::Cert` BLAKE3-256 digest of `artifact`.
#[must_use]
pub fn proof_artifact_digest(artifact: &ZedProofArtifact) -> Digest {
    let mut w = Writer::default();
    write_artifact_payload(&mut w, artifact);
    let bytes = w.into_bytes();
    let mut h = Hasher::new(Domain::Cert);
    h.write_str(PROOF_ARTIFACT_HASH_TAG);
    h.write_bytes(&bytes);
    h.finish()
}

/// Encodes `artifact` into its canonical deterministic binary representation
/// (`CERT_MAGIC` + `CERT_FORMAT_VERSION` + `KIND_PROOF_ARTIFACT = 11`).
#[must_use]
pub fn encode_proof_artifact(artifact: &ZedProofArtifact) -> Vec<u8> {
    let mut w = Writer::default();
    w.raw(&CERT_MAGIC);
    w.raw(&CERT_FORMAT_VERSION.to_le_bytes());
    w.tag(KIND_PROOF_ARTIFACT);
    write_artifact_payload(&mut w, artifact);
    w.into_bytes()
}

/// Decodes a canonical binary [`ZedProofArtifact`] with strict anti-OOM caps
/// and exact trailing-byte rejection.
///
/// # Errors
/// Returns [`CertError`] on truncated, malformed, non-canonical, oversized, or
/// trailing-byte input.
pub fn decode_proof_artifact(bytes: &[u8]) -> Result<ZedProofArtifact, CertError> {
    let total_len = bytes.len();
    let mut r = Reader::new(bytes);
    if r.take(CERT_MAGIC.len())? != CERT_MAGIC {
        return Err(CertError::BadMagic);
    }
    let ver_bytes = r.take(2)?;
    let version = u16::from_le_bytes([ver_bytes[0], ver_bytes[1]]);
    if version != CERT_FORMAT_VERSION {
        return Err(CertError::UnsupportedVersion { found: version });
    }
    let kind = r.byte()?;
    if kind != KIND_PROOF_ARTIFACT {
        return Err(CertError::WrongKind {
            expected: KIND_PROOF_ARTIFACT,
            found: kind,
        });
    }
    let kernel_version = r.u32v()?;
    let subjects = read_subjects(&mut r, total_len)?;
    let witnesses = read_witnesses(&mut r, total_len)?;
    r.finish()?;
    Ok(ZedProofArtifact {
        kernel_version,
        subjects,
        witnesses,
    })
}

fn write_artifact_payload(w: &mut Writer, artifact: &ZedProofArtifact) {
    w.u32v(artifact.kernel_version);
    w.count(artifact.subjects.len());
    for s in &artifact.subjects {
        w.digest(&s.subject_digest);
        w.digest(&s.cache_key.obligation_hash);
        w.u32v(s.cache_key.proof_kernel_version);
        w.count(s.cache_key.decides_digests.len());
        for d in &s.cache_key.decides_digests {
            w.digest(d);
        }
        w.count(s.cache_key.interface_digests.len());
        for d in &s.cache_key.interface_digests {
            w.digest(d);
        }
        w.digest(&s.witness_digest);
    }
    w.count(artifact.witnesses.len());
    for block in &artifact.witnesses {
        w.digest(&block.witness_digest);
        w.tag(block.kind.to_tag());
        w.count(block.payload.len());
        w.raw(&block.payload);
    }
}

fn read_bounded_count(
    r: &mut Reader<'_>,
    min_elem_bytes: usize,
    max_items: usize,
    total_len: usize,
) -> Result<usize, CertError> {
    let offset = r.offset();
    let declared = r.uvarint()?;
    let remaining = total_len.saturating_sub(r.offset());
    let max_fit = (remaining / min_elem_bytes.max(1)).min(max_items);
    let Ok(count) = usize::try_from(declared) else {
        return Err(CertError::LengthExceedsInput { offset, declared });
    };
    if count > max_fit {
        return Err(CertError::LengthExceedsInput { offset, declared });
    }
    Ok(count)
}

fn read_subjects(
    r: &mut Reader<'_>,
    total_len: usize,
) -> Result<Vec<ProofSubjectBinding>, CertError> {
    let count = read_bounded_count(r, 99, MAX_PROOF_SUBJECTS, total_len)?;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let subject_digest = r.digest()?;
        let obligation_hash = r.digest()?;
        let proof_kernel_version = r.u32v()?;
        let decides_digests = read_digest_list(r, total_len)?;
        let interface_digests = read_digest_list(r, total_len)?;
        let witness_digest = r.digest()?;
        out.push(ProofSubjectBinding {
            subject_digest,
            cache_key: ProofCacheKey {
                obligation_hash,
                proof_kernel_version,
                decides_digests,
                interface_digests,
            },
            witness_digest,
        });
    }
    Ok(out)
}

fn read_digest_list(r: &mut Reader<'_>, total_len: usize) -> Result<Vec<Digest>, CertError> {
    let count = read_bounded_count(r, Digest::LEN, MAX_KEY_DIGESTS, total_len)?;
    let mut list = Vec::with_capacity(count);
    for _ in 0..count {
        list.push(r.digest()?);
    }
    Ok(list)
}

fn read_witnesses(r: &mut Reader<'_>, total_len: usize) -> Result<Vec<WitnessBlock>, CertError> {
    let count = read_bounded_count(r, 34, MAX_PROOF_WITNESSES, total_len)?;
    let mut out = Vec::with_capacity(count);
    for _ in 0..count {
        let witness_digest = r.digest()?;
        let kind_off = r.offset();
        let kind_tag = r.byte()?;
        let Some(kind) = WitnessKind::from_tag(kind_tag) else {
            return Err(CertError::InvalidTag {
                offset: kind_off,
                tag: kind_tag,
            });
        };
        let payload_len = read_bounded_count(r, 1, MAX_WITNESS_PAYLOAD_BYTES, total_len)?;
        let payload = r.take(payload_len)?.to_vec();
        out.push(WitnessBlock {
            witness_digest,
            kind,
            payload,
        });
    }
    Ok(out)
}
