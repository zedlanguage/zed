//! Stage-2 == Stage-3 deterministic self-hosting fixpoint attestation (`TOOL-02`).
//!
//! Ensures that a bootstrapped `stage2` pure-Zed compiler reproduces itself
//! byte-for-byte when compiling `stage3`, emitting a BLAKE3 attestation sidecar
//! and failing closed on any divergence or empty artifact.

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};

use super::PureZedBeError;
use super::be_io;

/// Deterministic BLAKE3 attestation proving `stage2 == stage3` byte-for-byte.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BootstrapFixpointAttestation {
    /// Hex-encoded BLAKE3 digest of the `stage2` binary.
    pub stage2_blake3: String,
    /// Hex-encoded BLAKE3 digest of the `stage3` binary.
    pub stage3_blake3: String,
    /// Byte length of the `stage2` binary.
    pub stage2_bytes: usize,
    /// Byte length of the `stage3` binary.
    pub stage3_bytes: usize,
    /// `true` iff `stage2` and `stage3` are non-empty and byte-identical.
    pub fixpoint_matched: bool,
}

/// Computes the deterministic lowercase hex BLAKE3 digest of `bytes`.
#[must_use]
pub fn blake3_hex(bytes: &[u8]) -> String {
    let mut h = zed_hash::Hasher::with_domain("zed.bootstrap_fixpoint.v1");
    h.write_bytes(bytes);
    h.finish().to_hex()
}

/// Verifies `stage2_bytes == stage3_bytes` and returns a signed BLAKE3 attestation.
///
/// Fails closed with [`PureZedBeError::ElfAuditFailed`] if either artifact is empty
/// or if any byte differs between `stage2` and `stage3`.
pub fn attest_stage2_stage3_bytes(
    stage2_bytes: &[u8],
    stage3_bytes: &[u8],
) -> Result<BootstrapFixpointAttestation, PureZedBeError> {
    if stage2_bytes.is_empty() || stage3_bytes.is_empty() {
        return Err(PureZedBeError::ElfAuditFailed(format!(
            "stage2/stage3 fixpoint verification failed: empty artifact \
             (stage2={} bytes, stage3={} bytes)",
            stage2_bytes.len(),
            stage3_bytes.len()
        )));
    }
    let stage2_blake3 = blake3_hex(stage2_bytes);
    let stage3_blake3 = blake3_hex(stage3_bytes);
    if stage2_bytes != stage3_bytes || stage2_blake3 != stage3_blake3 {
        return Err(PureZedBeError::ElfAuditFailed(format!(
            "stage2 != stage3 bootstrap fixpoint mismatch: \
             stage2={stage2_blake3} ({} B) vs stage3={stage3_blake3} ({} B)",
            stage2_bytes.len(),
            stage3_bytes.len()
        )));
    }
    Ok(BootstrapFixpointAttestation {
        stage2_blake3,
        stage3_blake3,
        stage2_bytes: stage2_bytes.len(),
        stage3_bytes: stage3_bytes.len(),
        fixpoint_matched: true,
    })
}

/// Reads `stage2_path` and `stage3_path` from disk and verifies byte-for-byte
/// Stage-2 == Stage-3 bootstrap fixpoint equality.
pub fn attest_stage2_stage3_files(
    stage2_path: &Path,
    stage3_path: &Path,
) -> Result<BootstrapFixpointAttestation, PureZedBeError> {
    let s2 = fs::read(stage2_path).map_err(be_io)?;
    let s3 = fs::read(stage3_path).map_err(be_io)?;
    attest_stage2_stage3_bytes(&s2, &s3)
}

/// Returns the canonical sidecar path (`<bin>.fixpoint.blake3`) for a cached compiler binary.
#[must_use]
pub fn fixpoint_sidecar_path(stage2_path: &Path) -> PathBuf {
    let mut os = stage2_path.as_os_str().to_os_string();
    os.push(".fixpoint.blake3");
    PathBuf::from(os)
}

/// Formats and writes the canonical fixpoint attestation sidecar next to `stage2_path`.
pub fn write_fixpoint_attestation_sidecar(
    stage2_path: &Path,
    att: &BootstrapFixpointAttestation,
) -> Result<PathBuf, PureZedBeError> {
    let sidecar = fixpoint_sidecar_path(stage2_path);
    let body = format!(
        "stage2_blake3={}\nstage3_blake3={}\nstage2_bytes={}\nstage3_bytes={}\nfixpoint=verified\n",
        att.stage2_blake3, att.stage3_blake3, att.stage2_bytes, att.stage3_bytes
    );
    fs::write(&sidecar, body).map_err(be_io)?;
    Ok(sidecar)
}

/// Verifies an existing `stage2` binary against its `.fixpoint.blake3` sidecar.
pub fn verify_fixpoint_sidecar(
    stage2_path: &Path,
) -> Result<BootstrapFixpointAttestation, PureZedBeError> {
    let sidecar = fixpoint_sidecar_path(stage2_path);
    let text = fs::read_to_string(&sidecar).map_err(be_io)?;
    let bytes = fs::read(stage2_path).map_err(be_io)?;
    let actual_hash = blake3_hex(&bytes);
    let mut s2_hash = None;
    let mut s3_hash = None;
    let mut verified_flag = false;
    for line in text.lines() {
        if let Some(v) = line.strip_prefix("stage2_blake3=") {
            s2_hash = Some(v.trim().to_owned());
        } else if let Some(v) = line.strip_prefix("stage3_blake3=") {
            s3_hash = Some(v.trim().to_owned());
        } else if line.trim() == "fixpoint=verified" {
            verified_flag = true;
        }
    }
    let (Some(h2), Some(h3)) = (s2_hash, s3_hash) else {
        return Err(PureZedBeError::ElfAuditFailed(
            "malformed fixpoint attestation sidecar".to_owned(),
        ));
    };
    if !verified_flag || h2 != h3 || h2 != actual_hash {
        return Err(PureZedBeError::ElfAuditFailed(format!(
            "fixpoint attestation sidecar mismatch: expected {h2}, actual {actual_hash}"
        )));
    }
    Ok(BootstrapFixpointAttestation {
        stage2_blake3: h2,
        stage3_blake3: h3,
        stage2_bytes: bytes.len(),
        stage3_bytes: bytes.len(),
        fixpoint_matched: true,
    })
}
