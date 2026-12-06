//! Checked-in exact-integer [`BilinearCert`] conformance catalog and canonical
//! `zed.proof` (`KIND_PROOF_ARTIFACT = 11`) round-trip builder
//! (`R6-03/tactics-audit`, `design/04-06 §5(3)`, `design/05-03 §6`).
//!
//! Covers all canonical exact-ring bilinear multiplication schemes:
//! 1. Gauss 3-mul complex multiplication (`2x2 -> 2`, `R = 3`, `D = 1`),
//! 2. de Groote / Howell–Lafon 8-mul quaternion multiplication (`4x4 -> 4`, `R = 8`, `D = 2`),
//! 3. Karatsuba degree-1 polynomial multiplication (`2x2 -> 3`, `R = 3`, `D = 1`),
//! 4. Toom–Cook 3-way (`Toom-3`) polynomial multiplication (`3x3 -> 5`, `R = 5`, `D = 6`),
//! 5. Strassen–Winograd `2x2` matrix multiplication (`4x4 -> 4`, `R = 7`, `D = 1`).

#![forbid(unsafe_code)]

use zed_num::Int;

use crate::bilinear::{
    BilinearCert, BilinearError, BilinearReport, FactorEntry, TensorEntry, bilinear_cert_digest,
    encode_bilinear_cert, verify_bilinear_cert,
};
use crate::proof_replay::{
    PROOF_KERNEL_VERSION, ProofCacheKey, ReplayContext, WitnessBlock, WitnessKind,
    ZedProofArtifact, format_proof_pin, proof_artifact_digest, verify_proof_artifact_replay_only,
};

use super::types::{BilinearCatalogError, BilinearCatalogKind};

/// Canonical package identifier used when pinning the bilinear catalog artifact in `zed.pins`.
pub const BILINEAR_CATALOG_PACKAGE: &str = "zed.bilinear_catalog";

/// Checked-in Gauss 3-multiplication complex multiplication certificate
/// (`2x2 -> 2`, `R = 3`, `D = 1`).
#[must_use]
pub fn gauss_complex_3mul_cert() -> BilinearCert {
    BilinearCert {
        dim_a: 2,
        dim_b: 2,
        dim_c: 2,
        rank_count: 3,
        scale: Int::one(),
        target: vec![
            TensorEntry::new(0, 0, 0, 1),
            TensorEntry::new(0, 1, 1, 1),
            TensorEntry::new(1, 0, 1, 1),
            TensorEntry::new(1, 1, 0, -1),
        ],
        u: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(1, 1, 1),
            FactorEntry::new(2, 0, 1),
            FactorEntry::new(2, 1, 1),
        ],
        v: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(1, 1, 1),
            FactorEntry::new(2, 0, 1),
            FactorEntry::new(2, 1, 1),
        ],
        w: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(0, 1, -1),
            FactorEntry::new(1, 0, -1),
            FactorEntry::new(1, 1, -1),
            FactorEntry::new(2, 1, 1),
        ],
    }
}

fn de_groote_uv_factors() -> (Vec<FactorEntry>, Vec<FactorEntry>) {
    let u = vec![
        FactorEntry::new(0, 0, 1),
        FactorEntry::new(0, 1, 1),
        FactorEntry::new(1, 2, -1),
        FactorEntry::new(1, 3, 1),
        FactorEntry::new(2, 0, 1),
        FactorEntry::new(2, 1, -1),
        FactorEntry::new(3, 2, 1),
        FactorEntry::new(3, 3, 1),
        FactorEntry::new(4, 1, 1),
        FactorEntry::new(4, 3, 1),
        FactorEntry::new(5, 1, 1),
        FactorEntry::new(5, 3, -1),
        FactorEntry::new(6, 0, 1),
        FactorEntry::new(6, 2, 1),
        FactorEntry::new(7, 0, 1),
        FactorEntry::new(7, 2, -1),
    ];
    let v = vec![
        FactorEntry::new(0, 0, 1),
        FactorEntry::new(0, 1, 1),
        FactorEntry::new(1, 2, 1),
        FactorEntry::new(1, 3, -1),
        FactorEntry::new(2, 2, 1),
        FactorEntry::new(2, 3, 1),
        FactorEntry::new(3, 0, 1),
        FactorEntry::new(3, 1, -1),
        FactorEntry::new(4, 1, 1),
        FactorEntry::new(4, 2, 1),
        FactorEntry::new(5, 1, 1),
        FactorEntry::new(5, 2, -1),
        FactorEntry::new(6, 0, 1),
        FactorEntry::new(6, 3, -1),
        FactorEntry::new(7, 0, 1),
        FactorEntry::new(7, 3, 1),
    ];
    (u, v)
}

/// Checked-in de Groote / Howell–Lafon 8-multiplication Hamilton quaternion
/// certificate (`4x4 -> 4`, `R = 8`, exact denominator `D = 2`).
#[must_use]
pub fn de_groote_quat_8mul_cert() -> BilinearCert {
    let (u, v) = de_groote_uv_factors();
    BilinearCert {
        dim_a: 4,
        dim_b: 4,
        dim_c: 4,
        rank_count: 8,
        scale: Int::from(2),
        target: vec![
            TensorEntry::new(0, 0, 0, 1),
            TensorEntry::new(0, 1, 1, 1),
            TensorEntry::new(0, 2, 2, 1),
            TensorEntry::new(0, 3, 3, 1),
            TensorEntry::new(1, 0, 1, 1),
            TensorEntry::new(1, 1, 0, -1),
            TensorEntry::new(1, 2, 3, 1),
            TensorEntry::new(1, 3, 2, -1),
            TensorEntry::new(2, 0, 2, 1),
            TensorEntry::new(2, 1, 3, -1),
            TensorEntry::new(2, 2, 0, -1),
            TensorEntry::new(2, 3, 1, 1),
            TensorEntry::new(3, 0, 3, 1),
            TensorEntry::new(3, 1, 2, 1),
            TensorEntry::new(3, 2, 1, -1),
            TensorEntry::new(3, 3, 0, -1),
        ],
        u,
        v,
        w: vec![
            FactorEntry::new(0, 1, 2),
            FactorEntry::new(1, 0, 2),
            FactorEntry::new(2, 2, 2),
            FactorEntry::new(3, 3, 2),
            FactorEntry::new(4, 0, -1),
            FactorEntry::new(4, 1, -1),
            FactorEntry::new(4, 2, 1),
            FactorEntry::new(4, 3, 1),
            FactorEntry::new(5, 0, -1),
            FactorEntry::new(5, 1, -1),
            FactorEntry::new(5, 2, -1),
            FactorEntry::new(5, 3, -1),
            FactorEntry::new(6, 0, 1),
            FactorEntry::new(6, 1, -1),
            FactorEntry::new(6, 2, 1),
            FactorEntry::new(6, 3, -1),
            FactorEntry::new(7, 0, 1),
            FactorEntry::new(7, 1, -1),
            FactorEntry::new(7, 2, -1),
            FactorEntry::new(7, 3, 1),
        ],
    }
}

/// Checked-in Karatsuba degree-1 polynomial multiplication certificate
/// (`2x2 -> 3`, `R = 3`, `D = 1`).
#[must_use]
pub fn karatsuba_2limb_cert() -> BilinearCert {
    BilinearCert {
        dim_a: 2,
        dim_b: 2,
        dim_c: 3,
        rank_count: 3,
        scale: Int::one(),
        target: vec![
            TensorEntry::new(0, 0, 0, 1),
            TensorEntry::new(0, 1, 1, 1),
            TensorEntry::new(1, 0, 1, 1),
            TensorEntry::new(1, 1, 2, 1),
        ],
        u: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(1, 1, 1),
            FactorEntry::new(2, 0, 1),
            FactorEntry::new(2, 1, 1),
        ],
        v: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(1, 1, 1),
            FactorEntry::new(2, 0, 1),
            FactorEntry::new(2, 1, 1),
        ],
        w: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(0, 1, -1),
            FactorEntry::new(1, 1, -1),
            FactorEntry::new(1, 2, 1),
            FactorEntry::new(2, 1, 1),
        ],
    }
}

/// Checked-in Toom–Cook 3-way (`Toom-3`) degree-2 polynomial multiplication
/// certificate (`3x3 -> 5`, `R = 5`, exact denominator `D = 6` from evaluation
/// points `{0, 1, -1, -2, inf}`).
#[must_use]
pub fn toom_cook_3way_cert() -> BilinearCert {
    BilinearCert {
        dim_a: 3,
        dim_b: 3,
        dim_c: 5,
        rank_count: 5,
        scale: Int::from(6),
        target: vec![
            TensorEntry::new(0, 0, 0, 1),
            TensorEntry::new(0, 1, 1, 1),
            TensorEntry::new(0, 2, 2, 1),
            TensorEntry::new(1, 0, 1, 1),
            TensorEntry::new(1, 1, 2, 1),
            TensorEntry::new(1, 2, 3, 1),
            TensorEntry::new(2, 0, 2, 1),
            TensorEntry::new(2, 1, 3, 1),
            TensorEntry::new(2, 2, 4, 1),
        ],
        u: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(1, 0, 1),
            FactorEntry::new(1, 1, 1),
            FactorEntry::new(1, 2, 1),
            FactorEntry::new(2, 0, 1),
            FactorEntry::new(2, 1, -1),
            FactorEntry::new(2, 2, 1),
            FactorEntry::new(3, 0, 1),
            FactorEntry::new(3, 1, -2),
            FactorEntry::new(3, 2, 4),
            FactorEntry::new(4, 2, 1),
        ],
        v: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(1, 0, 1),
            FactorEntry::new(1, 1, 1),
            FactorEntry::new(1, 2, 1),
            FactorEntry::new(2, 0, 1),
            FactorEntry::new(2, 1, -1),
            FactorEntry::new(2, 2, 1),
            FactorEntry::new(3, 0, 1),
            FactorEntry::new(3, 1, -2),
            FactorEntry::new(3, 2, 4),
            FactorEntry::new(4, 2, 1),
        ],
        w: vec![
            FactorEntry::new(0, 0, 6),
            FactorEntry::new(0, 1, 3),
            FactorEntry::new(0, 2, -6),
            FactorEntry::new(0, 3, -3),
            FactorEntry::new(1, 1, 2),
            FactorEntry::new(1, 2, 3),
            FactorEntry::new(1, 3, 1),
            FactorEntry::new(2, 1, -6),
            FactorEntry::new(2, 2, 3),
            FactorEntry::new(2, 3, 3),
            FactorEntry::new(3, 1, 1),
            FactorEntry::new(3, 3, -1),
            FactorEntry::new(4, 1, -12),
            FactorEntry::new(4, 2, -6),
            FactorEntry::new(4, 3, 12),
            FactorEntry::new(4, 4, 6),
        ],
    }
}

/// Checked-in Strassen–Winograd `2x2` matrix multiplication certificate
/// (`4x4 -> 4`, `R = 7`, `D = 1`, Winograd 15-addition schedule).
#[must_use]
pub fn strassen_winograd_2x2_cert() -> BilinearCert {
    BilinearCert {
        dim_a: 4,
        dim_b: 4,
        dim_c: 4,
        rank_count: 7,
        scale: Int::one(),
        target: vec![
            TensorEntry::new(0, 0, 0, 1),
            TensorEntry::new(0, 1, 1, 1),
            TensorEntry::new(1, 2, 0, 1),
            TensorEntry::new(1, 3, 1, 1),
            TensorEntry::new(2, 0, 2, 1),
            TensorEntry::new(2, 1, 3, 1),
            TensorEntry::new(3, 2, 2, 1),
            TensorEntry::new(3, 3, 3, 1),
        ],
        u: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(1, 1, 1),
            FactorEntry::new(2, 2, 1),
            FactorEntry::new(2, 3, 1),
            FactorEntry::new(3, 0, -1),
            FactorEntry::new(3, 2, 1),
            FactorEntry::new(3, 3, 1),
            FactorEntry::new(4, 0, 1),
            FactorEntry::new(4, 2, -1),
            FactorEntry::new(5, 0, 1),
            FactorEntry::new(5, 1, 1),
            FactorEntry::new(5, 2, -1),
            FactorEntry::new(5, 3, -1),
            FactorEntry::new(6, 3, 1),
        ],
        v: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(1, 2, 1),
            FactorEntry::new(2, 0, -1),
            FactorEntry::new(2, 1, 1),
            FactorEntry::new(3, 0, 1),
            FactorEntry::new(3, 1, -1),
            FactorEntry::new(3, 3, 1),
            FactorEntry::new(4, 1, -1),
            FactorEntry::new(4, 3, 1),
            FactorEntry::new(5, 3, 1),
            FactorEntry::new(6, 0, 1),
            FactorEntry::new(6, 1, -1),
            FactorEntry::new(6, 2, -1),
            FactorEntry::new(6, 3, 1),
        ],
        w: vec![
            FactorEntry::new(0, 0, 1),
            FactorEntry::new(0, 1, 1),
            FactorEntry::new(0, 2, 1),
            FactorEntry::new(0, 3, 1),
            FactorEntry::new(1, 0, 1),
            FactorEntry::new(2, 1, 1),
            FactorEntry::new(2, 3, 1),
            FactorEntry::new(3, 1, 1),
            FactorEntry::new(3, 2, 1),
            FactorEntry::new(3, 3, 1),
            FactorEntry::new(4, 2, 1),
            FactorEntry::new(4, 3, 1),
            FactorEntry::new(5, 1, 1),
            FactorEntry::new(6, 2, -1),
        ],
    }
}

/// Returns the checked-in [`BilinearCert`] for `kind`.
#[must_use]
pub fn bilinear_catalog_cert(kind: BilinearCatalogKind) -> BilinearCert {
    match kind {
        BilinearCatalogKind::GaussComplex3Mul => gauss_complex_3mul_cert(),
        BilinearCatalogKind::DeGrooteQuat8Mul => de_groote_quat_8mul_cert(),
        BilinearCatalogKind::Karatsuba2Limb => karatsuba_2limb_cert(),
        BilinearCatalogKind::ToomCook3Way => toom_cook_3way_cert(),
        BilinearCatalogKind::StrassenWinograd2x2 => strassen_winograd_2x2_cert(),
    }
}

/// Returns all five checked-in catalog `(kind, cert)` pairs in canonical order.
#[must_use]
pub fn all_bilinear_catalog_certs() -> Vec<(BilinearCatalogKind, BilinearCert)> {
    BilinearCatalogKind::ALL
        .into_iter()
        .map(|k| (k, bilinear_catalog_cert(k)))
        .collect()
}

/// Independently verifies every checked-in catalog certificate through
/// [`verify_bilinear_cert`].
///
/// # Errors
/// Returns the first [`BilinearError`] if any catalog certificate fails replay.
pub fn verify_bilinear_catalog() -> Result<Vec<(BilinearCatalogKind, BilinearReport)>, BilinearError>
{
    let mut reports = Vec::with_capacity(BilinearCatalogKind::ALL.len());
    for (kind, cert) in all_bilinear_catalog_certs() {
        let rep = verify_bilinear_cert(&cert)?;
        reports.push((kind, rep));
    }
    Ok(reports)
}

/// Independently verifies `cert` and evaluates its exact integer contraction
/// `c[k] = (Σ_r W[k, r] · (U_r · a) · (V_r · b)) / D`.
///
/// # Errors
/// Returns [`BilinearCatalogError`] on certificate verification failure or
/// dimension mismatch.
pub fn eval_bilinear_cert_exact(
    cert: &BilinearCert,
    a: &[Int],
    b: &[Int],
) -> Result<Vec<Int>, BilinearCatalogError> {
    let _rep = verify_bilinear_cert(cert)?;
    if a.len() != cert.dim_a as usize || b.len() != cert.dim_b as usize {
        return Err(BilinearCatalogError::EvalDimMismatch {
            expected_a: cert.dim_a,
            expected_b: cert.dim_b,
            got_a: a.len(),
            got_b: b.len(),
        });
    }
    let r_len = cert.rank_count as usize;
    let mut u_vals = vec![Int::zero(); r_len];
    let mut v_vals = vec![Int::zero(); r_len];
    for e in &cert.u {
        let slot = &mut u_vals[e.rank as usize];
        *slot = slot.add(&e.value.mul(&a[e.index as usize]));
    }
    for e in &cert.v {
        let slot = &mut v_vals[e.rank as usize];
        *slot = slot.add(&e.value.mul(&b[e.index as usize]));
    }
    let mut numerators = vec![Int::zero(); cert.dim_c as usize];
    for e in &cert.w {
        let prod = u_vals[e.rank as usize].mul(&v_vals[e.rank as usize]);
        let slot = &mut numerators[e.index as usize];
        *slot = slot.add(&e.value.mul(&prod));
    }
    let mut out = Vec::with_capacity(cert.dim_c as usize);
    for num in numerators {
        out.push(num.div_floor(&cert.scale).unwrap_or_default());
    }
    Ok(out)
}

/// Packages all five checked-in catalog certificates into a canonical
/// [`ZedProofArtifact`] (`KIND_PROOF_ARTIFACT = 11`) plus `zed.pins` `proof`
/// pin line, verifying the artifact cold-cache under `--replay-only`.
///
/// # Errors
/// Returns [`BilinearCatalogError`] if encoding, artifact construction, or
/// cold-cache `--replay-only` verification fails.
pub fn build_bilinear_catalog_proof_artifact()
-> Result<(ZedProofArtifact, String), BilinearCatalogError> {
    let mut entries = Vec::with_capacity(BilinearCatalogKind::ALL.len());
    let mut expected_subjects = Vec::with_capacity(BilinearCatalogKind::ALL.len());
    for (_, cert) in all_bilinear_catalog_certs() {
        let subject = bilinear_cert_digest(&cert);
        let payload = encode_bilinear_cert(&cert);
        let block = WitnessBlock::new(WitnessKind::BilinearCert, payload);
        let key = ProofCacheKey::new(subject, PROOF_KERNEL_VERSION, Vec::new(), Vec::new());
        expected_subjects.push(subject);
        entries.push((subject, key, block));
    }
    let artifact = ZedProofArtifact::build(PROOF_KERNEL_VERSION, entries)?;
    let pin = format_proof_pin(proof_artifact_digest(&artifact), BILINEAR_CATALOG_PACKAGE)?;
    let mut ctx = ReplayContext::new().with_required_pin(&pin);
    for subj in expected_subjects {
        ctx = ctx.with_expected_subject(subj);
    }
    let _report = verify_proof_artifact_replay_only(&artifact, &ctx)?;
    Ok((artifact, pin))
}
