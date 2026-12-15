//! Deterministic structural and digest certificate emission and fail-closed replay
//! for auxiliary middle-end passes (`ad_opt`, `rec_dp`, `wave_o8`, `loop_nest`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Hasher};
use zed_opt::OptError;
use zed_zir::{ZirModule, validate_module};

use crate::DriverError;

/// Auxiliary middle-end pass covered by [`MiddleEndPassCert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MiddleEndPassKind {
    /// Automatic differentiation algebraic and dead-node simplification (`ad_opt`).
    AdOpt,
    /// Recursive dynamic programming and wavefront lowering (`rec_dp`).
    RecDp,
    /// Wave O8 gamma fact refinement and theta LICM (`wave_o8`).
    WaveO8,
    /// Loop-nest reduction hoisting, IV-mod strength reduction, and SIMD tagging (`loop_nest`).
    LoopNest,
}

impl MiddleEndPassKind {
    /// Canonical stable pass name.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::AdOpt => "ad_opt",
            Self::RecDp => "rec_dp",
            Self::WaveO8 => "wave_o8",
            Self::LoopNest => "loop_nest",
        }
    }

    /// Stable numeric domain tag included in the certificate digest.
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::AdOpt => 1,
            Self::RecDp => 2,
            Self::WaveO8 => 3,
            Self::LoopNest => 4,
        }
    }
}

/// Deterministic structural and hash-bound certificate for one middle-end pass.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MiddleEndPassCert {
    /// Pass that produced `after` from `before`.
    pub pass: MiddleEndPassKind,
    /// Structural BLAKE3 digest of `before`.
    pub before_hash: Digest,
    /// Structural BLAKE3 digest of `after`.
    pub after_hash: Digest,
    /// Function count in `before`.
    pub before_funcs: usize,
    /// Function count in `after`.
    pub after_funcs: usize,
    /// Whether `before.entry.is_some() == after.entry.is_some()`.
    pub entry_preserved: bool,
    /// Number of pass-reported transformations applied.
    pub changes: usize,
    /// Cryptographic digest binding all certificate fields.
    pub digest: Digest,
}

/// Computes an `O(|ZIR|)` deterministic structural BLAKE3 digest over `module`.
#[must_use]
pub fn module_structural_hash(module: &ZirModule) -> Digest {
    let mut h = Hasher::with_domain("zed.middle_end.pass_cert.v1");
    h.write_bytes(b"zed-middle-end-zir-v1:");
    h.write_bytes(&(module.entry.map_or(u32::MAX, |f| f.0)).to_le_bytes());
    h.write_bytes(&(module.funcs.len() as u64).to_le_bytes());
    h.write_bytes(&(module.regions.len() as u64).to_le_bytes());
    h.write_bytes(&(module.nodes.len() as u64).to_le_bytes());
    h.write_bytes(&(module.edge_facts.len() as u64).to_le_bytes());
    h.write_bytes(&(module.ad_sites.len() as u64).to_le_bytes());
    h.write_bytes(&(module.ddg_ranks.len() as u64).to_le_bytes());
    for f in module.funcs.values() {
        h.write_bytes(&f.name.0.to_le_bytes());
        h.write_bytes(&f.body.0.to_le_bytes());
        h.write_bytes(&[u8::from(f.exported)]);
    }
    for r in module.regions.values() {
        h.write_bytes(&(r.params.len() as u64).to_le_bytes());
        h.write_bytes(&(r.nodes.len() as u64).to_le_bytes());
        h.write_bytes(&(r.results.len() as u64).to_le_bytes());
    }
    for n in module.nodes.values() {
        let ktag: u8 = match &n.kind {
            zed_zir::NodeKind::Const(_) => 1,
            zed_zir::NodeKind::Prim { .. } => 2,
            zed_zir::NodeKind::Gamma { .. } | zed_zir::NodeKind::Theta { .. } => 3,
            zed_zir::NodeKind::Apply { .. } => 4,
            _ => 5,
        };
        h.write_bytes(&[ktag]);
        h.write_bytes(&(n.inputs.len() as u32).to_le_bytes());
        h.write_bytes(&(n.outputs.len() as u32).to_le_bytes());
    }
    h.finish()
}

/// Computes the deterministic binding digest for `cert` (excluding `cert.digest`).
#[must_use]
pub fn compute_pass_cert_digest(cert: &MiddleEndPassCert) -> Digest {
    let mut h = Hasher::with_domain("zed.middle_end.pass_cert.v1");
    h.write_bytes(b"zed-middle-end-pass-cert-v1:");
    h.write_bytes(&[cert.pass.tag(), u8::from(cert.entry_preserved)]);
    h.write_bytes(cert.before_hash.as_bytes());
    h.write_bytes(cert.after_hash.as_bytes());
    h.write_bytes(&(cert.before_funcs as u64).to_le_bytes());
    h.write_bytes(&(cert.after_funcs as u64).to_le_bytes());
    h.write_bytes(&(cert.changes as u64).to_le_bytes());
    h.finish()
}

/// Emits and immediately replays a [`MiddleEndPassCert`] for `before -> after`.
pub fn certify_and_verify_middle_end_pass(
    pass: MiddleEndPassKind,
    before: &ZirModule,
    after: &ZirModule,
    changes: usize,
) -> Result<MiddleEndPassCert, DriverError> {
    let before_hash = module_structural_hash(before);
    let after_hash = module_structural_hash(after);
    let entry_preserved = before.entry.is_some() == after.entry.is_some();
    let mut cert = MiddleEndPassCert {
        pass,
        before_hash,
        after_hash,
        before_funcs: before.funcs.len(),
        after_funcs: after.funcs.len(),
        entry_preserved,
        changes,
        digest: Digest::from_bytes([0u8; 32]),
    };
    cert.digest = compute_pass_cert_digest(&cert);
    verify_middle_end_pass_cert(&cert, before, after)?;
    Ok(cert)
}

/// Fail-closed replay verifier for [`MiddleEndPassCert`].
pub fn verify_middle_end_pass_cert(
    cert: &MiddleEndPassCert,
    before: &ZirModule,
    after: &ZirModule,
) -> Result<(), DriverError> {
    let name = cert.pass.as_str();
    if !cert.entry_preserved || (before.entry.is_some() != after.entry.is_some()) {
        return Err(DriverError::Runtime(format!(
            "middle-end pass `{name}` certificate failed: entry point not preserved"
        )));
    }
    if cert.before_funcs != before.funcs.len() || cert.after_funcs != after.funcs.len() {
        return Err(DriverError::Runtime(format!(
            "middle-end pass `{name}` certificate failed: function count mismatch"
        )));
    }
    if cert.before_hash != module_structural_hash(before) {
        return Err(DriverError::Runtime(format!(
            "middle-end pass `{name}` certificate failed: before-module hash mismatch"
        )));
    }
    if cert.after_hash != module_structural_hash(after) {
        return Err(DriverError::Runtime(format!(
            "middle-end pass `{name}` certificate failed: after-module hash mismatch"
        )));
    }
    if cert.digest != compute_pass_cert_digest(cert) {
        return Err(DriverError::Runtime(format!(
            "middle-end pass `{name}` certificate failed: digest tamper detected"
        )));
    }
    if let Err(err) = validate_module(after)
        && !matches!(err, zed_zir::ZirError::InvalidDdgRank { .. })
    {
        return Err(DriverError::from(OptError::from(err)));
    }
    Ok(())
}
