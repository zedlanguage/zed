//! Deterministic structural and digest certificate emission and fail-closed replay
//! for auxiliary middle-end passes (`ad_opt`, `rec_dp`, `wave_o8`, `loop_nest`).

#![forbid(unsafe_code)]

use std::fmt::Write as _;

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
    /// Whether `before.entry == after.entry`.
    pub entry_preserved: bool,
    /// Number of pass-reported transformations applied.
    pub changes: usize,
    /// Cryptographic digest binding all certificate fields.
    pub digest: Digest,
}

struct HashFmt<'a>(&'a mut Hasher);

impl std::fmt::Write for HashFmt<'_> {
    fn write_str(&mut self, s: &str) -> std::fmt::Result {
        self.0.write_bytes(s.as_bytes());
        Ok(())
    }
}

/// Computes an `O(|ZIR|)` deterministic structural BLAKE3 digest over `module`.
#[must_use]
pub fn module_structural_hash(module: &ZirModule) -> Digest {
    let mut h = Hasher::with_domain("zed.middle_end.pass_cert.v2");
    h.write_bytes(b"zed-middle-end-zir-v2:");
    h.write_bytes(&(module.entry.map_or(u32::MAX, |f| f.0)).to_le_bytes());
    h.write_bytes(&(module.funcs.len() as u64).to_le_bytes());
    h.write_bytes(&(module.regions.len() as u64).to_le_bytes());
    h.write_bytes(&(module.nodes.len() as u64).to_le_bytes());
    h.write_bytes(&(module.consts.len() as u64).to_le_bytes());
    h.write_bytes(&(module.edge_facts.len() as u64).to_le_bytes());
    h.write_bytes(&(module.ad_sites.len() as u64).to_le_bytes());
    h.write_bytes(&(module.ddg_ranks.len() as u64).to_le_bytes());
    h.write_bytes(&(module.cryptosafe_funcs.len() as u64).to_le_bytes());
    for fid in &module.cryptosafe_funcs {
        h.write_bytes(&fid.0.to_le_bytes());
    }
    for f in module.funcs.values() {
        h.write_bytes(&f.name.0.to_le_bytes());
        h.write_bytes(&f.body.0.to_le_bytes());
        h.write_bytes(&[u8::from(f.exported)]);
    }
    for r in module.regions.values() {
        let _ = write!(HashFmt(&mut h), "{:?}", r.kind);
        h.write_bytes(&(r.params.len() as u64).to_le_bytes());
        for v in &r.params {
            h.write_bytes(&v.0.to_le_bytes());
        }
        h.write_bytes(&(r.nodes.len() as u64).to_le_bytes());
        for nid in &r.nodes {
            h.write_bytes(&nid.0.to_le_bytes());
        }
        h.write_bytes(&(r.results.len() as u64).to_le_bytes());
        for v in &r.results {
            h.write_bytes(&v.0.to_le_bytes());
        }
    }
    for (nid, n) in module.nodes.iter_enumerated() {
        let _ = write!(HashFmt(&mut h), "{:?}", n.kind);
        let inputs = module.node_inputs(nid).unwrap_or(&[]);
        let outputs = module.node_outputs(nid).unwrap_or(&[]);
        h.write_bytes(&(inputs.len() as u32).to_le_bytes());
        for v in inputs {
            h.write_bytes(&v.0.to_le_bytes());
        }
        h.write_bytes(&(outputs.len() as u32).to_le_bytes());
        for v in outputs {
            h.write_bytes(&v.0.to_le_bytes());
        }
    }
    for c in module.consts.values() {
        let _ = write!(HashFmt(&mut h), "{c:?}");
    }
    for ef in &module.edge_facts {
        let _ = write!(HashFmt(&mut h), "{ef:?}");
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
    let entry_preserved = before.entry == after.entry;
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
    if !cert.entry_preserved || (before.entry != after.entry) {
        return Err(DriverError::Runtime(format!(
            "middle-end pass `{name}` certificate failed: entry point not preserved"
        )));
    }
    if before
        .cryptosafe_funcs
        .iter()
        .any(|fid| !after.cryptosafe_funcs.contains(fid))
    {
        return Err(DriverError::Runtime(format!(
            "middle-end pass `{name}` certificate failed: @cryptosafe tag dropped"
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
    if let Err(err) = validate_module(after) {
        if matches!(err, zed_zir::ZirError::InvalidDdgRank { .. }) {
            let mut stripped = after.clone();
            stripped.ddg_ranks.clear();
            validate_module(&stripped).map_err(OptError::from)?;
        } else {
            return Err(DriverError::from(OptError::from(err)));
        }
    }
    Ok(())
}
