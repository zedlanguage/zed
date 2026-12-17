//! Independent tiny-TCB certificate verifier for Polyvariant Perceus Ownership
//! Specialization (`UMP-2`, `design/05-compilation-and-runtime/10-unified-memory-plan.md` §4.2).
//!
//! Strictly Layer 0/1: depends ONLY on `zed-ds`, `zed-hash`, `zed-intern`, and `zed-zir`
//! (NEVER on `zed-opt`). Independently verifies in `O(V + E)` time that:
//! 1. Both `before` and `after` ZIR modules validate structurally and match framed BLAKE3 digests,
//! 2. `after` preserves `entry`, `after.funcs.len() == before.funcs.len() + cert.clones.len()`,
//!    and EVERY original function `0..before.funcs.len()` is structurally isomorphic to `before`
//!    modulo ONLY certified `(base_func -> spec_func)` direct call rewires outside parallel regions,
//! 3. Every specialized clone `spec_func` is private (`!exported`, non-entry, appended past
//!    `before.funcs.len()`), respects `@cryptosafe` / `@memoized` / `tier_variants` / `intrinsics`
//!    isolation, and is structurally isomorphic to `before.funcs[base_func]` (modulo optional
//!    self-recursive `ApplyTarget::Direct(base_func) -> ApplyTarget::Direct(spec_func)` remapping),
//! 4. Every claimed `StaticCard::Unique` parameter slot on `spec_func` is independently proved
//!    inductively sound across 100% of `after`'s direct call sites via [`verify_memory_plan_cert`].

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_ds::{BitSet, DenseMap, Id};
use zed_hash::{Digest, Domain, FastHashMap, FastHashSet, Hasher};
use zed_intern::Interner;
use zed_zir::{
    FuncId, RcPlanError, StaticCard, ZirError, ZirModule, alpha_hash_module, plan_module_rc,
    plan_static_memory_with_seeds, validate_module, verify_param_seeds_inductive,
};

use crate::Grade;
use crate::memory_plan_check::{
    MemoryPlanAuditReport, MemoryPlanCertError, build_memory_plan_cert, verify_memory_plan_cert,
};
use crate::rc_spec_iso::{IsoMode, check_region_iso};

/// Domain-separated version tag for [`RcSpecCert`] BLAKE3 commitments.
pub const RC_SPEC_CERT_HASH_TAG: &str = "zed.verify.rc_spec_cert.v1";

/// Single polyvariant ownership specialization clone record committed inside [`RcSpecCert`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RcSpecCloneEntry {
    /// Original base function in `before` (and preserved in `after`).
    pub base_func: FuncId,
    /// Newly materialized private specialized clone in `after`.
    pub spec_func: FuncId,
    /// Parameter cardinality signature claimed for `spec_func`.
    pub param_sig: Vec<StaticCard>,
    /// Whether self-recursive direct calls to `base_func` inside `spec_func` were
    /// remapped to `spec_func`.
    pub self_recursive_remapped: bool,
}

/// Cryptographically framed certificate binding a polyvariant RC specialization step
/// (`before -> after`) to its specialized clones.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RcSpecCert {
    /// α-invariant BLAKE3-256 digest of the pre-specialization [`ZirModule`].
    pub before_digest: Digest,
    /// α-invariant BLAKE3-256 digest of the post-specialization [`ZirModule`].
    pub after_digest: Digest,
    /// Ordered list of specialized clones added in `after`.
    pub clones: Vec<RcSpecCloneEntry>,
    /// Framed BLAKE3-256 commitment over `(before_digest, after_digest, clones)`.
    pub cert_digest: Digest,
}

/// Verified audit report returned by [`verify_rc_spec_cert`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RcSpecAuditReport {
    /// Total specialized clones independently verified for body isomorphism & uniqueness.
    pub clones_verified: usize,
    /// Independently verified static memory-plan report on the post-specialization module.
    pub memory_report: MemoryPlanAuditReport,
    /// Proof grade (`Grade::Proved` on successful verification).
    pub grade: Grade,
}

/// Fail-closed error taxonomy for independent [`RcSpecCert`] verification.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum RcSpecCertError {
    /// Either `before` or `after` failed ZIR structural validation or α-hashing.
    #[error("invalid ZIR module during RC specialization certification: {0}")]
    InvalidZir(#[from] ZirError),
    /// Perceus RC planning failed on `after`.
    #[error("RC plan failed on post-specialization module: {0}")]
    InvalidRcPlan(#[from] RcPlanError),
    /// Post-specialization memory plan failed independent certification.
    #[error("post-specialization memory-plan certification failed: {0}")]
    MemoryPlan(#[from] MemoryPlanCertError),
    /// Cryptographic digest commitment mismatch.
    #[error("RC specialization certificate digest mismatch: {reason}")]
    CertMismatch {
        /// Specific commitment check that failed.
        reason: &'static str,
    },
    /// Clone metadata is invalid (out-of-bounds `FuncId`, non-private, or duplicate `spec_func`).
    #[error("invalid RC specialization clone metadata for {spec_func}: {reason}")]
    InvalidCloneMeta {
        /// Offending specialized function handle.
        spec_func: FuncId,
        /// Rejection reason.
        reason: &'static str,
    },
    /// Clone violated `@cryptosafe`, `@memoized`, `tier_variants`, or `intrinsics` isolation.
    #[error("RC specialization violated isolation boundary on {func}: {reason}")]
    IsolationViolation {
        /// Offending function handle.
        func: FuncId,
        /// Specific isolation invariant violated.
        reason: &'static str,
    },
    /// Function body in `after` is NOT structurally isomorphic to `before`.
    #[error("function {spec_func} body disagrees with base {base_func}: {reason}")]
    CloneBodyMismatch {
        /// Original base function.
        base_func: FuncId,
        /// Specialized clone or preserved function.
        spec_func: FuncId,
        /// Structural discrepancy detected.
        reason: &'static str,
    },
    /// Claimed `Unique` parameter signature was NOT inductively proved on `spec_func`.
    #[error(
        "specialized clone {spec_func}[{param_index}] failed uniqueness proof (proved {proved:?})"
    )]
    UnprovedUniqueParam {
        /// Specialized clone function.
        spec_func: FuncId,
        /// Parameter index.
        param_index: usize,
        /// Authoritative proved cardinality.
        proved: StaticCard,
    },
}

struct IsolationSets {
    crypto: BitSet,
    memo: BitSet,
    special: BitSet,
}

impl IsolationSets {
    fn build(m: &ZirModule) -> Self {
        let nf = m.funcs.len();
        let mut crypto = BitSet::with_capacity(nf);
        for &fid in &m.cryptosafe_funcs {
            crypto.insert(fid.index());
        }
        let mut memo = BitSet::with_capacity(nf);
        for &fid in &m.memoized_funcs {
            memo.insert(fid.index());
        }
        let mut special = BitSet::with_capacity(nf);
        for tv in &m.tier_variants {
            special.insert(tv.base_func.index());
            special.insert(tv.variant_func.index());
        }
        for t in &m.intrinsics {
            special.insert(t.func.index());
        }
        for c in &m.c_exports {
            special.insert(c.func.index());
        }
        Self {
            crypto,
            memo,
            special,
        }
    }

    fn check(&self, fid: FuncId) -> Result<(), RcSpecCertError> {
        if self.crypto.contains(fid.index()) {
            return Err(RcSpecCertError::IsolationViolation {
                func: fid,
                reason: "@cryptosafe function cannot be ownership-specialized",
            });
        }
        if self.memo.contains(fid.index()) {
            return Err(RcSpecCertError::IsolationViolation {
                func: fid,
                reason: "@memoized function cannot be ownership-specialized",
            });
        }
        if self.special.contains(fid.index()) {
            return Err(RcSpecCertError::IsolationViolation {
                func: fid,
                reason: "tier-variant or intrinsic function cannot be ownership-specialized",
            });
        }
        Ok(())
    }
}

/// Computes the framed `Domain::Zir` BLAKE3 commitment over `(before_digest, after_digest, clones)`.
#[must_use]
pub fn compute_rc_spec_cert_digest(
    before_digest: Digest,
    after_digest: Digest,
    clones: &[RcSpecCloneEntry],
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(RC_SPEC_CERT_HASH_TAG);
    h.write_bytes(before_digest.as_bytes());
    h.write_bytes(after_digest.as_bytes());
    h.write_u64(clones.len() as u64);
    for c in clones {
        h.write_u32(c.base_func.index() as u32);
        h.write_u32(c.spec_func.index() as u32);
        h.write_bool(c.self_recursive_remapped);
        h.write_u64(c.param_sig.len() as u64);
        for &card in &c.param_sig {
            h.write_u8(card.tag_u8());
        }
    }
    h.finish()
}

/// Builds a [`RcSpecCert`] committing to `(before, after, clones)`.
///
/// # Errors
/// Returns [`RcSpecCertError::InvalidZir`] if either module fails α-hashing.
pub fn build_rc_spec_cert(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    clones: Vec<RcSpecCloneEntry>,
) -> Result<RcSpecCert, RcSpecCertError> {
    let before_digest = alpha_hash_module(before, interner)?;
    let after_digest = alpha_hash_module(after, interner)?;
    let cert_digest = compute_rc_spec_cert_digest(before_digest, after_digest, &clones);
    Ok(RcSpecCert {
        before_digest,
        after_digest,
        clones,
        cert_digest,
    })
}

/// Independently verifies `cert` for a polyvariant RC specialization (`before -> after`).
///
/// # Errors
/// Returns [`RcSpecCertError`] fail-closed on any commitment, isolation, isomorphism,
/// whole-module preservation, or inductive uniqueness failure.
pub fn verify_rc_spec_cert(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    cert: &RcSpecCert,
) -> Result<RcSpecAuditReport, RcSpecCertError> {
    validate_module(before)?;
    validate_module(after)?;
    verify_digests(before, after, interner, cert)?;

    if after.entry != before.entry || after.funcs.len() != before.funcs.len() + cert.clones.len() {
        return Err(RcSpecCertError::InvalidCloneMeta {
            spec_func: FuncId(0),
            reason: "entry point or total function count mismatch between before and after",
        });
    }

    let iso_before = IsolationSets::build(before);
    let iso_after = IsolationSets::build(after);
    let mut seen_specs = BitSet::with_capacity(after.funcs.len());
    let mut allowed_rewires: FastHashSet<(FuncId, FuncId)> = FastHashSet::default();
    for entry in &cert.clones {
        verify_clone_entry(
            before,
            after,
            entry,
            &iso_before,
            &iso_after,
            &mut seen_specs,
        )?;
        allowed_rewires.insert((entry.base_func, entry.spec_func));
    }
    verify_original_funcs_preserved(before, after, &allowed_rewires)?;

    let after_rc = plan_module_rc(after)?;
    let mut claimed_seeds: DenseMap<FuncId, Vec<StaticCard>> = DenseMap::default();
    for entry in &cert.clones {
        claimed_seeds.insert(entry.spec_func, entry.param_sig.clone());
    }
    if let Err(v) = verify_param_seeds_inductive(after, &after_rc, &claimed_seeds) {
        return Err(RcSpecCertError::UnprovedUniqueParam {
            spec_func: v.func,
            param_index: v.param_index,
            proved: StaticCard::Dynamic,
        });
    }
    let after_plan = plan_static_memory_with_seeds(after, &after_rc, &claimed_seeds)?;
    let mem_cert = build_memory_plan_cert(after, interner, &after_plan)?;
    let memory_report =
        verify_memory_plan_cert(after, interner, &after_rc, &after_plan, &mem_cert)?;

    Ok(RcSpecAuditReport {
        clones_verified: cert.clones.len(),
        memory_report,
        grade: Grade::Proved,
    })
}

fn verify_digests(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    cert: &RcSpecCert,
) -> Result<(), RcSpecCertError> {
    let exp_before = alpha_hash_module(before, interner)?;
    if cert.before_digest != exp_before {
        return Err(RcSpecCertError::CertMismatch {
            reason: "before_digest disagrees with alpha_hash_module(before)",
        });
    }
    let exp_after = alpha_hash_module(after, interner)?;
    if cert.after_digest != exp_after {
        return Err(RcSpecCertError::CertMismatch {
            reason: "after_digest disagrees with alpha_hash_module(after)",
        });
    }
    let exp_cert = compute_rc_spec_cert_digest(exp_before, exp_after, &cert.clones);
    if cert.cert_digest != exp_cert {
        return Err(RcSpecCertError::CertMismatch {
            reason: "cert_digest disagrees with framed commitment",
        });
    }
    Ok(())
}

fn verify_original_funcs_preserved(
    before: &ZirModule,
    after: &ZirModule,
    allowed_rewires: &FastHashSet<(FuncId, FuncId)>,
) -> Result<(), RcSpecCertError> {
    for ((fid, bdef), (_, adef)) in before
        .funcs
        .iter_enumerated()
        .zip(after.funcs.iter_enumerated())
    {
        if bdef.exported != adef.exported || bdef.name != adef.name {
            return Err(RcSpecCertError::CloneBodyMismatch {
                base_func: fid,
                spec_func: fid,
                reason: "original function signature metadata mutated in after module",
            });
        }
        let mut vmap = FastHashMap::default();
        let mode = IsoMode::Original {
            func: fid,
            allowed_rewires,
        };
        check_region_iso(before, after, bdef.body, adef.body, &mode, false, &mut vmap)?;
    }
    Ok(())
}

fn verify_clone_entry(
    before: &ZirModule,
    after: &ZirModule,
    entry: &RcSpecCloneEntry,
    iso_before: &IsolationSets,
    iso_after: &IsolationSets,
    seen_specs: &mut BitSet,
) -> Result<(), RcSpecCertError> {
    let Some(base_def) = before.funcs.get(entry.base_func) else {
        return Err(RcSpecCertError::InvalidCloneMeta {
            spec_func: entry.spec_func,
            reason: "base_func does not exist in before module",
        });
    };
    let Some(spec_def) = after.funcs.get(entry.spec_func) else {
        return Err(RcSpecCertError::InvalidCloneMeta {
            spec_func: entry.spec_func,
            reason: "spec_func does not exist in after module",
        });
    };
    if entry.spec_func == entry.base_func || entry.spec_func.index() < before.funcs.len() {
        return Err(RcSpecCertError::InvalidCloneMeta {
            spec_func: entry.spec_func,
            reason: "spec_func must be newly appended past before.funcs",
        });
    }
    if seen_specs.contains(entry.spec_func.index()) {
        return Err(RcSpecCertError::InvalidCloneMeta {
            spec_func: entry.spec_func,
            reason: "duplicate spec_func entry in certificate",
        });
    }
    seen_specs.insert(entry.spec_func.index());
    if spec_def.exported || after.entry == Some(entry.spec_func) {
        return Err(RcSpecCertError::InvalidCloneMeta {
            spec_func: entry.spec_func,
            reason: "specialized clone must be private and non-entry",
        });
    }
    iso_before.check(entry.base_func)?;
    iso_after.check(entry.spec_func)?;
    let mut vmap = FastHashMap::default();
    let mode = IsoMode::Clone {
        base_func: entry.base_func,
        spec_func: entry.spec_func,
        self_recursive_remapped: entry.self_recursive_remapped,
    };
    check_region_iso(
        before,
        after,
        base_def.body,
        spec_def.body,
        &mode,
        false,
        &mut vmap,
    )
}
